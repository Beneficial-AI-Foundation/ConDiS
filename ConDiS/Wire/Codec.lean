/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Lean.Data.Json
public import ConDiS.Exec.Backend

/-!
# Wire frames: encoders, decoders and a JSON summary

Encoders into lists of `WireFrame`, and decoders from them, for `EventAtom` (all six
constructors), `PubPredKind`, `SignedLit`, `Policy`, `CurvePoint`, `ExecLeafEntry`,
`ExecServerBlob`, `ExecAttestation` and `ExecDisclosureProof`. `ConDiS/Wire/Proofs.lean` proves
that each decoder inverts its encoder (for the streaming decoders: with any frames after the
encoding left over). Frames are also serialized to bytes (`frameToBytes`); there is no decoder
from bytes and no theorem about the byte form. `blobToJson` is the summary served at `/api/blobs`.
-/

@[expose] public section

namespace ConDiS.Wire

open ConDiS.Exec

/-- One element of a frame stream: a tag byte, a natural number, a string or a byte string. -/
inductive WireFrame where
  /-- Constructor tag byte. -/
  | tag (t : UInt8)
  /-- Non-negative integer value. -/
  | nat (n : Nat)
  /-- UTF-8 string value. -/
  | str (s : String)
  /-- Raw byte string value. -/
  | bytes (bs : ByteArray)
  deriving DecidableEq, Inhabited

/-! ## EventAtom, SignedLit, and Policy Frame Codecs -/

/-- Encode an `Option Nat` into wire frames. -/
def encodeOptNat : Option Nat → List WireFrame
  | none => [.tag 0]
  | some n => [.tag 1, .nat n]

/-- Decode an `Option Nat` from the front of a wire frame stream. -/
def decodeOptNat : List WireFrame → Option (Option Nat × List WireFrame)
  | .tag 0 :: rest => some (none, rest)
  | .tag 1 :: .nat n :: rest => some (some n, rest)
  | _ => none

/-- Encode a `PubPredKind` as a tag frame
(`0=factor, 1=hashMod, 2=discreteLog, 3=powNonce, 4=hashLock`). -/
def encodePubPredKind : PubPredKind → List WireFrame
  | .factor => [.tag 0]
  | .hashMod => [.tag 1]
  | .discreteLog => [.tag 2]
  | .powNonce => [.tag 3]
  | .hashLock => [.tag 4]

/-- Decode a `PubPredKind` from the front of a wire frame stream. -/
def decodePubPredKind : List WireFrame → Option (PubPredKind × List WireFrame)
  | .tag 0 :: rest => some (.factor, rest)
  | .tag 1 :: rest => some (.hashMod, rest)
  | .tag 2 :: rest => some (.discreteLog, rest)
  | .tag 3 :: rest => some (.powNonce, rest)
  | .tag 4 :: rest => some (.hashLock, rest)
  | _ => none

/-- Encode an `EventAtom` into domain-tagged wire frames
(`0=sig, 1=time, 2=snark, 3=kzg, 4=pubWitness, 5=after`). -/
def encodeEventAtom : EventAtom → List WireFrame
  | .sig oid tag => [.tag 0, .str oid, .str tag]
  | .time ep => [.tag 1, .nat ep]
  | .snark a2 a1 a0 y => [.tag 2, .nat a2, .nat a1, .nat a0, .nat y]
  | .kzg pid z y => [.tag 3, .str pid, .nat z, .nat y]
  | .pubWitness k t => .tag 4 :: (encodePubPredKind k ++ [.nat t])
  | .after anchor d => .tag 5 :: .nat d :: encodeEventAtom anchor

/-- Decode an `EventAtom` from the front of a wire frame stream. -/
def decodeEventAtom : List WireFrame → Option (EventAtom × List WireFrame)
  | .tag 0 :: .str oid :: .str tag :: rest => some (.sig oid tag, rest)
  | .tag 1 :: .nat ep :: rest => some (.time ep, rest)
  | .tag 2 :: .nat a2 :: .nat a1 :: .nat a0 :: .nat y :: rest =>
      some (.snark a2 a1 a0 y, rest)
  | .tag 3 :: .str pid :: .nat z :: .nat y :: rest => some (.kzg pid z y, rest)
  | .tag 4 :: rest => do
      let (k, rest1) ← decodePubPredKind rest
      match rest1 with
      | .nat t :: rest2 => some (.pubWitness k t, rest2)
      | _ => none
  | .tag 5 :: .nat d :: rest => do
      let (anchor, rest1) ← decodeEventAtom rest
      some (.after anchor d, rest1)
  | _ => none

/-- Encode a `Bool` as a tag frame (`0` or `1`). -/
def encodeBool (b : Bool) : List WireFrame :=
  [.tag (if b then 1 else 0)]

/-- Decode a `Bool` from the front of a wire frame stream. -/
def decodeBool : List WireFrame → Option (Bool × List WireFrame)
  | .tag 0 :: rest => some (false, rest)
  | .tag 1 :: rest => some (true, rest)
  | _ => none

/-- Encode a `SignedLit` into wire frames. -/
def encodeSignedLit (l : SignedLit) : List WireFrame :=
  encodeEventAtom l.atom ++ encodeBool l.expected

/-- Decode a `SignedLit` from the front of a wire frame stream. -/
def decodeSignedLit (fs : List WireFrame) : Option (SignedLit × List WireFrame) := do
  let (a, fs1) ← decodeEventAtom fs
  let (b, fs2) ← decodeBool fs1
  some ({ atom := a, expected := b }, fs2)

mutual

/-- Encode a `Policy` as a prefix-free sequence of `WireFrame`s. -/
def encodePolicyFrames : Policy → List WireFrame
  | .atom a => .tag 0 :: encodeEventAtom a
  | .not p => .tag 1 :: encodePolicyFrames p
  | .and ps => .tag 2 :: .nat ps.length :: encodePolicyListFrames ps
  | .or ps => .tag 3 :: .nat ps.length :: encodePolicyListFrames ps
  | .threshold k ps => .tag 4 :: .nat k :: .nat ps.length :: encodePolicyListFrames ps
  | .after d p => .tag 5 :: .nat d :: encodePolicyFrames p

/-- Encode a list of sub-policies sequentially. -/
def encodePolicyListFrames : List Policy → List WireFrame
  | [] => []
  | p :: ps => encodePolicyFrames p ++ encodePolicyListFrames ps

end

mutual

/-- Fuel-bounded structural decoder for `Policy` from a `WireFrame` stream. -/
def decodePolicyFramesAux : Nat → List WireFrame → Option (Policy × List WireFrame)
  | 0, _ => none
  | _ + 1, .tag 0 :: rest => do
      let (a, rest') ← decodeEventAtom rest
      some (.atom a, rest')
  | fuel + 1, .tag 1 :: rest => do
      let (p, rest') ← decodePolicyFramesAux fuel rest
      some (.not p, rest')
  | fuel + 1, .tag 2 :: .nat count :: rest => do
      let (ps, rest') ← decodePolicyListFramesAux fuel count rest
      some (.and ps, rest')
  | fuel + 1, .tag 3 :: .nat count :: rest => do
      let (ps, rest') ← decodePolicyListFramesAux fuel count rest
      some (.or ps, rest')
  | fuel + 1, .tag 4 :: .nat k :: .nat count :: rest => do
      let (ps, rest') ← decodePolicyListFramesAux fuel count rest
      some (.threshold k ps, rest')
  | fuel + 1, .tag 5 :: .nat d :: rest => do
      let (p, rest') ← decodePolicyFramesAux fuel rest
      some (.after d p, rest')
  | _, _ => none

/-- Decode `count` consecutive sub-policies using `fuel`. -/
def decodePolicyListFramesAux : Nat → Nat → List WireFrame →
    Option (List Policy × List WireFrame)
  | _, 0, rest => some ([], rest)
  | 0, _ + 1, _ => none
  | fuel + 1, count + 1, rest => do
      let (p, rest1) ← decodePolicyFramesAux fuel rest
      let (ps, rest2) ← decodePolicyListFramesAux fuel count rest1
      some (p :: ps, rest2)

end

/-- Exact top-level `Policy` frame decoder (`fuel = fs.length + 1`). -/
def decodePolicyFrames (fs : List WireFrame) : Option Policy :=
  match decodePolicyFramesAux (fs.length + 1) fs with
  | some (p, []) => some p
  | _ => none

/-! ## Generic List Framing, CurvePoint, ExecServerBlob, and ExecDisclosureProof Codecs -/

/-- Encode a list of items using an item encoder, prefixed by list length. -/
def encodeListWith {α : Type} (enc : α → List WireFrame) (xs : List α) : List WireFrame :=
  .nat xs.length :: (xs.foldr (fun x acc ↦ enc x ++ acc) [])

/-- Decode `count` items sequentially using an item decoder. -/
def decodeCountWith {α : Type} (dec : List WireFrame → Option (α × List WireFrame)) :
    Nat → List WireFrame → Option (List α × List WireFrame)
  | 0, rest => some ([], rest)
  | count + 1, rest => do
      let (x, rest1) ← dec rest
      let (xs, rest2) ← decodeCountWith dec count rest1
      some (x :: xs, rest2)

/-- Decode a length-prefixed list using `dec`. -/
def decodeListWith {α : Type} (dec : List WireFrame → Option (α × List WireFrame)) :
    List WireFrame → Option (List α × List WireFrame)
  | .nat count :: rest => decodeCountWith dec count rest
  | _ => none

/-- Encode a `CurvePoint` into wire frames. -/
def encodeCurvePoint : CurvePoint → List WireFrame
  | .inf => [.tag 0]
  | .affine x y => [.tag 1, .nat x, .nat y]

/-- Decode a `CurvePoint` from a wire frame stream. -/
def decodeCurvePoint : List WireFrame → Option (CurvePoint × List WireFrame)
  | .tag 0 :: rest => some (.inf, rest)
  | .tag 1 :: .nat x :: .nat y :: rest => some (.affine x y, rest)
  | _ => none

/-- Encode a multi-ephemeral `ExecLeafEntry` into wire frames. -/
def encodeLeafEntry (e : ExecLeafEntry) : List WireFrame :=
  encodeSignedLit e.lit ++ encodeListWith encodeCurvePoint e.ephemerals ++ [.nat e.maskedShare]

/-- Decode an `ExecLeafEntry` from a wire frame stream. -/
def decodeLeafEntry (fs : List WireFrame) : Option (ExecLeafEntry × List WireFrame) := do
  let (lit, fs1) ← decodeSignedLit fs
  let (Us, fs2) ← decodeListWith decodeCurvePoint fs1
  match fs2 with
  | .nat V :: fs3 => some ({ lit := lit, ephemerals := Us, maskedShare := V }, fs3)
  | _ => none

/-- Encode an `ExecServerBlob` into wire frames. -/
def encodeBlobFrames (b : ExecServerBlob) : List WireFrame :=
  [.str b.blobId] ++
    encodePolicyFrames b.policy ++
    [.bytes b.commitment] ++
    encodeListWith encodeLeafEntry b.encryptedLeaves ++
    [.bytes b.payloadCt.ciphertext, .bytes b.payloadCt.macTag]

/-- Decode an `ExecServerBlob` from wire frames. -/
def decodeBlobFrames (fs : List WireFrame) : Option ExecServerBlob := do
  match fs with
  | .str blobId :: fs1 =>
      let (pol, fs2) ← decodePolicyFramesAux (fs1.length + 1) fs1
      match fs2 with
      | .bytes comm :: fs3 =>
          let (leaves, fs4) ← decodeListWith decodeLeafEntry fs3
          match fs4 with
          | [.bytes ct, .bytes tag] =>
              some {
                blobId := blobId
                policy := pol
                commitment := comm
                encryptedLeaves := leaves
                payloadCt := { ciphertext := ct, macTag := tag }
              }
          | _ => none
      | _ => none
  | _ => none

/-- Encode an `ExecAttestation` (multi-element linear pairing witness) into wire frames. -/
def encodeAttestation (a : ExecAttestation) : List WireFrame :=
  encodeSignedLit a.lit ++ encodeListWith encodeCurvePoint a.witness

/-- Decode an `ExecAttestation` from wire frames. -/
def decodeAttestation (fs : List WireFrame) : Option (ExecAttestation × List WireFrame) := do
  let (lit, fs1) ← decodeSignedLit fs
  let (wit, fs2) ← decodeListWith decodeCurvePoint fs1
  some ({ lit := lit, witness := wit }, fs2)

/-- Encode an `ExecDisclosureProof` into wire frames. -/
def encodeProofFrames (p : ExecDisclosureProof) : List WireFrame :=
  [.str p.blobId, .bytes p.secret, .bytes p.opening] ++
    encodeListWith encodeAttestation p.attestations

/-- Decode an `ExecDisclosureProof` from wire frames. -/
def decodeProofFrames (fs : List WireFrame) : Option ExecDisclosureProof := do
  match fs with
  | .str blobId :: .bytes secret :: .bytes opening :: fs1 =>
      let (atts, rest) ← decodeListWith decodeAttestation fs1
      guard rest.isEmpty
      some { blobId := blobId, secret := secret, opening := opening, attestations := atts }
  | _ => none

/-! ## Binary Byte Serialization of `WireFrame` Streams & JSON Summary Helpers -/

/-- Serialize one `WireFrame` to bytes. A tag is `0x01 ‖ t`. A number, a string or a byte string
is `kind[1B] ‖ len[4B, big-endian] ‖ payload`, with kind `0x02`, `0x03`, `0x04`; a number's
payload is its decimal digits in ASCII. -/
def frameToBytes : WireFrame → ByteArray
  | .tag t => ByteArray.mk #[0x01, t]
  | .nat n =>
      let hex := (toString n).toUTF8
      ByteArray.mk #[0x02] ++ ConDiS.Exec.Sha256.u32be hex.size.toUInt32 ++ hex
  | .str s =>
      let utf := s.toUTF8
      ByteArray.mk #[0x03] ++ ConDiS.Exec.Sha256.u32be utf.size.toUInt32 ++ utf
  | .bytes bs =>
      ByteArray.mk #[0x04] ++ ConDiS.Exec.Sha256.u32be bs.size.toUInt32 ++ bs

/-- Serialize a list of `WireFrame`s into a `ByteArray`. -/
def framesToByteArray (fs : List WireFrame) : ByteArray :=
  fs.foldl (fun acc f ↦ acc ++ frameToBytes f) ByteArray.empty

/-- Serialize an `ExecServerBlob` to wire bytes. -/
def encodeBlobBytes (b : ExecServerBlob) : ByteArray :=
  framesToByteArray (encodeBlobFrames b)

/-- Render an `ExecServerBlob` as a structured `Lean.Json` object for `/api/blobs`. -/
def blobToJson (b : ExecServerBlob) : Lean.Json :=
  Lean.Json.mkObj [
    ("blobId", .str b.blobId),
    ("policy", .str b.policy.pretty),
    ("nnfPolicy", .str b.policy.toNNF.pretty),
    ("commitmentHex", .str (bytesToHex b.commitment)),
    ("leafCount", .num b.encryptedLeaves.length),
    ("encryptedLeaves", .arr (b.encryptedLeaves.toArray.map fun e ↦
      Lean.Json.mkObj [
        ("literal", .str e.lit.pretty),
        ("ephemeralsG2", .str (String.intercalate ", " (e.ephemerals.map CurvePoint.shortLabel))),
        ("maskedShareHex", .str ("0x" ++ bytesToHex (natToBytesBE e.maskedShare 32)))
      ])),
    ("payloadCiphertextHex", .str (bytesToHex b.payloadCt.ciphertext)),
    ("payloadMacHex", .str (bytesToHex b.payloadCt.macTag)),
    ("wireByteSize", .num (encodeBlobBytes b).size)
  ]

end ConDiS.Wire
