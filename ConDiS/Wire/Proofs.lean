/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ConDiS.Wire.Codec

/-!
# Round trips for wire frames

Decoding the frames emitted for a policy, an executable server blob, or an executable disclosure
proof returns the original value. The component decoders consume the frames of their input and
leave any remaining frames for the following component.
-/

@[expose] public section

namespace ConDiS.Wire

open ConDiS.Exec

@[simp]
theorem decodeOptNat_encodeOptNat (o : Option Nat) (rest : List WireFrame) :
    decodeOptNat (encodeOptNat o ++ rest) = some (o, rest) := by
  cases o <;> rfl

@[simp]
theorem decodePubPredKind_encodePubPredKind (k : PubPredKind) (rest : List WireFrame) :
    decodePubPredKind (encodePubPredKind k ++ rest) = some (k, rest) := by
  cases k <;> rfl

@[simp]
theorem decodeEventAtom_encodeEventAtom (a : EventAtom) (rest : List WireFrame) :
    decodeEventAtom (encodeEventAtom a ++ rest) = some (a, rest) := by
  induction a with
  | pubWitness k t => cases k <;> rfl
  | after anchor d ih =>
      simp [encodeEventAtom, decodeEventAtom, ih]
  | _ => rfl

@[simp]
theorem decodeBool_encodeBool (b : Bool) (rest : List WireFrame) :
    decodeBool (encodeBool b ++ rest) = some (b, rest) := by
  cases b <;> rfl

@[simp]
theorem decodeSignedLit_encodeSignedLit (l : SignedLit) (rest : List WireFrame) :
    decodeSignedLit (encodeSignedLit l ++ rest) = some (l, rest) := by
  cases l
  simp [encodeSignedLit, decodeSignedLit, List.append_assoc]

/-- Every encoded `Policy` frame sequence is non-empty (`1 ≤ length`). -/
theorem encodePolicyFrames_length_pos (p : Policy) :
    1 ≤ (encodePolicyFrames p).length := by
  cases p <;> simp [encodePolicyFrames]

mutual

/-- Prefix-free streaming roundtrip for `Policy` frames when
`fuel ≥ (encodePolicyFrames p).length`. -/
theorem decodePolicyFramesAux_encode :
    ∀ (p : Policy) (fuel : Nat) (rest : List WireFrame),
      (encodePolicyFrames p).length ≤ fuel →
      decodePolicyFramesAux fuel (encodePolicyFrames p ++ rest) = some (p, rest)
  | .atom a, fuel, rest, hfuel => by
      have hpos : 1 ≤ fuel := Nat.le_trans (encodePolicyFrames_length_pos (.atom a)) hfuel
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      simp [encodePolicyFrames, decodePolicyFramesAux]
  | .not p, fuel, rest, hfuel => by
      simp only [encodePolicyFrames, List.length_cons] at hfuel
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hf : (encodePolicyFrames p).length ≤ f := by omega
      have ih := decodePolicyFramesAux_encode p f rest hf
      simp [encodePolicyFrames, decodePolicyFramesAux, ih]
  | .and ps, fuel, rest, hfuel => by
      simp only [encodePolicyFrames, List.length_cons] at hfuel
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hf : (encodePolicyListFrames ps).length + 1 ≤ f := by omega
      have ih := decodePolicyListFramesAux_encode ps f rest hf
      simp [encodePolicyFrames, decodePolicyFramesAux, ih]
  | .or ps, fuel, rest, hfuel => by
      simp only [encodePolicyFrames, List.length_cons] at hfuel
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hf : (encodePolicyListFrames ps).length + 1 ≤ f := by omega
      have ih := decodePolicyListFramesAux_encode ps f rest hf
      simp [encodePolicyFrames, decodePolicyFramesAux, ih]
  | .threshold k ps, fuel, rest, hfuel => by
      simp only [encodePolicyFrames, List.length_cons] at hfuel
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hf : (encodePolicyListFrames ps).length + 1 ≤ f := by omega
      have ih := decodePolicyListFramesAux_encode ps f rest hf
      simp [encodePolicyFrames, decodePolicyFramesAux, ih]
  | .after d p, fuel, rest, hfuel => by
      simp only [encodePolicyFrames, List.length_cons] at hfuel
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hf : (encodePolicyFrames p).length ≤ f := by omega
      have ih := decodePolicyFramesAux_encode p f rest hf
      simp [encodePolicyFrames, decodePolicyFramesAux, ih]

/-- Prefix-free streaming roundtrip for `List Policy` frames when
`fuel ≥ (encodePolicyListFrames ps).length + 1`. -/
theorem decodePolicyListFramesAux_encode :
    ∀ (ps : List Policy) (fuel : Nat) (rest : List WireFrame),
      (encodePolicyListFrames ps).length + 1 ≤ fuel →
      decodePolicyListFramesAux fuel ps.length (encodePolicyListFrames ps ++ rest) =
        some (ps, rest)
  | [], fuel, rest, _ => by
      simp [encodePolicyListFrames, decodePolicyListFramesAux]
  | p :: ps, fuel, rest, hfuel => by
      simp only [encodePolicyListFrames, List.length_append] at hfuel
      have hpPos := encodePolicyFrames_length_pos p
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hfp : (encodePolicyFrames p).length ≤ f := by omega
      have hfps : (encodePolicyListFrames ps).length + 1 ≤ f := by omega
      have ihp := decodePolicyFramesAux_encode p f (encodePolicyListFrames ps ++ rest) hfp
      have ihps := decodePolicyListFramesAux_encode ps f rest hfps
      simp [encodePolicyListFrames, decodePolicyListFramesAux, List.append_assoc, ihp, ihps]

end

/-- Every policy is recovered by decoding its encoded frame list. -/
-- ANCHOR: decodePolicyFrames_encodePolicyFrames
theorem decodePolicyFrames_encodePolicyFrames (p : Policy) :
    decodePolicyFrames (encodePolicyFrames p) = some p
-- ANCHOR_END: decodePolicyFrames_encodePolicyFrames
    := by
  unfold decodePolicyFrames
  have h := decodePolicyFramesAux_encode p ((encodePolicyFrames p).length + 1) [] (by omega)
  rw [List.append_nil] at h
  rw [h]

/-- Generic prefix-free list roundtrip for any self-delimiting element codec `(enc, dec)`. -/
theorem decodeCountWith_encode {α : Type}
    (enc : α → List WireFrame)
    (dec : List WireFrame → Option (α × List WireFrame))
    (hitem : ∀ (x : α) (rest : List WireFrame), dec (enc x ++ rest) = some (x, rest)) :
    ∀ (xs : List α) (rest : List WireFrame),
      decodeCountWith dec xs.length (xs.foldr (fun x acc ↦ enc x ++ acc) [] ++ rest) =
        some (xs, rest)
  | [], _ => rfl
  | x :: xs, rest => by
      have ih := decodeCountWith_encode enc dec hitem xs rest
      simp only [List.length_cons, List.foldr_cons, List.append_assoc, decodeCountWith,
        Option.bind_eq_bind, hitem, Option.bind_some, ih]

/-- Generic length-prefixed list roundtrip theorem. -/
theorem decodeListWith_encodeListWith {α : Type}
    (enc : α → List WireFrame)
    (dec : List WireFrame → Option (α × List WireFrame))
    (hitem : ∀ (x : α) (rest : List WireFrame), dec (enc x ++ rest) = some (x, rest))
    (xs : List α) (rest : List WireFrame) :
    decodeListWith dec (encodeListWith enc xs ++ rest) = some (xs, rest) := by
  simp only [encodeListWith, List.cons_append, decodeListWith]
  exact decodeCountWith_encode enc dec hitem xs rest

@[simp]
theorem decodeCurvePoint_encodeCurvePoint (pt : CurvePoint) (rest : List WireFrame) :
    decodeCurvePoint (encodeCurvePoint pt ++ rest) = some (pt, rest) := by
  cases pt <;> rfl

@[simp]
theorem decodeLeafEntry_encodeLeafEntry (e : ExecLeafEntry) (rest : List WireFrame) :
    decodeLeafEntry (encodeLeafEntry e ++ rest) = some (e, rest) := by
  rcases e with ⟨lit, Us, V⟩
  have hUs := decodeListWith_encodeListWith encodeCurvePoint decodeCurvePoint
    decodeCurvePoint_encodeCurvePoint Us (WireFrame.nat V :: rest)
  simp only [encodeLeafEntry, List.append_assoc, List.singleton_append, decodeLeafEntry,
    Option.bind_eq_bind, decodeSignedLit_encodeSignedLit, Option.bind_some, hUs]

@[simp]
theorem decodeAttestation_encodeAttestation (a : ExecAttestation) (rest : List WireFrame) :
    decodeAttestation (encodeAttestation a ++ rest) = some (a, rest) := by
  rcases a with ⟨lit, wit⟩
  have hwit := decodeListWith_encodeListWith encodeCurvePoint decodeCurvePoint
    decodeCurvePoint_encodeCurvePoint wit rest
  simp only [encodeAttestation, List.append_assoc, decodeAttestation,
    Option.bind_eq_bind, decodeSignedLit_encodeSignedLit, Option.bind_some, hwit]

/-- Every executable blob is recovered by decoding its encoded frame list. -/
-- ANCHOR: decodeBlobFrames_encodeBlobFrames
theorem decodeBlobFrames_encodeBlobFrames (b : ExecServerBlob) :
    decodeBlobFrames (encodeBlobFrames b) = some b
-- ANCHOR_END: decodeBlobFrames_encodeBlobFrames
    := by
  rcases b with ⟨blobId, pol, comm, leaves, ⟨ct, tag⟩⟩
  let tail : List WireFrame :=
    WireFrame.bytes comm ::
      (encodeListWith encodeLeafEntry leaves ++ [WireFrame.bytes ct, WireFrame.bytes tag])
  have hpol : decodePolicyFramesAux ((encodePolicyFrames pol ++ tail).length + 1)
      (encodePolicyFrames pol ++ tail) = some (pol, tail) :=
    decodePolicyFramesAux_encode pol _ tail (by simp [List.length_append]; omega)
  have hleaves := decodeListWith_encodeListWith encodeLeafEntry decodeLeafEntry
    decodeLeafEntry_encodeLeafEntry leaves [WireFrame.bytes ct, WireFrame.bytes tag]
  have henc : encodeBlobFrames
      { blobId := blobId, policy := pol, commitment := comm, encryptedLeaves := leaves,
        payloadCt := { ciphertext := ct, macTag := tag } } =
      WireFrame.str blobId :: (encodePolicyFrames pol ++ tail) := by
    simp [encodeBlobFrames, tail, List.append_assoc]
  rw [henc]
  dsimp only [decodeBlobFrames]
  rw [Option.bind_eq_bind, hpol]
  dsimp only [Option.bind, tail]
  rw [hleaves]
  rfl

/-- Every executable disclosure proof is recovered by decoding its encoded frame list. -/
-- ANCHOR: decodeProofFrames_encodeProofFrames
theorem decodeProofFrames_encodeProofFrames (pr : ExecDisclosureProof) :
    decodeProofFrames (encodeProofFrames pr) = some pr
-- ANCHOR_END: decodeProofFrames_encodeProofFrames
    := by
  rcases pr with ⟨blobId, secret, opening, atts⟩
  have hatts := decodeListWith_encodeListWith encodeAttestation decodeAttestation
    decodeAttestation_encodeAttestation atts []
  rw [List.append_nil] at hatts
  change decodeProofFrames
    (WireFrame.str blobId :: WireFrame.bytes secret :: WireFrame.bytes opening ::
      encodeListWith encodeAttestation atts) = _
  dsimp only [decodeProofFrames]
  rw [Option.bind_eq_bind, hatts]
  rfl

end ConDiS.Wire
