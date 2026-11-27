/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VeriDisclose.Exec.Sha256
public import VeriDisclose.Policy.ShareTree

/-!
# Pure-Lean Executable Cryptographic Engine (SS512 Pairings + KZG WE + ZK R1CS Bridge)

Provides a self-contained executable cryptographic backend implementing all four `VeriDisclose`
disclosure regimes over supersingular curve `E(𝔽_p) : y² = x³ + x` (`q = 2²⁵⁵ + 95`):
1. **PK Signers (`.sig`) & Time Entity (`.time`)**: BLS signatures & Boneh–Franklin IBE.
2. **Regime C — Stateless zkSNARK Verifier Bridge (`.snark`)**: Real Fiat–Shamir Pedersen R1CS
   Zero-Knowledge Proofs of a quadratic statement, verified without seeing `w` or `ServerBlob`.
   There is no certificate that a statement has no witness, so a negated statement is never met.
3. **Regime A — Signer-Free KZG Linear Witness Encryption (`.kzg`)**: Multi-term linear pairing
   Witness Encryption over public KZG SRS `(G, τG, …, τ⁴G; τG)` and commitment `C₂ = f(τ)G`
   (both 1-element positive quotient openings and 2-element Bézout disequality openings) with
   **zero signers or secret keys**.
4. **Zero-bias OS CSPRNG scalar rejection sampling**, Shamir Lagrange secret sharing, and
   keyed SHA-256 commitment + Encrypt-then-MAC DEM.
-/

@[expose] public section

namespace VeriDisclose.Exec

open VeriDisclose.Exec.Sha256

/-! ## Hex and Big-Endian Byte Encoding Utilities -/

/-- Render a single nibble (`0..15`) as a lowercase hex character. -/
def nibbleToChar (n : UInt8) : Char :=
  let v := (n &&& 0x0f).toNat
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + (v - 10))

/-- Encode a `ByteArray` as a lowercase hexadecimal string. -/
def bytesToHex (bs : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty (bs.size * 2)
  for i in [0:bs.size] do
    let b := bs[i]!
    chars := chars.push (nibbleToChar (b >>> 4))
    chars := chars.push (nibbleToChar b)
  return String.ofList chars.toList

/-- Abbreviate a hex string to `prefix…suffix` for compact UI display. -/
def shortHex (hex : String) (keep : Nat := 10) : String :=
  if hex.length ≤ keep * 2 + 2 then hex
  else (hex.take keep).toString ++ "…" ++ (hex.drop (hex.length - keep)).toString

/-- Structural big-endian accumulator converting a byte list into a `Nat`. -/
def bytesListToNatBEAux (acc : Nat) : List UInt8 → Nat
  | [] => acc
  | b :: bs => bytesListToNatBEAux (acc * 256 + b.toNat) bs

/-- Convert a big-endian `ByteArray` into a `Nat`. -/
def bytesToNatBE (bs : ByteArray) : Nat :=
  bytesListToNatBEAux 0 bs.data.toList

/-- Structural big-endian serializer writing `n : Nat` into `len` bytes. -/
def natToBytesBEAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | len + 1, cur, acc =>
      natToBytesBEAux len (cur / 256) (UInt8.ofNat (cur % 256) :: acc)

/-- Serialize `n : Nat` into a fixed-width `len`-byte big-endian `ByteArray`. -/
def natToBytesBE (n : Nat) (len : Nat) : ByteArray :=
  ByteArray.mk (natToBytesBEAux len n []).toArray

/-- Bitwise XOR of two equal-length `ByteArray`s. -/
def xorBytes (a b : ByteArray) : ByteArray := Id.run do
  let n := min a.size b.size
  let mut out := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    out := out.push (a[i]! ^^^ b[i]!)
  return out

/-! ## Modular Arithmetic and SS512 Curve Parameters -/

/-- Safe modular addition `(a + b) mod m`. -/
@[inline] def modAdd (a b m : Nat) : Nat :=
  (a % m + b % m) % m

/-- Safe modular subtraction `(a - b) mod m` without `Nat` truncation. -/
@[inline] def modSub (a b m : Nat) : Nat :=
  (a % m + m - b % m) % m

/-- Safe modular multiplication `(a * b) mod m`. -/
@[inline] def modMul (a b m : Nat) : Nat :=
  ((a % m) * (b % m)) % m

/-- Tail-recursive binary modular exponentiation `base ^ exp mod m`. -/
def powModLoop (m base exp acc : Nat) : Nat :=
  if exp = 0 then acc
  else
    let acc' := if exp % 2 == 1 then (acc * base) % m else acc
    powModLoop m ((base * base) % m) (exp / 2) acc'
termination_by exp
decreasing_by
  have hpos : 0 < exp := Nat.pos_of_ne_zero ‹_›
  omega

/-- Compute `base ^ exp mod m`. -/
@[inline] def powMod (base exp m : Nat) : Nat :=
  if m ≤ 1 then 0 else powModLoop m (base % m) exp 1

/-- Modular multiplicative inverse `a^(p - 2) mod p` via Fermat's little theorem. -/
@[inline] def modInvPrime (a p : Nat) : Nat :=
  powMod a (p - 2) p

/-- Extract bits of `n > 0` in most-significant-first order. -/
def natBitsBEAux (n : Nat) (acc : List Bool) : List Bool :=
  if n = 0 then acc
  else natBitsBEAux (n / 2) ((n % 2 == 1) :: acc)
termination_by n
decreasing_by
  have hpos : 0 < n := Nat.pos_of_ne_zero ‹_›
  omega

/-- Bits of `n` from MSB to LSB. -/
def natBitsBE (n : Nat) : List Bool :=
  natBitsBEAux n []

/-- 256-bit prime subgroup order `q = 2^255 + 95` of `E(𝔽_p)[q]`. -/
def ss512Q : Nat := (1 <<< 255) + 95

/-- Cofactor `h = (p + 1) / q` mapping `E(𝔽_p)` onto `E(𝔽_p)[q]`. -/
def ss512Cofactor : Nat := 4 * ((1 <<< 255) + 111)

/-- 513-bit supersingular base field prime `p = h · q - 1 ≡ 3 (mod 4)`. -/
def ss512P : Nat := ss512Cofactor * ss512Q - 1

/-- Cached MSB-to-LSB bit list of `ss512Q` with the leading `1` dropped (for Miller's loop). -/
def ss512QTailBits : List Bool :=
  (natBitsBE ss512Q).drop 1

/-! ## Quadratic Extension Field `𝔽_{p²} = 𝔽_p[i] / (i² + 1)` -/

/-- Element `re + im · i` of the quadratic extension `𝔽_{p²}` where `i² = -1`. -/
structure Fp2 where
  /-- Real component in `0 .. ss512P - 1`. -/
  re : Nat
  /-- Imaginary component in `0 .. ss512P - 1`. -/
  im : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Fp2

/-- Multiplicative identity `1 + 0·i ∈ 𝔽_{p²}`. -/
def one : Fp2 := ⟨1, 0⟩

/-- Frobenius conjugate `re - im·i = (re + im·i)^p` (since `p ≡ 3 mod 4`). -/
def conj (u : Fp2) : Fp2 :=
  ⟨u.re % ss512P, modSub 0 u.im ss512P⟩

/-- Multiplication in `𝔽_{p²}`: `(a + bi)(c + di) = (ac - bd) + (ad + bc)i`. -/
def mul (u v : Fp2) : Fp2 :=
  let ac := modMul u.re v.re ss512P
  let bd := modMul u.im v.im ss512P
  let ad := modMul u.re v.im ss512P
  let bc := modMul u.im v.re ss512P
  ⟨modSub ac bd ss512P, modAdd ad bc ss512P⟩

/-- Squaring in `𝔽_{p²}`. -/
def sq (u : Fp2) : Fp2 :=
  let a2 := modMul u.re u.re ss512P
  let b2 := modMul u.im u.im ss512P
  let ab2 := modMul 2 (modMul u.re u.im ss512P) ss512P
  ⟨modSub a2 b2 ss512P, ab2⟩

/-- Multiplicative inverse `(a - bi) / (a² + b²)` in `𝔽_{p²}`. -/
def inv (u : Fp2) : Fp2 :=
  let norm := modAdd (modMul u.re u.re ss512P) (modMul u.im u.im ss512P) ss512P
  let d := modInvPrime norm ss512P
  ⟨modMul u.re d ss512P, modMul (modSub 0 u.im ss512P) d ss512P⟩

/-- Binary exponentiation `u ^ e` in `𝔽_{p²}`. -/
def powLoop (base : Fp2) (exp : Nat) (acc : Fp2) : Fp2 :=
  if exp = 0 then acc
  else
    let acc' := if exp % 2 == 1 then mul acc base else acc
    powLoop (sq base) (exp / 2) acc'
termination_by exp
decreasing_by
  have hpos : 0 < exp := Nat.pos_of_ne_zero ‹_›
  omega

/-- Raise `u ∈ 𝔽_{p²}` to exponent `e : Nat`. -/
def pow (u : Fp2) (e : Nat) : Fp2 :=
  powLoop u e one

/-- Canonical 130-byte serialization of an `𝔽_{p²}` element (two 65-byte big-endian limbs). -/
def toBytes (u : Fp2) : ByteArray :=
  natToBytesBE (u.re % ss512P) 65 ++ natToBytesBE (u.im % ss512P) 65

end Fp2

/-! ## Elliptic Curve `E(𝔽_p) : y² = x³ + x` and Reduced Tate Pairing -/

/-- Point on the supersingular curve `y² = x³ + x` over `𝔽_p`. -/
inductive CurvePoint where
  /-- Point at infinity `𝒪`. -/
  | inf
  /-- Affine point `(x, y)` on `y² = x³ + x (mod p)`. -/
  | affine (x y : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Canonical order-`q` generator `G` of `E(𝔽_p)[q]` (derived from minimal `x = 2`). -/
def ss512Gen : CurvePoint :=
  let x0 := 2
  let rhs := modAdd (modMul x0 (modMul x0 x0 ss512P) ss512P) x0 ss512P
  let y0 := powMod rhs ((ss512P + 1) / 4) ss512P
  let rec mulInit (k : Nat) (base acc : CurvePoint) : CurvePoint :=
    if k = 0 then acc
    else
      let acc' := match acc, base with
        | .inf, Q => if k % 2 == 1 then Q else .inf
        | P, .inf => P
        | .affine x1 y1, .affine x2 y2 =>
            if k % 2 == 0 then acc
            else if x1 == x2 then
              if modAdd y1 y2 ss512P == 0 then .inf
              else
                let num := modAdd (modMul 3 (modMul x1 x1 ss512P) ss512P) 1 ss512P
                let lam := modMul num (modInvPrime (modMul 2 y1 ss512P) ss512P) ss512P
                let x3 := modSub (modSub (modMul lam lam ss512P) x1 ss512P) x2 ss512P
                .affine x3 (modSub (modMul lam (modSub x1 x3 ss512P) ss512P) y1 ss512P)
            else
              let lam := modMul (modSub y2 y1 ss512P)
                (modInvPrime (modSub x2 x1 ss512P) ss512P) ss512P
              let x3 := modSub (modSub (modMul lam lam ss512P) x1 ss512P) x2 ss512P
              .affine x3 (modSub (modMul lam (modSub x1 x3 ss512P) ss512P) y1 ss512P)
      let base' := match base with
        | .inf => .inf
        | .affine x1 y1 =>
            if y1 == 0 then .inf
            else
              let num := modAdd (modMul 3 (modMul x1 x1 ss512P) ss512P) 1 ss512P
              let lam := modMul num (modInvPrime (modMul 2 y1 ss512P) ss512P) ss512P
              let x3 := modSub (modSub (modMul lam lam ss512P) x1 ss512P) x1 ss512P
              .affine x3 (modSub (modMul lam (modSub x1 x3 ss512P) ss512P) y1 ss512P)
      mulInit (k / 2) base' acc'
  termination_by k
  decreasing_by
    have hpos : 0 < k := Nat.pos_of_ne_zero ‹_›
    omega
  mulInit ss512Cofactor (.affine x0 y0) .inf

namespace CurvePoint

/-- Check that an affine point satisfies `y² ≡ x³ + x (mod p)` with coordinates `< p`. -/
def onCurveB : CurvePoint → Bool
  | .inf => true
  | .affine x y =>
      x < ss512P && y < ss512P &&
        modMul y y ss512P == modAdd (modMul x (modMul x x ss512P) ss512P) x ss512P

/-- Group negation `-P` on `E(𝔽_p)`. -/
def neg : CurvePoint → CurvePoint
  | .inf => .inf
  | .affine x y => .affine (x % ss512P) (modSub 0 y ss512P)

/-- Group addition on `E(𝔽_p) : y² = x³ + x`. -/
def add : CurvePoint → CurvePoint → CurvePoint
  | .inf, Q => Q
  | P, .inf => P
  | .affine x1 y1, .affine x2 y2 =>
      if x1 == x2 then
        if modAdd y1 y2 ss512P == 0 then .inf
        else
          let num := modAdd (modMul 3 (modMul x1 x1 ss512P) ss512P) 1 ss512P
          let den := modInvPrime (modMul 2 y1 ss512P) ss512P
          let lam := modMul num den ss512P
          let x3 := modSub (modSub (modMul lam lam ss512P) x1 ss512P) x2 ss512P
          let y3 := modSub (modMul lam (modSub x1 x3 ss512P) ss512P) y1 ss512P
          .affine x3 y3
      else
        let num := modSub y2 y1 ss512P
        let den := modInvPrime (modSub x2 x1 ss512P) ss512P
        let lam := modMul num den ss512P
        let x3 := modSub (modSub (modMul lam lam ss512P) x1 ss512P) x2 ss512P
        let y3 := modSub (modMul lam (modSub x1 x3 ss512P) ss512P) y1 ss512P
        .affine x3 y3

/-- Group subtraction `P - Q = P + (-Q)` on `E(𝔽_p)`. -/
def sub (P Q : CurvePoint) : CurvePoint :=
  add P (neg Q)

/-- Double-and-add scalar multiplication `k • P` on `E(𝔽_p)`. -/
def mulLoop (k : Nat) (base acc : CurvePoint) : CurvePoint :=
  if k = 0 then acc
  else
    let acc' := if k % 2 == 1 then add acc base else acc
    mulLoop (k / 2) (add base base) acc'
termination_by k
decreasing_by
  have hpos : 0 < k := Nat.pos_of_ne_zero ‹_›
  omega

/-- Scalar multiplication `(k mod q) • P` on `E(𝔽_p)`. -/
def smulQ (k : Nat) (P : CurvePoint) : CurvePoint :=
  mulLoop (k % ss512Q) P .inf

/-- Raw integer scalar multiplication `k • P` (used for cofactor clearing and subgroup checks). -/
def smulNat (k : Nat) (P : CurvePoint) : CurvePoint :=
  mulLoop k P .inf

/-- Check membership in the prime-order subgroup `E(𝔽_p)[q]`. -/
def inSubgroupB (P : CurvePoint) : Bool :=
  P.onCurveB && smulNat ss512Q P == .inf

/-- Canonical byte serialization of a `CurvePoint` (for Fiat–Shamir transcripts). -/
def toBytes : CurvePoint → ByteArray
  | .inf => ByteArray.mk #[0x00]
  | .affine x y => ByteArray.mk #[0x01] ++ natToBytesBE (x % ss512P) 65 ++ natToBytesBE (y % ss512P) 65

/-- A point as one natural number: `2^1040 + x·2^520 + y` for an affine point (its `toBytes`
serialization read big-endian) and `0` for the point at infinity. -/
def toNat : CurvePoint → Nat
  | .inf => 0
  | .affine x y => (1 <<< 1040) + ((x % ss512P) <<< 520) + y % ss512P

/-- Decode a number written by `toNat`. A number is accepted only if it is exactly
`2^1040 + x·2^520 + y` with `x, y < p` and `(x, y)` a point of the order-`q` subgroup. The point
at infinity and points of any other order are refused, so each accepted number names one subgroup
point and each such point has one number. -/
def ofNat? (n : Nat) : Option CurvePoint :=
  let P := CurvePoint.affine ((n >>> 520) % (1 <<< 520)) (n % (1 <<< 520))
  if n >>> 1040 == 1 && P.inSubgroupB then some P else none

/-- Compact hex summary of a curve point for UI inspection. -/
def shortLabel : CurvePoint → String
  | .inf => "𝒪"
  | .affine x _ => "0x" ++ shortHex (bytesToHex (natToBytesBE x 65)) 8

end CurvePoint

/-- Evaluate chord/tangent line through `T1, T2 ∈ E(𝔽_p)` at distorted point `ϕ(Q) = (-x_Q, i·y_Q)`. -/
def millerLineEval (T1 T2 : CurvePoint) (xQ yQ : Nat) : Fp2 :=
  match T1, T2 with
  | .affine x1 y1, .affine x2 y2 =>
      if x1 == x2 && modAdd y1 y2 ss512P == 0 then
        Fp2.one
      else
        let lam :=
          if x1 == x2 then
            let num := modAdd (modMul 3 (modMul x1 x1 ss512P) ss512P) 1 ss512P
            modMul num (modInvPrime (modMul 2 y1 ss512P) ss512P) ss512P
          else
            modMul (modSub y2 y1 ss512P) (modInvPrime (modSub x2 x1 ss512P) ss512P) ss512P
        let rx := modSub 0 xQ ss512P
        let re := modSub (modSub 0 y1 ss512P) (modMul lam (modSub rx x1 ss512P) ss512P) ss512P
        ⟨re, yQ % ss512P⟩
  | _, _ => Fp2.one

/-- Miller loop step iterating over tail bits of `ss512Q`. -/
def millerLoopAux (P : CurvePoint) (xQ yQ : Nat) :
    List Bool → CurvePoint → Fp2 → Fp2
  | [], _, f => f
  | bit :: rest, T, f =>
      let fDbl := Fp2.mul (Fp2.sq f) (millerLineEval T T xQ yQ)
      let TDbl := CurvePoint.add T T
      if bit then
        let fAdd := Fp2.mul fDbl (millerLineEval TDbl P xQ yQ)
        millerLoopAux P xQ yQ rest (CurvePoint.add TDbl P) fAdd
      else
        millerLoopAux P xQ yQ rest TDbl fDbl

/-- Symmetric reduced Tate pairing `e(P, Q) = f_{q, P}(ϕ(Q))^((p² - 1)/q) ∈ μ_q ⊂ 𝔽_{p²}*`. -/
def tatePairing (P Q : CurvePoint) : Fp2 :=
  match P, Q with
  | .affine _ _, .affine xQ yQ =>
      let f := millerLoopAux P xQ yQ ss512QTailBits P Fp2.one
      let z := Fp2.mul (Fp2.conj f) (Fp2.inv f)
      Fp2.pow z ss512Cofactor
  | _, _ => Fp2.one

/-- Multiplicative multi-pairing `∏ᵢ e(Ps[i], Qs[i]) ∈ μ_q ⊂ 𝔽_{p²}*`. -/
def execMultiPair : List CurvePoint → List CurvePoint → Fp2
  | [], _ => Fp2.one
  | _, [] => Fp2.one
  | P :: Ps, Q :: Qs => Fp2.mul (tatePairing P Q) (execMultiPair Ps Qs)

/-! ## Random-Oracle Instantiations (`H₁`, `H₂`, `KDF`), Commitment, and DEM -/

/-- Prefix-free domain-separated byte serialization of an `EventAtom` across `.sig`, `.time`,
`.snark`, `.pubWitness`, `.kzg`, and nested `.after`. -/
def serializeEventAtom : EventAtom → ByteArray
  | .sig oid tag =>
      s!"Sig|{oid.length}:{oid}|{tag.length}:{tag}".toUTF8
  | .time ep =>
      s!"Time|{ep}".toUTF8
  | .snark a2 a1 a0 y =>
      s!"Snark|{a2}|{a1}|{a0}|{y}".toUTF8
  | .pubWitness k t =>
      s!"PubWitness|{k.slug}|{t}".toUTF8
  | .kzg pid z y =>
      s!"Kzg|{pid.length}:{pid}|{z}|{y}".toUTF8
  | .after anchor d =>
      let inner := serializeEventAtom anchor
      s!"After|{d}|{inner.size}:".toUTF8 ++ inner

/-- Canonical domain-separated byte serialization of a `SignedLit` across all condition classes
so distinct regimes never alias. -/
def serializeSignedLit (l : SignedLit) : ByteArray :=
  let polStr := if l.expected then "|1".toUTF8 else "|0".toUTF8
  "VeriDisclose.Lit.v6|".toUTF8 ++ serializeEventAtom l.atom ++ polStr

/-- Deterministic try-and-increment hash-to-curve `H₁ : ByteArray → E(𝔽_p)[q]`. -/
def hashLitToCurveLoop (seed : ByteArray) : Nat → CurvePoint
  | 0 => ss512Gen
  | rem + 1 =>
      let ctr := 64 - (rem + 1)
      let digest := Sha256.mgf1 (seed ++ Sha256.u32be ctr.toUInt32) 65
      let x := bytesToNatBE digest % ss512P
      let rhs := modAdd (modMul x (modMul x x ss512P) ss512P) x ss512P
      if rhs != 0 && powMod rhs ((ss512P - 1) / 2) ss512P == 1 then
        let y := powMod rhs ((ss512P + 1) / 4) ss512P
        let pt := CurvePoint.smulNat ss512Cofactor (.affine x y)
        match pt with
        | .inf => hashLitToCurveLoop seed rem
        | .affine _ _ => pt
      else
        hashLitToCurveLoop seed rem

/-- Hash a `SignedLit` into the order-`q` subgroup `G₁ = E(𝔽_p)[q]`. -/
def hashToG1 (l : SignedLit) : CurvePoint :=
  hashLitToCurveLoop ("VeriDisclose.H1|".toUTF8 ++ serializeSignedLit l) 64

/-- Independent nothing-up-my-sleeve Pedersen blinding generator `H ∈ E(𝔽_p)[q]` (unknown dlog). -/
def pedersenH : CurvePoint :=
  hashLitToCurveLoop "VeriDisclose.PedersenH.v1|".toUTF8 64

/-- Hash a pairing target element `z ∈ 𝔽_{p²}` into a scalar in `0 .. ss512Q - 1`. -/
def hashGTToScalar (z : Fp2) : Nat :=
  let digest := Sha256.mgf1 ("VeriDisclose.H2|".toUTF8 ++ z.toBytes) 48
  bytesToNatBE digest % ss512Q

/-- Derive a 32-byte symmetric encryption key and 32-byte MAC key from root scalar `k₀`. -/
def deriveSymKeys (k0 : Nat) : ByteArray × ByteArray :=
  let material := Sha256.mgf1 ("VeriDisclose.KDF|".toUTF8 ++ natToBytesBE (k0 % ss512Q) 32) 64
  (material.extract 0 32, material.extract 32 64)

/-- Compute 32-byte binding commitment `HMAC-SHA256(opening, "VeriDisclose.Commit|" || secret)`. -/
def commitSecret (secret opening : ByteArray) : ByteArray :=
  Sha256.hmacSha256 opening ("VeriDisclose.Commit.v1|".toUTF8 ++ secret)

/-- Authenticated payload ciphertext (`MGF1-SHA256` stream XOR + `HMAC-SHA256` tag). -/
structure ExecPayloadCt where
  /-- Stream-encrypted `(secretLen[4B] || secret || opening[32B])`. -/
  ciphertext : ByteArray
  /-- 32-byte `HMAC-SHA256` authentication tag over `ciphertext`. -/
  macTag : ByteArray
  deriving DecidableEq, Inhabited

/-- Encrypt `(secret, opening)` using Encrypt-then-MAC derived from `k₀`. -/
def encryptPayload (k0 : Nat) (secret opening : ByteArray) : ExecPayloadCt :=
  let (encKey, macKey) := deriveSymKeys k0
  let plain := Sha256.u32be secret.size.toUInt32 ++ secret ++ opening
  let stream := Sha256.mgf1 ("VeriDisclose.Stream|".toUTF8 ++ encKey) plain.size
  let ct := xorBytes plain stream
  let tag := Sha256.hmacSha256 macKey ("VeriDisclose.MAC|".toUTF8 ++ ct)
  { ciphertext := ct, macTag := tag }

/-- Verify MAC tag and decrypt `(secret, opening)` under `k₀`. -/
def decryptPayload (k0 : Nat) (payload : ExecPayloadCt) : Option (ByteArray × ByteArray) := do
  let (encKey, macKey) := deriveSymKeys k0
  let expectedTag := Sha256.hmacSha256 macKey ("VeriDisclose.MAC|".toUTF8 ++ payload.ciphertext)
  guard (expectedTag == payload.macTag)
  guard (payload.ciphertext.size ≥ 36)
  let stream := Sha256.mgf1 ("VeriDisclose.Stream|".toUTF8 ++ encKey) payload.ciphertext.size
  let plain := xorBytes payload.ciphertext stream
  let secLen :=
    (plain[0]!.toNat * 16777216) + (plain[1]!.toNat * 65536) +
      (plain[2]!.toNat * 256) + plain[3]!.toNat
  guard (4 + secLen + 32 == plain.size)
  let secret := plain.extract 4 (4 + secLen)
  let opening := plain.extract (4 + secLen) plain.size
  some (secret, opening)

/-! ## Zero-Bias OS CSPRNG Scalar Rejection Sampling and `DepositCoins` -/

/-- Exact rejection-sampling filter mapping a 32-byte OS CSPRNG block to `some cand` iff
`cand < ss512Q`. Every `v ∈ 0 .. ss512Q - 1` (including `0`) has unique 32-byte preimage
`natToBytesBE v 32`. -/
def acceptScalarCandidate (raw : ByteArray) : Option Nat :=
  if raw.size != 32 then none
  else
    let cand := bytesToNatBE raw
    if cand < ss512Q then some cand else none

/-- Sample an unbiased uniform field element in `0 .. ss512Q - 1` (including `0`) from the OS
CSPRNG (`IO.getRandomBytes 32`). -/
partial def sampleUniformScalarIO : IO Nat := do
  let raw ← IO.getRandomBytes 32
  match acceptScalarCandidate raw with
  | some x => return x
  | none => sampleUniformScalarIO

/-- Draw `n` independent uniform scalars in `0 .. ss512Q - 1` from the OS CSPRNG. -/
def sampleUniformScalarListIO : Nat → IO (List Nat)
  | 0 => return []
  | n + 1 => do
      let x ← sampleUniformScalarIO
      let xs ← sampleUniformScalarListIO n
      return x :: xs

/-- Fresh per-deposit cryptographic coins drawn from the OS CSPRNG before invoking pure
`execDepositWithCoins` / `EditorState.update`. -/
structure DepositCoins where
  /-- 32-byte uniform commitment opening drawn via `IO.getRandomBytes 32`. -/
  opening : ByteArray
  /-- Uniform root scalar `k₀ ∈ 0 .. ss512Q - 1`. -/
  rootScalar : Nat
  /-- Independent uniform field elements `∈ 0 .. ss512Q - 1` consumed by `execShareTree`. -/
  shareScalars : List Nat
  /-- Independent uniform ephemeral scalars `r_i ∈ 0 .. ss512Q - 1` for leaf WE ciphertexts. -/
  leafScalars : List Nat
  deriving DecidableEq, Inhabited

/-- Sample all fresh per-deposit coins required for `mp : MonotonePolicy` from the OS CSPRNG. -/
def sampleDepositCoinsIO (mp : MonotonePolicy) : IO DepositCoins := do
  let opening ← IO.getRandomBytes 32
  let k0 ← sampleUniformScalarIO
  let shareSc ← sampleUniformScalarListIO mp.shareCoinCount
  let leafSc ← sampleUniformScalarListIO mp.leafCount
  return {
    opening := opening
    rootScalar := k0
    shareScalars := shareSc
    leafScalars := leafSc
  }

/-! ## Polynomial Arithmetic, Regime A (KZG Linear WE), and Regime C (ZK R1CS Bridge) -/

/-- Horner polynomial evaluation over `𝔽_q` (`[c₀, c₁, …, c_d]` represents `∑ cᵢ xⁱ`). -/
def evalPolyModQ : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => modAdd c (modMul x (evalPolyModQ cs x) ss512Q) ss512Q

/-- Exact polynomial quotient `(f(X) - f(z)) / (X - z)` in `𝔽_q[X]` (in low-to-high coeff order). -/
def polyQuotientAtModQ : List Nat → Nat → List Nat
  | [], _ => []
  | [_], _ => []
  | _ :: g, z =>
      let gz := evalPolyModQ g (z % ss512Q)
      gz :: polyQuotientAtModQ g z

/-- Multi-scalar evaluation `∑ᵢ coeffs[i] • srsPowers[i]` in `E(𝔽_p)[q]` without knowing `τ`. -/
def evalPolyInCurve : List CurvePoint → List Nat → CurvePoint
  | [], _ => .inf
  | _, [] => .inf
  | P :: Ps, c :: cs =>
      CurvePoint.add (CurvePoint.smulQ c P) (evalPolyInCurve Ps cs)

/-- Coefficient-wise polynomial addition over `𝔽_q`. -/
def polyAddModQ : List Nat → List Nat → List Nat
  | [], ys => ys.map (· % ss512Q)
  | xs, [] => xs.map (· % ss512Q)
  | x :: xs, y :: ys => modAdd x y ss512Q :: polyAddModQ xs ys

/-- Scale a polynomial over `𝔽_q` by scalar `k`. -/
def polyScaleModQ (k : Nat) (p : List Nat) : List Nat :=
  p.map (fun c ↦ modMul k c ss512Q)

/-- Multiply polynomial `p(X)` by linear factor `(X - r)` over `𝔽_q`. -/
def polyMulXSubModQ (r : Nat) (p : List Nat) : List Nat :=
  let negR := modSub 0 r ss512Q
  polyAddModQ (0 :: p) (polyScaleModQ negR p)

/-- Exact Lagrange interpolation of a public data vector `[v₀, v₁, …, v_{m-1}]` at indices
`0, 1, …, m - 1` into a polynomial `F(X) ∈ 𝔽_q[X]` satisfying `F(i) ≡ vᵢ (mod q)` (EIP-4844 /
KZG vector commitment encoding). -/
def interpolateEntriesModQ (vals : List Nat) : List Nat :=
  let indices := List.range vals.length
  (List.zipIdx vals).foldl (fun acc (vi, i) ↦
    let others := indices.filter (· != i)
    let numPoly := others.foldl (fun p j ↦ polyMulXSubModQ j p) [1]
    let den := others.foldl (fun d j ↦ modMul d (modSub i j ss512Q) ss512Q) 1
    let scale := modMul (vi % ss512Q) (modInvPrime den ss512Q) ss512Q
    polyAddModQ acc (polyScaleModQ scale numPoly)) []

/-- Public KZG Structured Reference String (`[G, τG, τ²G, τ³G, τ⁴G]` and `srsG2 = τG`; `τ` discarded). -/
structure ExecKzgPublicParams where
  /-- Powers `[G, τ•G, τ²•G, τ³•G, τ⁴•G]` for degree-4 blinded commitments & degree-3 openings. -/
  srsG1Powers : List CurvePoint
  /-- Degree-1 SRS point `τ • G` used by public linear pairing WE encryption & verification. -/
  srsG2 : CurvePoint
  deriving DecidableEq, Repr, Inhabited

/-- Blinded KZG-committed sealed record batch (Regime A — commit-then-reveal with 0 signers).
Slots `0..3` hold the committed record values `[v₀, v₁, v₂, v₃]` while slot `4` holds a random
blinding scalar `b ∈ 𝔽_q` so `commitment = F(τ)•G` is information-theoretically hiding until
individual slots are opened. -/
structure ExecKzgEntry where
  /-- Commitment identifier (`"trial"`, `"offer"`, `"c6"`, etc.). -/
  id : String
  /-- Human-readable commitment name (`"Clinical Trial"`, `"Buyout Offer"`, etc.). -/
  displayName : String
  /-- Optional variable names (`["Passed", "Efficacy"]`, `["Price"]`, etc.). -/
  varNames : List String := []
  /-- Indexed committed values `[v₀, v₁, …]` (hidden behind `commitment` until opened). -/
  tableEntries : List Nat
  /-- Public hiding KZG commitment point `C = F(τ) • G ∈ E(𝔽_p)[q]`. -/
  commitment : CurvePoint
  /-- Interpolated blinded polynomial coefficients `F(X)` (`F(k) = blindingScalar`;
  never read by `execDepositWithCoins`, `execDisclose`, or `execVerifyDisclosure`). -/
  proverCoeffs : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- Human-readable label for variable index `z` of commitment `e`. -/
def ExecKzgEntry.varLabel (e : ExecKzgEntry) (z : Nat) : String :=
  match e.varNames[z]? with
  | some nm => if nm.trimAscii.isEmpty then s!"x{z + 1}" else nm
  | none => s!"x{z + 1}"

/-- Build a hiding KZG commitment from `entries = [v₀, …]` and `blindingScalar ∈ 𝔽_q`. -/
def mkCommittedRecord (powers : List CurvePoint)
    (id displayName : String) (entries : List Nat) (blindingScalar : Nat := 0)
    (varNames : List String := []) : ExecKzgEntry :=
  let coeffs := interpolateEntriesModQ (entries ++ [blindingScalar % ss512Q])
  { id := id
    displayName := displayName
    varNames := varNames
    tableEntries := entries
    commitment := evalPolyInCurve powers coeffs
    proverCoeffs := coeffs }

/-- Compute `[G, τ•G, τ²•G, …, τ^{count-1}•G]` on `E(𝔽_p)[q]`. -/
def mkKzgG1Powers (tau : Nat) : Nat → CurvePoint → List CurvePoint
  | 0, _ => []
  | k + 1, cur => cur :: mkKzgG1Powers tau k (CurvePoint.smulQ tau cur)

/-- Build the catalog of 5 single-blob blinded KZG Commitments on the Ledger:
- `"trial"`: Clinical Trial (`1` = passed, `0` = failed)
- `"exam"`: Contest Answer (`42`)
- `"offer"`: Buyout Offer (`250`)
- `"draw"`: Raffle Ticket (`742`)
- `"audit"`: Security Audit (`2` findings) -/
def mkKzgCatalogFromPowers (powers : List CurvePoint)
    (trialVal examVal offerVal drawVal auditVal : Nat)
    (b0 b1 b2 b3 b4 : Nat) : List ExecKzgEntry := [
  mkCommittedRecord powers "trial" "Clinical Trial" [trialVal] b0,
  mkCommittedRecord powers "exam" "Contest Answer" [examVal] b1,
  mkCommittedRecord powers "offer" "Buyout Offer" [offerVal] b2,
  mkCommittedRecord powers "draw" "Raffle Ticket" [drawVal] b3,
  mkCommittedRecord powers "audit" "Security Audit" [auditVal] b4
]

/-- Deterministic public KZG SRS and blinded `Commitment` catalog, discarding `τ`. -/
def defaultKzgRegistry : ExecKzgPublicParams × List ExecKzgEntry :=
  let digest := Sha256.mgf1 "VeriDisclose.DemoKzgCeremony.v2".toUTF8 48
  let tau := 5 + (bytesToNatBE digest % (ss512Q - 6))
  let tauG := CurvePoint.smulQ tau ss512Gen
  let powers := mkKzgG1Powers tau 7 ss512Gen
  let srs : ExecKzgPublicParams := {
    srsG1Powers := powers
    srsG2 := tauG
  }
  let bSeed := fun tag ↦
    bytesToNatBE (Sha256.mgf1 ("VeriDisclose.KzgBlind|" ++ tag).toUTF8 48) % ss512Q
  (srs, mkKzgCatalogFromPowers powers 1 42 250 742 2
    (bSeed "trial") (bSeed "exam") (bSeed "offer") (bSeed "draw") (bSeed "audit"))

/-- Sample a fresh OS-CSPRNG world KZG setup: discards random `τ` after computing `[G..τ⁶G]`,
draws randomized single-blob commitments (`Clinical Trial`, `Contest Answer`, `Buyout Offer`,
`Raffle Ticket`, `Security Audit`), and blinds each commitment with an independent `bᵢ ←$ 𝔽_q`. -/
def sampleRandomKzgWorldIO : IO (ExecKzgPublicParams × List ExecKzgEntry) := do
  let rawTau ← sampleUniformScalarIO
  let tau := if rawTau < 5 || rawTau + 2 ≥ ss512Q then 11 else rawTau
  let tauG := CurvePoint.smulQ tau ss512Gen
  let powers := mkKzgG1Powers tau 7 ss512Gen
  let srs : ExecKzgPublicParams := {
    srsG1Powers := powers
    srsG2 := tauG
  }
  let rb ← IO.getRandomBytes 8
  let trialVal := if rb[0]!.toNat % 100 < 75 then 1 else 0
  let examVal := if rb[1]!.toNat % 100 < 72 then 42 else 37
  let offerVal := if rb[2]!.toNat % 100 < 70 then 250 else 200
  let drawVal := if rb[3]!.toNat % 100 < 68 then 742 else 319
  let auditVal := if rb[4]!.toNat % 100 < 50 then 2 else if rb[4]!.toNat % 100 < 72 then 1 else 0
  let b0 ← sampleUniformScalarIO
  let b1 ← sampleUniformScalarIO
  let b2 ← sampleUniformScalarIO
  let b3 ← sampleUniformScalarIO
  let b4 ← sampleUniformScalarIO
  return (srs, mkKzgCatalogFromPowers powers trialVal examVal offerVal drawVal auditVal b0 b1 b2 b3 b4)

/-- Executable Multi-Term Linear Pairing Statement (`∏ᵢ e(πᵢ, bases[i]) == target`). -/
structure ExecLinearStmt where
  /-- Verification basis points `[Q₁, …, Qₘ] ∈ E(𝔽_p)[q]ᵐ`. -/
  bases : List CurvePoint
  /-- Pairing target `T ∈ μ_q ⊂ 𝔽_{p²}*`. -/
  target : Fp2
  deriving DecidableEq, Repr, Inhabited

/-- Verify a multi-element `witness : List CurvePoint` against `stmt : ExecLinearStmt`. -/
def execVerifyLinearWitness (stmt : ExecLinearStmt) (witness : List CurvePoint) : Bool :=
  witness.length == stmt.bases.length &&
    witness.all CurvePoint.inSubgroupB &&
    stmt.bases.all CurvePoint.onCurveB &&
    execMultiPair witness stmt.bases == stmt.target

/-- Client-side trustless KZG Witness Prover (Regime A): using only `srs.srsG1Powers` and
`entry.proverCoeffs` (zero signers, zero `τ`), computes either:
- the 1-element KZG evaluation witness `[q(τ)•G]` for `(kzg, true)` if `f(z) ≡ y (mod q)`, or
- the 2-element Bézout disequality witness `[c•G, (-c·q(τ))•G]` for `(kzg, false)` if `f(z) ≢ y`. -/
def execProveKzgOpening (srs : ExecKzgPublicParams) (entry : ExecKzgEntry)
    (z y : Nat) : SignedLit × List CurvePoint :=
  let yActual := evalPolyModQ entry.proverCoeffs (z % ss512Q)
  let qCoeffs := polyQuotientAtModQ entry.proverCoeffs (z % ss512Q)
  let qPt := evalPolyInCurve srs.srsG1Powers qCoeffs
  if yActual == y % ss512Q then
    ({ atom := .kzg entry.id z y, expected := true }, [qPt])
  else
    let delta := modSub yActual (y % ss512Q) ss512Q
    let c := modInvPrime delta ss512Q
    let negC := modSub 0 c ss512Q
    ({ atom := .kzg entry.id z y, expected := false },
      [CurvePoint.smulQ c ss512Gen, CurvePoint.smulQ negC qPt])

/-- Non-Interactive Zero-Knowledge (Fiat–Shamir Pedersen R1CS) proof for the quadratic relation
`∃ w ∈ 𝔽_q, w² + w ≡ y (mod q)` (used by the Regime C stateless zkSNARK bridge). -/
structure ExecR1csZkProof where
  /-- Hiding Pedersen commitment `C_w = w • G + r_w • H`. -/
  commW : CurvePoint
  /-- Linear opening announcement `A₁ = k_w • G + k_r • H`. -/
  ann1 : CurvePoint
  /-- Quadratic R1CS announcement `A₂ = k_w • C_w + k_α • H`. -/
  ann2 : CurvePoint
  /-- Masked witness response `z_w = k_w + e · w mod q`. -/
  zW : Nat
  /-- Masked randomness response `z_r = k_r + e · r_w mod q`. -/
  zR : Nat
  /-- Masked cross-term response `z_α = k_α - e · r_w(w + 1) mod q`. -/
  zAlpha : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Compute Fiat–Shamir challenge `e ∈ 0 .. ss512Q - 1` for a general quadratic/linear witness NIZK. -/
def r1csFiatShamirChallenge (a2 a1 a0 y : Nat)
    (commW ann1 ann2 : CurvePoint) : Nat :=
  let tr :=
    s!"VeriDisclose.FS.PolyWitness.v2|{a2 % ss512Q}|{a1 % ss512Q}|{a0 % ss512Q}|{y % ss512Q}|".toUTF8 ++
      commW.toBytes ++ ann1.toBytes ++ ann2.toBytes
  bytesToNatBE (Sha256.mgf1 tr 48) % ss512Q

/-- Deterministic Zero-Knowledge Prover for `a₂·w² + a₁·w + a₀ ≡ y (mod q)` given secret witness
`w` and blinding scalars `(rW, kW, kR, kAlpha) ∈ (𝔽_q)⁴`. -/
def execProveR1csDet (a2 a1 a0 y w rW kW kR kAlpha : Nat) : ExecR1csZkProof :=
  let a2q := a2 % ss512Q
  let a1q := a1 % ss512Q
  let a0q := a0 % ss512Q
  let yq := y % ss512Q
  let w0 := w % ss512Q
  let r0 := rW % ss512Q
  let kw0 := kW % ss512Q
  let kr0 := kR % ss512Q
  let ka0 := kAlpha % ss512Q
  let commW := CurvePoint.add (CurvePoint.smulQ w0 ss512Gen) (CurvePoint.smulQ r0 pedersenH)
  let scaledCw := CurvePoint.smulQ a2q commW
  let ann1 := CurvePoint.add (CurvePoint.smulQ kw0 ss512Gen) (CurvePoint.smulQ kr0 pedersenH)
  let ann2 := CurvePoint.add (CurvePoint.smulQ kw0 scaledCw) (CurvePoint.smulQ ka0 pedersenH)
  let e := r1csFiatShamirChallenge a2q a1q a0q yq commW ann1 ann2
  let linFactor := modAdd (modMul a2q w0 ss512Q) a1q ss512Q
  let negAlpha := modSub 0 (modMul r0 linFactor ss512Q) ss512Q
  { commW := commW
    ann1 := ann1
    ann2 := ann2
    zW := modAdd kw0 (modMul e w0 ss512Q) ss512Q
    zR := modAdd kr0 (modMul e r0 ss512Q) ss512Q
    zAlpha := modAdd ka0 (modMul e negAlpha ss512Q) ss512Q }

/-- Randomized Zero-Knowledge Polynomial Witness Prover drawing OS CSPRNG blinding scalars. -/
def execProveR1csIO (a2 a1 a0 y w : Nat) : IO ExecR1csZkProof := do
  let rW ← sampleUniformScalarIO
  let kW ← sampleUniformScalarIO
  let kR ← sampleUniformScalarIO
  let kAlpha ← sampleUniformScalarIO
  return execProveR1csDet a2 a1 a0 y w rW kW kR kAlpha

/-- Stateless Zero-Knowledge Verifier for `∃ w ∈ 𝔽_q, a₂·w² + a₁·w + a₀ ≡ y (mod q)` — verifies
`π` without seeing private witness `w`. -/
def execVerifyR1csNizk (a2 a1 a0 y : Nat) (π : ExecR1csZkProof) : Bool :=
  π.commW.inSubgroupB && π.ann1.inSubgroupB && π.ann2.inSubgroupB &&
    π.zW < ss512Q && π.zR < ss512Q && π.zAlpha < ss512Q &&
    let a2q := a2 % ss512Q
    let a1q := a1 % ss512Q
    let a0q := a0 % ss512Q
    let yq := y % ss512Q
    let e := r1csFiatShamirChallenge a2q a1q a0q yq π.commW π.ann1 π.ann2
    let lhs1 := CurvePoint.add (CurvePoint.smulQ π.zW ss512Gen) (CurvePoint.smulQ π.zR pedersenH)
    let rhs1 := CurvePoint.add π.ann1 (CurvePoint.smulQ e π.commW)
    let scaledCw := CurvePoint.smulQ a2q π.commW
    let rhsTarget := CurvePoint.sub
      (CurvePoint.smulQ (modSub yq a0q ss512Q) ss512Gen)
      (CurvePoint.smulQ a1q π.commW)
    let lhs2 := CurvePoint.add (CurvePoint.smulQ π.zW scaledCw) (CurvePoint.smulQ π.zAlpha pedersenH)
    let rhs2 := CurvePoint.add π.ann2 (CurvePoint.smulQ e rhsTarget)
    lhs1 == rhs1 && lhs2 == rhs2

/-- Fiat–Shamir challenge `e ∈ 0 .. q - 1` of the point-statement proof: SHA-256 (MGF1, 48 bytes)
over the domain string, the coefficients in decimal, and the serializations of `Y`, `C_w`, `A₁`
and `A₂`. Callers pass coefficients below `q`. -/
def r1csFiatShamirChallengeV3 (a2 a1 a0 : Nat) (Y commW ann1 ann2 : CurvePoint) : Nat :=
  let tr :=
    s!"VeriDisclose.FS.PolyWitness.v3|{a2}|{a1}|{a0}|".toUTF8 ++
      Y.toBytes ++ commW.toBytes ++ ann1.toBytes ++ ann2.toBytes
  bytesToNatBE (Sha256.mgf1 tr 48) % ss512Q

/-- Deterministic prover for the point statement `Y = (a₂·w² + a₁·w + a₀)·G`, given the number `w`
and blinding scalars `(rW, kW, kR, kAlpha)`. `Y` only enters the challenge: a proof made with a
`w` that does not satisfy the statement fails the verifier's second equation. -/
def execProveR1csDetV3 (a2 a1 a0 : Nat) (Y : CurvePoint) (w rW kW kR kAlpha : Nat) :
    ExecR1csZkProof :=
  let a2q := a2 % ss512Q
  let a1q := a1 % ss512Q
  let a0q := a0 % ss512Q
  let w0 := w % ss512Q
  let r0 := rW % ss512Q
  let kw0 := kW % ss512Q
  let kr0 := kR % ss512Q
  let ka0 := kAlpha % ss512Q
  let commW := CurvePoint.add (CurvePoint.smulQ w0 ss512Gen) (CurvePoint.smulQ r0 pedersenH)
  let scaledCw := CurvePoint.smulQ a2q commW
  let ann1 := CurvePoint.add (CurvePoint.smulQ kw0 ss512Gen) (CurvePoint.smulQ kr0 pedersenH)
  let ann2 := CurvePoint.add (CurvePoint.smulQ kw0 scaledCw) (CurvePoint.smulQ ka0 pedersenH)
  let e := r1csFiatShamirChallengeV3 a2q a1q a0q Y commW ann1 ann2
  let linFactor := modAdd (modMul a2q w0 ss512Q) a1q ss512Q
  let negAlpha := modSub 0 (modMul r0 linFactor ss512Q) ss512Q
  { commW := commW
    ann1 := ann1
    ann2 := ann2
    zW := modAdd kw0 (modMul e w0 ss512Q) ss512Q
    zR := modAdd kr0 (modMul e r0 ss512Q) ss512Q
    zAlpha := modAdd ka0 (modMul e negAlpha ss512Q) ss512Q }

/-- Randomized prover for the point statement encoded by `y` (see `CurvePoint.toNat`), drawing
blinding scalars from the OS CSPRNG. When `y` does not decode, the proof is made against the
point at infinity and no verifier accepts it. -/
def execProveR1csV3IO (a2 a1 a0 y w : Nat) : IO ExecR1csZkProof := do
  let rW ← sampleUniformScalarIO
  let kW ← sampleUniformScalarIO
  let kR ← sampleUniformScalarIO
  let kAlpha ← sampleUniformScalarIO
  return execProveR1csDetV3 a2 a1 a0 ((CurvePoint.ofNat? y).getD .inf) w rW kW kR kAlpha

/-- Verifier for the point statement. With `Y` the point encoded by `y`, it accepts `π` only as a
proof of knowledge of `w` and `β` with `Y = (a₂·w² + a₁·w + a₀)·G + β·H`. For a `Y` that was
computed as `P(w₀)·G`, a prover who does not know `log_G H` can only have `β = 0`, so `w` is a
root of `P(w) = P(w₀)`: `w₀` itself or the other root of that quadratic.

Checks, cheapest first: coefficients and responses are below `q`; the polynomial is not constant
(`a₂ = a₁ = 0` would hold for every `w`); `y` decodes to a point of the order-`q` subgroup (a
`Y` with a small-order component would let a false statement pass for some challenges); the
three commitments are in the subgroup; and the two equations
`z_w·G + z_r·H = A₁ + e·C_w` and `z_w·(a₂·C_w) + z_α·H = A₂ + e·(Y − a₀·G − a₁·C_w)`. -/
def execVerifyR1csNizkV3 (a2 a1 a0 y : Nat) (π : ExecR1csZkProof) : Bool :=
  a2 < ss512Q && a1 < ss512Q && a0 < ss512Q && !(a2 == 0 && a1 == 0) &&
    π.zW < ss512Q && π.zR < ss512Q && π.zAlpha < ss512Q &&
    match CurvePoint.ofNat? y with
    | none => false
    | some Y =>
        π.commW.inSubgroupB && π.ann1.inSubgroupB && π.ann2.inSubgroupB &&
          let e := r1csFiatShamirChallengeV3 a2 a1 a0 Y π.commW π.ann1 π.ann2
          let lhs1 :=
            CurvePoint.add (CurvePoint.smulQ π.zW ss512Gen) (CurvePoint.smulQ π.zR pedersenH)
          let rhs1 := CurvePoint.add π.ann1 (CurvePoint.smulQ e π.commW)
          let scaledCw := CurvePoint.smulQ a2 π.commW
          let rhsTarget := CurvePoint.sub
            (CurvePoint.sub Y (CurvePoint.smulQ a0 ss512Gen))
            (CurvePoint.smulQ a1 π.commW)
          let lhs2 :=
            CurvePoint.add (CurvePoint.smulQ π.zW scaledCw) (CurvePoint.smulQ π.zAlpha pedersenH)
          let rhs2 := CurvePoint.add π.ann2 (CurvePoint.smulQ e rhsTarget)
          lhs1 == rhs1 && lhs2 == rhs2

/-- Public value `y = a₂·w² + a₁·w + a₀ (mod q)` of the `Private Proof` statement that witness `w`
satisfies. -/
def zkStatementY (a2 a1 a0 w : Nat) : Nat :=
  evalPolyModQ [a0 % ss512Q, a1 % ss512Q, a2 % ss512Q] (w % ss512Q)

/-- Public statement of a private code, as the one number stored in the policy atom
`EventAtom.snark a2 a1 a0 y`, for the holder's number `w`. Everything that creates or checks a
statement goes through this function, so the form of the statement is decided in one place. -/
def zkStatementNat (a2 a1 a0 w : Nat) : Nat :=
  zkStatementY a2 a1 a0 w

/-- Witness scalar of a secret phrase: SHA-256 over a domain prefix, mapped into `1 .. q - 1`.
The phrase itself is never stored; only the statement computed from this scalar is published.
A short or guessable phrase can still be found by trying candidates against that statement. -/
def phraseToZkScalar (phrase : String) : Nat :=
  1 + bytesToNatBE (Sha256.sha256 ("ConDiS.Phrase.v1|" ++ phrase).toUTF8) % (ss512Q - 1)

/-! ## Public-Witness Cryptographic Predicates (Factoring, SHA-256 Preimage, Discrete Log, PoW) -/

/-- 3-digit SHA-256 hashlock tag `SHA256("VeriDisclose.PubWitness.Hash|" || w) mod 1000`. -/
def sha256TagMod1000 (w : Nat) : Nat :=
  let h := Sha256.sha256 ("VeriDisclose.PubWitness.Hash|" ++ toString w).toUTF8
  ((h[0]!.toNat * 65536) + (h[1]!.toNat * 256) + (h[2]!.toNat)) % 1000

/-- Check `≥ 9` leading zero bits on `SHA256("VeriDisclose.PubWitness.PoW|" || challenge || ":" || w)`
(`challenge == 0` is reserved as an unsatisfiable sentinel for negative-proof testing). -/
def verifyPowNonce9Bits (challenge w : Nat) : Bool :=
  if challenge == 0 then false
  else
    let h := Sha256.sha256 s!"VeriDisclose.PubWitness.PoW|{challenge}:{w}".toUTF8
    h[0]!.toNat == 0 && h[1]!.toNat < 128

/-! ### Claim codes (`PubPredKind.hashLock`)

A claim code is any text. Its lock is the full SHA-256 digest of the code behind a domain prefix,
and the witness revealed on the Ledger is the code itself, encoded as a number. -/

/-- Domain-separation prefix of the claim-code hash lock. -/
def claimCodeDomain : String := "ConDiS.ClaimCode.v1|"

/-- Encode a claim code as the witness number revealed on the Ledger: its UTF-8 bytes read
big-endian behind a leading `1`, so the length and leading zero bytes survive. -/
def claimCodeToNat (code : String) : Nat :=
  code.toUTF8.data.foldl (fun acc b ↦ acc * 256 + b.toNat) 1

/-- Peel bytes off the low end of `w` until only the leading `1` marker is left. -/
def natToClaimBytesAux : Nat → Nat → List UInt8 → Option (List UInt8)
  | 0, _, _ => none
  | fuel + 1, w, acc =>
      if w == 1 then some acc
      else if w == 0 then none
      else natToClaimBytesAux fuel (w / 256) (UInt8.ofNat (w % 256) :: acc)

/-- Bytes encoded by `claimCodeToNat` (`none` when `w` does not carry the leading `1` marker). -/
def natToClaimBytes? (w : Nat) : Option ByteArray :=
  (natToClaimBytesAux (w.log2 / 8 + 2) w []).map fun bs ↦ ByteArray.mk bs.toArray

/-- Text of a revealed claim-code witness (`none` when `w` does not encode valid UTF-8 text). -/
def natToClaimCode? (w : Nat) : Option String :=
  (natToClaimBytes? w).bind String.fromUTF8?

/-- Lock of a claim code given as bytes: SHA-256 over the domain prefix and the bytes, read as a
256-bit number. -/
def hashLockOfBytes (bs : ByteArray) : Nat :=
  bytesToNatBE (Sha256.sha256 (claimCodeDomain.toUTF8 ++ bs))

/-- Public lock of the claim code `code` (the `target` of a `.hashLock` statement). -/
def hashLockTarget (code : String) : Nat :=
  hashLockOfBytes code.toUTF8

/-- Lock of the code encoded by witness `w` (the lock of the empty code when `w` is malformed). -/
def hashLockOfWitness (w : Nat) : Nat :=
  hashLockOfBytes ((natToClaimBytes? w).getD ByteArray.empty)

/-- Direct computable evaluator for `Public Witness` when `w : Nat` is publicly revealed:
- `.factor`: non-trivial factor `1 < w < N` dividing semiprime `N`;
- `.hashMod`: SHA-256 hashlock preimage matching `target % 1000`;
- `.discreteLog`: modular discrete logarithm `5^w ≡ target (mod 65537)`;
- `.powNonce`: SHA-256 proof-of-work nonce with `≥ 9` leading zero bits;
- `.hashLock`: `w` encodes a claim code whose full SHA-256 lock equals `target`. -/
def evalPubWitnessPred (kind : PubPredKind) (target w : Nat) : Bool :=
  match kind with
  | .factor => 1 < w && w < target && target % w == 0
  | .hashMod => 1 ≤ w && w ≤ 2000 && sha256TagMod1000 w == target % 1000
  | .discreteLog => 1 ≤ w && w ≤ 2000 && target % 65537 != 0 &&
      powMod 5 w 65537 == target % 65537
  | .powNonce => 1 ≤ w && w ≤ 4096 && verifyPowNonce9Bits target w
  | .hashLock =>
      match natToClaimBytes? w with
      | some bs => hashLockOfBytes bs == target
      | none => false

/-- Dynamic witness finder over the bounded domain for a `Public Witness` predicate `(kind, target)`
(zero hardwired solutions). A claim-code lock has no bounded domain: the search is empty. -/
def solvePubWitnessBounded (kind : PubPredKind) (target : Nat) : List Nat :=
  let hi :=
    match kind with
    | .factor => Nat.min (if target > 0 then target - 1 else 0) 5000
    | .hashMod | .discreteLog => 2000
    | .powNonce => 4096
    | .hashLock => 0
  (List.range hi).filterMap fun idx ↦
    let cand := idx + 1
    if evalPubWitnessPred kind target cand then some cand else none

/-- Decide whether `(kind, target)` is exhaustively unsatisfiable on its domain. An empty search
proves nothing about a claim-code lock, so it is never reported as unsatisfiable. -/
def execIsPubWitnessUnsatisfiable (kind : PubPredKind) (target : Nat) : Bool :=
  let domainComplete :=
    match kind with
    | .factor => target ≤ 5001
    | .hashLock => false
    | _ => true
  domainComplete && (solvePubWitnessBounded kind target).isEmpty

/-! ## Executable Secret Sharing, BLS Signing, Hybrid Deposit, and Disclosure -/

/-- Executable oracle/entity key record (for Signers, Time Beacon, and Regime C `zk_verifier`). -/
structure ExecOracleKey where
  /-- Entity identifier (`"pk1"`, `"time_beacon"`, `"zk_verifier"`, etc.). -/
  id : OracleId
  /-- Short display name. -/
  displayName : String
  /-- Public key `pk = sk • G ∈ E(𝔽_p)[q]`. -/
  pubKey : CurvePoint
  /-- Optional secret scalar `sk` held by the simulated external entity in Step 2. -/
  simSecretKey? : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- Derive a deterministic simulated external entity keypair (`sk ∈ 1 .. q - 1` per IETF BLS
KeyGen; never used for client deposit randomness). -/
def mkDemoOracle (id displayName : String) : ExecOracleKey :=
  let digest := Sha256.mgf1 ("VeriDisclose.DemoOracleKey|" ++ id).toUTF8 48
  let sk := 1 + (bytesToNatBE digest % (ss512Q - 1))
  { id := id
    displayName := displayName
    pubKey := CurvePoint.smulQ sk ss512Gen
    simSecretKey? := some sk }

/-- Sign a `SignedLit` with secret scalar `sk`: `σ = sk • H₁(lit)`. -/
def execBlsSign (sk : Nat) (lit : SignedLit) : CurvePoint :=
  CurvePoint.smulQ sk (hashToG1 lit)

/-- Verify a BLS signature `σ` against public key `pk`: `e(σ, G) == e(H₁(lit), pk)`. -/
def execBlsVerify (pk : CurvePoint) (lit : SignedLit) (sig : CurvePoint) : Bool :=
  sig != .inf && sig.inSubgroupB && pk.onCurveB &&
    tatePairing sig ss512Gen == tatePairing (hashToG1 lit) pk

/-- Resolve any `SignedLit` across Signers, Time, Private Proof (`zk_verifier`), Public Witness
(`pub_witness_verifier`), and Record Match (KZG Linear WE) into its public `ExecLinearStmt`. -/
def execResolveLinearStmt (oracles : List ExecOracleKey)
    (kzgParams : ExecKzgPublicParams) (kzgEntries : List ExecKzgEntry)
    (lit : SignedLit) : Option ExecLinearStmt :=
  match lit.atom with
  | .sig _ _ | .time _ | .after _ _ | .snark _ _ _ _ | .pubWitness _ _ => do
      let o ← oracles.find? (fun o ↦ o.id == lit.atom.oracleId)
      some {
        bases := [ss512Gen]
        target := tatePairing (hashToG1 lit) o.pubKey
      }
  | .kzg pid z y => do
      let entry ← kzgEntries.find? (fun e ↦ e.id == pid)
      let cMinusYG := CurvePoint.sub entry.commitment (CurvePoint.smulQ y ss512Gen)
      let srsMinusZG := CurvePoint.sub kzgParams.srsG2 (CurvePoint.smulQ z ss512Gen)
      if lit.expected then
        some {
          bases := [srsMinusZG]
          target := tatePairing ss512Gen cMinusYG
        }
      else
        some {
          bases := [cMinusYG, srsMinusZG]
          target := tatePairing ss512Gen ss512Gen
        }

/-- Executable Multi-Term Linear WE leaf share ciphertext `([U₁, …, Uₘ], V ∈ 𝔽_q)`. -/
structure ExecLeafEntry where
  /-- Target signed literal. -/
  lit : SignedLit
  /-- Ephemeral curve points `Uᵢ = r • bases[i]`. -/
  ephemerals : List CurvePoint
  /-- Masked field share `V = (share + H₂(target^r)) mod q`. -/
  maskedShare : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Executable `ServerBlob` stored on the untrusted server. -/
structure ExecServerBlob where
  /-- Content-addressed blob identifier. -/
  blobId : String
  /-- Disclosure policy. -/
  policy : Policy
  /-- 32-byte commitment `HMAC-SHA256(opening, secret)`. -/
  commitment : ByteArray
  /-- Encrypted NNF leaf shares. -/
  encryptedLeaves : List ExecLeafEntry
  /-- Authenticated encrypted `(secret, opening)`. -/
  payloadCt : ExecPayloadCt
  deriving DecidableEq, Inhabited

/-- Executable leaf witness / attestation published to the bulletin (`[σ]` for BLS/Time/SNARK and
positive KZG; `[π₁, π₂]` for Bézout KZG disequality). -/
structure ExecAttestation where
  /-- Satisfied literal. -/
  lit : SignedLit
  /-- Linear pairing witness vector `π ∈ E(𝔽_p)[q]ᵐ`. -/
  witness : List CurvePoint
  deriving DecidableEq, Repr, Inhabited

/-- Oblivious `drand` / `tlock` Time Beacon round emitter: emits `sk_time • H₁(.pos (.time r))`
for round `r` without inspecting any policy or ledger, and NEVER signs `expected = false`. -/
def execBeaconSignRound (oracles : List ExecOracleKey) (r : Nat) : Option ExecAttestation := do
  let beacon ← oracles.find? (fun o ↦ o.id == timeBeaconId)
  let lit : SignedLit := { atom := .time r, expected := true }
  some { lit := lit, witness := [execBlsSign (beacon.simSecretKey?.getD 1) lit] }

/-- Domain-separated hash-to-curve `H₁("InclusionLog" ‖ r₀ ‖ lit)` for append-only Ledger
Timestamp / Inclusion Receipts `τ_log = sk_log • H₁(lit, r₀)`. -/
def hashInclusionReceiptToG1 (lit : SignedLit) (r0 : Nat) : CurvePoint :=
  let litBytes := serializeSignedLit lit
  let msg := s!"VeriDisclose.InclusionLog.v2|{r0}|{litBytes.size}:".toUTF8 ++ litBytes
  hashLitToCurveLoop ("VeriDisclose.H1|".toUTF8 ++ msg) 64

/-- Append-only Ledger Inclusion Receipt `(lit, r₀, sig)` issued when a valid witness for `lit`
is verified and published on the bulletin at beacon round `r₀` (prevents backdating across ALL
event classes: `Sign`, `Sealed Commitment`, `Private Proof`, and `Public Witness`). -/
structure ExecInclusionReceipt where
  lit : SignedLit
  round : Nat
  sig : CurvePoint
  deriving DecidableEq, Repr, Inhabited

/-- Cryptographically verify `att`'s pairing witness at round `r0` before issuing an anti-backdating
inclusion receipt signed by `logAuthorityId` (`sk_log • H_log(att.lit, r₀)`). -/
def execIssueInclusionReceipt (oracles : List ExecOracleKey)
    (kzgParams : ExecKzgPublicParams) (kzgEntries : List ExecKzgEntry)
    (att : ExecAttestation) (r0 : Nat) : Option ExecInclusionReceipt := do
  let stmt ← execResolveLinearStmt oracles kzgParams kzgEntries att.lit
  guard (execVerifyLinearWitness stmt att.witness)
  let logEntity ← oracles.find? (fun o ↦ o.id == logAuthorityId)
  let skLog := logEntity.simSecretKey?.getD 1
  some {
    lit := att.lit
    round := r0
    sig := CurvePoint.smulQ skLog (hashInclusionReceiptToG1 att.lit r0)
  }

/-- Cryptographically verify `e(τ_log, G) == e(H_log(lit, r₀), pk_log)`. -/
def execVerifyInclusionReceipt (pkLog : CurvePoint) (recp : ExecInclusionReceipt) : Bool :=
  recp.sig != .inf && recp.sig.inSubgroupB && pkLog.onCurveB &&
    tatePairing recp.sig ss512Gen ==
      tatePairing (hashInclusionReceiptToG1 recp.lit recp.round) pkLog

/-- Stateless Relative-Time Verifier Bridge (`rel_time_verifier`):
Cryptographically verifies BOTH:
1. `recp` is a valid append-only inclusion receipt under `logAuthorityId` proving `anchorLit` was
   verified and logged at round `r₀`, AND
2. `beaconAtt` is a valid BLS beacon signature by `timeBeaconId` on round `r₁`,
and checks `r₀ + deltaHours ≤ r₁` before emitting
`sk_rel • H₁({ atom := .after anchorLit.atom deltaHours, expected := anchorLit.expected })`. -/
def execStatelessAfterBridge (oracles : List ExecOracleKey)
    (anchorLit : SignedLit) (deltaHours : Nat)
    (recp : ExecInclusionReceipt) (r1 : Nat) (beaconAtt : ExecAttestation) :
    Option ExecAttestation := do
  guard (recp.lit == anchorLit)
  let logEntity ← oracles.find? (fun o ↦ o.id == logAuthorityId)
  guard (execVerifyInclusionReceipt logEntity.pubKey recp)
  let beaconEntity ← oracles.find? (fun o ↦ o.id == timeBeaconId)
  let expectedBeaconLit : SignedLit := { atom := .time r1, expected := true }
  guard (beaconAtt.lit == expectedBeaconLit)
  let σB ← beaconAtt.witness.head?
  guard (beaconAtt.witness.length == 1 && execBlsVerify beaconEntity.pubKey expectedBeaconLit σB)
  guard (recp.round + deltaHours ≤ r1)
  let relEntity ← oracles.find? (fun o ↦ o.id == relTimeId)
  let lit : SignedLit := { atom := .after anchorLit.atom deltaHours, expected := anchorLit.expected }
  some { lit := lit, witness := [execBlsSign (relEntity.simSecretKey?.getD 1) lit] }

/-- Stateless Regime C `zk_verifier` Bridge: verifies `ExecR1csZkProof` for `a₂·w² + a₁·w + a₀ = y`
without seeing `w` or `ServerBlob`, and emits a 1-element BLS attestation iff the ZK proof passes. -/
def execStatelessSnarkBridgePos (oracles : List ExecOracleKey)
    (a2 a1 a0 y : Nat) (π : ExecR1csZkProof) : Option ExecAttestation := do
  guard (execVerifyR1csNizk a2 a1 a0 y π)
  let zkEntity ← oracles.find? (fun o ↦ o.id == zkVerifierId)
  let lit : SignedLit := { atom := .snark a2 a1 a0 y, expected := true }
  some { lit := lit, witness := [execBlsSign (zkEntity.simSecretKey?.getD 1) lit] }

/-- Stateless Public-Witness Evaluator Bridge (`pub_witness_verifier`): directly evaluates
`evalPubWitnessPred kind target w` on the **publicly revealed** witness `w : Nat` and emits a
1-element BLS attestation iff `w` satisfies the constraint. -/
def execStatelessPubWitnessPos (oracles : List ExecOracleKey)
    (kind : PubPredKind) (target w : Nat) : Option ExecAttestation := do
  guard (evalPubWitnessPred kind target w)
  let pubEntity ← oracles.find? (fun o ↦ o.id == pubWitnessId)
  let lit : SignedLit := { atom := .pubWitness kind target, expected := true }
  some { lit := lit, witness := [execBlsSign (pubEntity.simSecretKey?.getD 1) lit] }

/-- Stateless Public-Witness Unsatisfiability Bridge: checks that `(kind, target)` has no witness
on its bounded domain (e.g. prime `target = 97` for `.factor`) and emits `!.pubWitness kind target`. -/
def execStatelessPubWitnessNeg (oracles : List ExecOracleKey)
    (kind : PubPredKind) (target : Nat) : Option ExecAttestation := do
  guard (execIsPubWitnessUnsatisfiable kind target)
  let pubEntity ← oracles.find? (fun o ↦ o.id == pubWitnessId)
  let lit : SignedLit := { atom := .pubWitness kind target, expected := false }
  some { lit := lit, witness := [execBlsSign (pubEntity.simSecretKey?.getD 1) lit] }

/-- Executable publicly verifiable disclosure proof. -/
structure ExecDisclosureProof where
  /-- Target blob identifier. -/
  blobId : String
  /-- Recovered secret bytes. -/
  secret : ByteArray
  /-- Recovered 32-byte commitment opening. -/
  opening : ByteArray
  /-- Minimal satisfying list of verified leaf witnesses/attestations. -/
  attestations : List ExecAttestation
  deriving DecidableEq, Inhabited

/-- Lagrange interpolation at `0` over `𝔽_q` from `(x_i, y_i)` pairs. -/
def lagrangeAtZeroModQ (pts : List (Nat × Nat)) : Nat :=
  let xs := pts.map Prod.fst
  pts.foldl (fun acc (xi, yi) ↦
    let basis := (xs.filter (· != xi)).foldl (fun b xj ↦
      let num := xj % ss512Q
      let den := modInvPrime (modSub xj xi ss512Q) ss512Q
      modMul b (modMul num den ss512Q) ss512Q) 1
    modAdd acc (modMul yi basis ss512Q) ss512Q) 0

/-- Single-use coin tape monad that pops pre-sampled field elements in `0 .. ss512Q - 1`. -/
abbrev CoinTape : Type → Type := StateT (List Nat) Option

/-- Pop one validated field element `c < ss512Q` from the coin tape. -/
def popScalar : CoinTape Nat := do
  match ← get with
  | [] => failure
  | c :: rest =>
      guard (c < ss512Q)
      set rest
      return c

/-- Pop `count` validated field elements in order. -/
def popScalarList : Nat → CoinTape (List Nat)
  | 0 => pure []
  | count + 1 => do
      let x ← popScalar
      let xs ← popScalarList count
      pure (x :: xs)

/-- Additive split of `s` into `n` shares mod `q`. -/
def splitAdditiveModQ : Nat → Nat → CoinTape (List Nat)
  | 0, _ => pure []
  | 1, s => pure [s % ss512Q]
  | n + 2, s => do
      let r ← popScalar
      let rest ← splitAdditiveModQ (n + 1) (modSub s r ss512Q)
      pure (r :: rest)

mutual

/-- Executable secret sharing over `𝔽_q` matching `SecretSharing.shareM`. -/
def execShareTree : MonotonePolicy → Nat → CoinTape (ShareTree Nat)
  | .lit l, s => pure (.leaf l (s % ss512Q))
  | .all ps, s => do
      let parts ← splitAdditiveModQ ps.length s
      let cs ← execShareZip ps parts
      pure (.all cs)
  | .any ps, s => do
      let cs ← execShareRep ps (s % ss512Q)
      pure (.any cs)
  | .thresh k ps, s => do
      let coeffs ← popScalarList (k - 1)
      let evals := (List.range ps.length).map fun idx ↦
        evalPolyModQ ((s % ss512Q) :: coeffs) (idx + 1)
      let cs ← execShareZip ps evals
      pure (.thresh k cs)

/-- Zip sub-policies with target scalar shares. -/
def execShareZip : List MonotonePolicy → List Nat → CoinTape (List (ShareTree Nat))
  | [], _ => pure []
  | _, [] => pure []
  | p :: ps, v :: vs => do
      let t ← execShareTree p v
      let ts ← execShareZip ps vs
      pure (t :: ts)

/-- Replicate target scalar share across all sub-policies. -/
def execShareRep : List MonotonePolicy → Nat → CoinTape (List (ShareTree Nat))
  | [], _ => pure []
  | p :: ps, s => do
      let t ← execShareTree p s
      let ts ← execShareRep ps s
      pure (t :: ts)

end

mutual

/-- Reconstruct root scalar mod `q` from a masked `ShareTree (Option Nat)`. -/
def execReconstructTree : ShareTree (Option Nat) → Option Nat
  | .leaf _ v? => v?
  | .all cs => if cs.isEmpty then none else execReconstructSum cs
  | .any cs => execReconstructAny cs
  | .thresh k cs =>
      if k == 0 then none
      else
        let pts := execCollectIndexed 0 cs
        if pts.length < k then none
        else some (lagrangeAtZeroModQ (pts.take k))

/-- Sum all child shares mod `q`. -/
def execReconstructSum : List (ShareTree (Option Nat)) → Option Nat
  | [] => some 0
  | c :: cs => do
      let v ← execReconstructTree c
      let rest ← execReconstructSum cs
      some (modAdd v rest ss512Q)

/-- Return the first reconstructed branch share. -/
def execReconstructAny : List (ShareTree (Option Nat)) → Option Nat
  | [] => none
  | c :: cs =>
      match execReconstructTree c with
      | some v => some v
      | none => execReconstructAny cs

/-- Collect `(idx + 1, y)` pairs for reconstructed threshold branches. -/
def execCollectIndexed (idx : Nat) : List (ShareTree (Option Nat)) → List (Nat × Nat)
  | [] => []
  | c :: cs =>
      match execReconstructTree c with
      | some y => (idx + 1, y) :: execCollectIndexed (idx + 1) cs
      | none => execCollectIndexed (idx + 1) cs

end

/-- Encrypt leaf shares sequentially using `resolveStmt` and pre-sampled `leafScalars`. -/
def encryptLeavesWithTape (resolveStmt : SignedLit → Option ExecLinearStmt) :
    List (SignedLit × Nat) → CoinTape (List ExecLeafEntry)
  | [] => pure []
  | (lit, share) :: rest => do
      let some stmt := resolveStmt lit | failure
      let r ← popScalar
      let Us := stmt.bases.map (fun Q ↦ CurvePoint.smulQ r Q)
      let mask := hashGTToScalar (Fp2.pow stmt.target r)
      let V := modAdd share mask ss512Q
      let tail ← encryptLeavesWithTape resolveStmt rest
      pure ({ lit := lit, ephemerals := Us, maskedShare := V } :: tail)

/-- Pure deterministic deposit with explicit OS-sampled `DepositCoins` across all four regimes
(Signers, Time, Regime C SNARK bridge, and Regime A KZG Linear WE). -/
def execDepositWithCoins (oracles : List ExecOracleKey)
    (kzgParams : ExecKzgPublicParams := defaultKzgRegistry.1)
    (kzgEntries : List ExecKzgEntry := defaultKzgRegistry.2)
    (policy : Policy) (secret : ByteArray) (coins : DepositCoins) : Option ExecServerBlob := do
  guard policy.wellFormedB
  guard (coins.opening.size == 32)
  guard (coins.rootScalar < ss512Q)
  let resolveStmt := execResolveLinearStmt oracles kzgParams kzgEntries
  let comm := commitSecret secret coins.opening
  let payloadCt := encryptPayload coins.rootScalar secret coins.opening
  let blobHash := bytesToHex (Sha256.sha256 (comm ++ payloadCt.macTag))
  let blobId := "blob-" ++ (blobHash.take 12).toString
  let boundPolicy := policy.resolveBlob blobId
  let mp := boundPolicy.toNNF
  let (tree, remShare) ← (execShareTree mp coins.rootScalar).run coins.shareScalars
  guard remShare.isEmpty
  let (encLeaves, remLeaf) ←
    (encryptLeavesWithTape resolveStmt tree.flattenLeaves).run coins.leafScalars
  guard remLeaf.isEmpty
  some {
    blobId := blobId
    policy := boundPolicy
    commitment := comm
    encryptedLeaves := encLeaves
    payloadCt := payloadCt
  }

/-- Cryptographically randomized deposit drawing fresh OS CSPRNG `DepositCoins`. -/
def execDepositIO (oracles : List ExecOracleKey)
    (kzgParams : ExecKzgPublicParams := defaultKzgRegistry.1)
    (kzgEntries : List ExecKzgEntry := defaultKzgRegistry.2)
    (policy : Policy) (secret : ByteArray) : IO (Option ExecServerBlob) := do
  if !policy.wellFormedB then
    return none
  else
    let coins ← sampleDepositCoinsIO policy.toNNF
    return execDepositWithCoins oracles kzgParams kzgEntries policy secret coins

/-- Attempt to disclose `blob` given public witnesses/attestations `atts` (BLS signatures, time
beacons, Regime C SNARK bridge signatures, and signer-free Regime A KZG openings). -/
def execDisclose (oracles : List ExecOracleKey)
    (kzgParams : ExecKzgPublicParams := defaultKzgRegistry.1)
    (kzgEntries : List ExecKzgEntry := defaultKzgRegistry.2)
    (blob : ExecServerBlob) (atts : List ExecAttestation) : Option ExecDisclosureProof := do
  guard blob.policy.wellFormedB
  let mp := blob.policy.toNNF
  let polAtoms := blob.policy.atoms
  let relevantAtts := atts.filter (fun a ↦ polAtoms.contains a.lit.atom)
  -- Fast monotone pre-check (justified by `MonotonePolicy.satisfiedB_mono`): skip pairings while pending
  guard (mp.satisfied (relevantAtts.map ExecAttestation.lit))
  let resolveStmt := execResolveLinearStmt oracles kzgParams kzgEntries
  let validAtts := relevantAtts.filter fun a ↦
    match resolveStmt a.lit with
    | none => false
    | some stmt => execVerifyLinearWitness stmt a.witness
  let validLits := validAtts.map ExecAttestation.lit
  guard (isConsistentB validLits)
  guard (blob.policy.eval3 (envOf validLits) == .true)
  let decryptedOpt : List (Option Nat) :=
    blob.encryptedLeaves.map fun leaf ↦
      match validAtts.find? (fun a ↦ a.lit == leaf.lit) with
      | none => none
      | some att =>
          let shared := execMultiPair att.witness leaf.ephemerals
          some (modSub leaf.maskedShare (hashGTToScalar shared) ss512Q)
  let maskedTree ← mp.unflattenShares decryptedOpt
  let k0 ← execReconstructTree maskedTree
  let (secret, opening) ← decryptPayload k0 blob.payloadCt
  guard (commitSecret secret opening == blob.commitment)
  let witnessAtts :=
    match mp.minimalWitness (fun l ↦ validLits.contains l) with
    | some minLits => validAtts.filter (fun a ↦ minLits.contains a.lit)
    | none => validAtts
  some {
    blobId := blob.blobId
    secret := secret
    opening := opening
    attestations := witnessAtts
  }

/-- Publicly verify an `ExecDisclosureProof` against `blob`, `oracles`, and public KZG params. -/
def execVerifyDisclosure (oracles : List ExecOracleKey)
    (kzgParams : ExecKzgPublicParams := defaultKzgRegistry.1)
    (kzgEntries : List ExecKzgEntry := defaultKzgRegistry.2)
    (blob : ExecServerBlob) (proof : ExecDisclosureProof) : Bool :=
  let resolveStmt := execResolveLinearStmt oracles kzgParams kzgEntries
  let witsOk := proof.attestations.all fun a ↦
    match resolveStmt a.lit with
    | none => false
    | some stmt => execVerifyLinearWitness stmt a.witness
  let lits := proof.attestations.map ExecAttestation.lit
  (proof.blobId == blob.blobId) &&
    blob.policy.wellFormedB &&
    witsOk &&
    isConsistentB lits &&
    (blob.policy.eval3 (envOf lits) == .true) &&
    (commitSecret proof.secret proof.opening == blob.commitment)

end VeriDisclose.Exec
