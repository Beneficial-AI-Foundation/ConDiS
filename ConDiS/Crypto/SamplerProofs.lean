/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import ConDiS.Exec.Backend

/-!
# Zero-Bias OS CSPRNG Scalar Rejection Sampler Proofs

Formally verifies that `Exec.acceptScalarCandidate` (the rejection filter inside
`Exec.sampleUniformScalarIO`) induces an *exact* bijection between all field elements
`v ∈ {0, 1, …, ss512Q - 1}` (explicitly including `0`) and a subset of 32-byte OS CSPRNG
blocks of size `ss512Q`:

1. **`acceptScalarCandidate_eq_some_iff`**: For every `v < ss512Q` and `bs : ByteArray`,
   `acceptScalarCandidate bs = some v ↔ bs = natToBytesBE v 32`.
2. **`acceptScalarCandidate_zero`**: `acceptScalarCandidate (natToBytesBE 0 32) = some 0`.
3. **`prEvent_acceptScalarCandidate_singleton` & `prEvent_acceptScalarCandidate_eq`**:
   Under 32 independent uniform OS bytes (`OracleComp.replicate 32 ($ᵗ UInt8)`), every target
   scalar `v : Fin ss512Q` (including `0`) is accepted with the *exact same* probability
   `((256 ^ 32 : ℕ) : ℝ≥0∞)⁻¹`, guaranteeing zero modular bias and full support on
   `0 .. ss512Q - 1`.
-/

@[expose] public section

namespace ConDiS.Crypto

open OracleComp ENNReal
open ConDiS.Exec

/-! ## 1. Big-Endian Byte/Nat Bijection on Fixed-Width Byte Arrays -/

theorem bytesListToNatBEAux_append (xs ys : List UInt8) (acc : Nat) :
    bytesListToNatBEAux acc (xs ++ ys) =
      bytesListToNatBEAux (bytesListToNatBEAux acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (acc * 256 + b.toNat)

theorem bytesListToNatBEAux_shift :
    ∀ (xs : List UInt8) (acc : Nat),
      bytesListToNatBEAux acc xs = acc * 256 ^ xs.length + bytesListToNatBEAux 0 xs
  | [], acc => by simp [bytesListToNatBEAux]
  | b :: xs, acc => by
      simp only [bytesListToNatBEAux, Nat.zero_mul, Nat.zero_add, List.length_cons]
      rw [bytesListToNatBEAux_shift xs (acc * 256 + b.toNat),
        bytesListToNatBEAux_shift xs b.toNat, Nat.pow_succ]
      ring

theorem bytesListToNatBEAux_zero_lt :
    ∀ (xs : List UInt8), bytesListToNatBEAux 0 xs < 256 ^ xs.length
  | [] => by simp [bytesListToNatBEAux]
  | b :: xs => by
      have ih := bytesListToNatBEAux_zero_lt xs
      have hb : b.toNat + 1 ≤ 256 := b.toNat_lt
      simp only [bytesListToNatBEAux, Nat.zero_mul, Nat.zero_add, List.length_cons]
      rw [bytesListToNatBEAux_shift xs b.toNat, Nat.pow_succ]
      calc
        b.toNat * 256 ^ xs.length + bytesListToNatBEAux 0 xs
            < b.toNat * 256 ^ xs.length + 256 ^ xs.length := Nat.add_lt_add_left ih _
        _ = (b.toNat + 1) * 256 ^ xs.length := by ring
        _ ≤ 256 * 256 ^ xs.length := Nat.mul_le_mul_right (256 ^ xs.length) hb
        _ = 256 ^ xs.length * 256 := Nat.mul_comm _ _

theorem bytesListToNatBEAux_zero_inj :
    ∀ (xs ys : List UInt8),
      xs.length = ys.length →
      bytesListToNatBEAux 0 xs = bytesListToNatBEAux 0 ys →
      xs = ys
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, heq => by
      have hlen' : xs.length = ys.length := by simpa using hlen
      simp only [bytesListToNatBEAux, Nat.zero_mul, Nat.zero_add] at heq
      rw [bytesListToNatBEAux_shift xs x.toNat, bytesListToNatBEAux_shift ys y.toNat,
        ← hlen'] at heq
      set M := 256 ^ xs.length
      have hMpos : 0 < M := Nat.pos_of_ne_zero (by positivity)
      have hrx : bytesListToNatBEAux 0 xs < M := bytesListToNatBEAux_zero_lt xs
      have hry : bytesListToNatBEAux 0 ys < M := by
        dsimp only [M]
        rw [hlen']
        exact bytesListToNatBEAux_zero_lt ys
      have hdivX : (x.toNat * M + bytesListToNatBEAux 0 xs) / M = x.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hrx, Nat.zero_add]
      have hdivY : (y.toNat * M + bytesListToNatBEAux 0 ys) / M = y.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hry, Nat.zero_add]
      have hxEqY : x.toNat = y.toNat := by
        rw [← hdivX, heq, hdivY]
      have hx : x = y := UInt8.toNat_inj.mp hxEqY
      subst hx
      have hrem : bytesListToNatBEAux 0 xs = bytesListToNatBEAux 0 ys :=
        Nat.add_left_cancel heq
      rw [bytesListToNatBEAux_zero_inj xs ys hlen' hrem]

theorem natToBytesBEAux_append :
    ∀ (len cur : Nat) (acc : List UInt8),
      natToBytesBEAux len cur acc = natToBytesBEAux len cur [] ++ acc
  | 0, _, _ => rfl
  | len + 1, cur, acc => by
      simp only [natToBytesBEAux]
      rw [natToBytesBEAux_append len (cur / 256) (UInt8.ofNat (cur % 256) :: acc),
        natToBytesBEAux_append len (cur / 256) [UInt8.ofNat (cur % 256)],
        List.append_assoc, List.singleton_append]

theorem natToBytesBEAux_length :
    ∀ (len cur : Nat) (acc : List UInt8),
      (natToBytesBEAux len cur acc).length = len + acc.length
  | 0, _, acc => by simp [natToBytesBEAux]
  | len + 1, cur, acc => by
      simp only [natToBytesBEAux, natToBytesBEAux_length len (cur / 256), List.length_cons]
      omega

theorem natToBytesBE_size (n len : Nat) :
    (natToBytesBE n len).size = len := by
  change (natToBytesBEAux len n []).length = len
  simpa using natToBytesBEAux_length len n []

theorem bytesListToNatBEAux_natToBytesBEAux :
    ∀ (len n : Nat),
      n < 256 ^ len →
      bytesListToNatBEAux 0 (natToBytesBEAux len n []) = n
  | 0, n, hn => by
      simp only [Nat.pow_zero] at hn
      obtain rfl : n = 0 := by omega
      rfl
  | len + 1, n, hn => by
      rw [Nat.pow_succ, Nat.mul_comm] at hn
      have hdivLt : n / 256 < 256 ^ len := Nat.div_lt_of_lt_mul hn
      simp only [natToBytesBEAux]
      rw [natToBytesBEAux_append len (n / 256) [UInt8.ofNat (n % 256)],
        bytesListToNatBEAux_append,
        bytesListToNatBEAux_natToBytesBEAux len (n / 256) hdivLt]
      simp only [bytesListToNatBEAux]
      have hmodLt : n % 256 < 256 := Nat.mod_lt n (by decide)
      have hu8 : (UInt8.ofNat (n % 256)).toNat = n % 256 :=
        UInt8.toNat_ofNat_of_lt hmodLt
      rw [hu8]
      omega

theorem bytesToNatBE_natToBytesBE {n len : Nat} (hn : n < 256 ^ len) :
    bytesToNatBE (natToBytesBE n len) = n :=
  bytesListToNatBEAux_natToBytesBEAux len n hn

/-! ## 2. Exact Characterization and Uniformity of `acceptScalarCandidate` -/

/-- `ss512Q = 2^255 + 95` fits strictly inside 32 bytes (`256^32 = 2^256`). -/
theorem ss512Q_lt_pow32 : ss512Q < 256 ^ 32 := by
  decide

/-- Every accepted candidate lies strictly below `ss512Q` (in `0 .. ss512Q - 1`). -/
theorem acceptScalarCandidate_lt {bs : ByteArray} {v : Nat}
    (h : acceptScalarCandidate bs = some v) :
    v < ss512Q := by
  unfold acceptScalarCandidate at h
  dsimp only at h
  split_ifs at h with _ hlt
  injection h with hvEq
  omega

/-- **Unique 32-Byte Preimage Bijection**: For every field element `v < ss512Q` (including `0`),
`acceptScalarCandidate bs = some v` holds if and only if `bs = natToBytesBE v 32`. -/
theorem acceptScalarCandidate_eq_some_iff {bs : ByteArray} {v : Nat} (hv : v < ss512Q) :
    acceptScalarCandidate bs = some v ↔ bs = natToBytesBE v 32 := by
  have hv32 : v < 256 ^ 32 := Nat.lt_trans hv ss512Q_lt_pow32
  constructor
  · intro hacc
    unfold acceptScalarCandidate at hacc
    dsimp only at hacc
    split_ifs at hacc with hsize _
    simp only [bne_iff_ne, Decidable.not_not] at hsize
    injection hacc with hvalBs
    have hlenBs : bs.data.toList.length = 32 := hsize
    have hlenTarget : (natToBytesBE v 32).data.toList.length = 32 := natToBytesBE_size v 32
    have hvalTarget : bytesListToNatBEAux 0 (natToBytesBE v 32).data.toList = v :=
      bytesToNatBE_natToBytesBE hv32
    have hlistEq : bs.data.toList = (natToBytesBE v 32).data.toList :=
      bytesListToNatBEAux_zero_inj bs.data.toList (natToBytesBE v 32).data.toList
        (hlenBs.trans hlenTarget.symm) (hvalBs.trans hvalTarget.symm)
    apply ByteArray.ext
    exact Array.ext' hlistEq
  · rintro rfl
    unfold acceptScalarCandidate
    have hsize : ((natToBytesBE v 32).size != 32) = false :=
      bne_eq_false_iff_eq.mpr (natToBytesBE_size v 32)
    rw [hsize]
    simp only [Bool.false_eq_true, ↓reduceIte, bytesToNatBE_natToBytesBE hv32, hv]

/-- Zero is explicitly in the accepted range: 32 zero bytes decode to `some 0`. -/
theorem acceptScalarCandidate_zero :
    acceptScalarCandidate (natToBytesBE 0 32) = some 0 :=
  (acceptScalarCandidate_eq_some_iff (by decide : 0 < ss512Q)).mpr rfl

/-- **Exact Equidistribution on `0 .. ss512Q - 1` (`VCVio`)**:
Under 32 independent uniform OS bytes `raw ← OracleComp.replicate 32 ($ᵗ UInt8)`, every scalar
`v : Fin ss512Q` (including `0`) is produced by `acceptScalarCandidate` with identical probability
`((256 ^ 32 : ℕ) : ℝ≥0∞)⁻¹`. -/
-- ANCHOR: prEvent_acceptScalarCandidate_singleton
theorem prEvent_acceptScalarCandidate_singleton (v : Fin ss512Q) :
    Pr{let raw ← OracleComp.replicate 32 ($ᵗ UInt8)}[
      acceptScalarCandidate (ByteArray.mk raw.toArray) = some v.val] =
      ((256 ^ 32 : ℕ) : ℝ≥0∞)⁻¹
-- ANCHOR_END: prEvent_acceptScalarCandidate_singleton
    := by
  let targetList : List UInt8 := (natToBytesBE v.val 32).data.toList
  have hlen : targetList.length = 32 := natToBytesBE_size v.val 32
  have hev : (fun raw : List UInt8 ↦
      acceptScalarCandidate (ByteArray.mk raw.toArray) = some v.val) =
      (fun raw ↦ raw = targetList) := by
    funext raw
    apply propext
    rw [acceptScalarCandidate_eq_some_iff v.isLt]
    constructor
    · intro hba
      exact congrArg (fun b : ByteArray ↦ b.data.toList) hba
    · rintro rfl
      apply ByteArray.ext
      exact Array.ext' rfl
  rw [hev, SampleableType.prEvent_replicate_uniformSample hlen]
  have hcard : Fintype.card UInt8 = 256 := by decide
  rw [hcard]

/-- Every pair of field elements `v₁, v₂ : Fin ss512Q` (in particular `0` and any nonzero `v`)
has identical acceptance probability under a uniform 32-byte draw (zero bias). -/
theorem prEvent_acceptScalarCandidate_eq (v₁ v₂ : Fin ss512Q) :
    Pr{let raw ← OracleComp.replicate 32 ($ᵗ UInt8)}[
      acceptScalarCandidate (ByteArray.mk raw.toArray) = some v₁.val] =
    Pr{let raw ← OracleComp.replicate 32 ($ᵗ UInt8)}[
      acceptScalarCandidate (ByteArray.mk raw.toArray) = some v₂.val] := by
  rw [prEvent_acceptScalarCandidate_singleton v₁, prEvent_acceptScalarCandidate_singleton v₂]

end ConDiS.Crypto
