/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.EvalDistEq
public import VeriDisclose.SecretSharing.Correctness

/-!
# Hierarchical Secret Sharing Perfect Information-Theoretic Privacy in `VCVio`

Proves that whenever an adversary's authorized literal predicate `auth` fails to satisfy a
well-formed `mp : MonotonePolicy` (`mp.satisfiedB auth = false`), the joint distribution of all
unlocked leaf shares is *perfectly independent* of the root secret (`=ᵈ` and `𝒟[...] = 𝒟[...]`).

- **Additive `all` gates (`splitAdditiveM_zeroAt_evalDistEq`)**: Zeroing out any single
  unsatisfied index `j < n` makes the remaining `n - 1` additive shares identically distributed
  for all secrets `s₀, s₁ : F`.
- **Shamir `thresh k` gates (`exists_shamir_coeff_shift`)**: Translating the uniform `(k - 1)`
  random Shamir coefficients by the degree-`1..(k - 1)` coefficients of
  `(s₀ - s₁) · ∏_{j ∈ I} (1 - (evalPoint j)⁻¹ · X)` shifts `P(0)` from `s₁` to `s₀` while
  leaving `P(evalPoint j)` invariant at all `|I| < k` satisfied branches.
-/

@[expose] public section

namespace VeriDisclose.SecretSharing

open OracleComp Polynomial MeasureTheory

/-! ## 1. Uniform Bijections and `splitAdditiveM` Coordinate Privacy -/

section UniformHelpers

/-- Mapping a uniform sample on an additive commutative group by `r ↦ s - r` preserves
distribution. -/
theorem uniformSample_sub_left_evalDistEq {G : Type} [AddCommGroup G] [SampleableType G] (s : G) :
    ((fun r ↦ s - r) <$> ($ᵗ G : ProbComp G)) =ᵈ ($ᵗ G : ProbComp G) := by
  refine SampleableType.map_uniformSample_evalDistEq_of_bijective ?_
  exact ⟨fun _ _ h ↦ sub_right_inj.mp h, fun b ↦ ⟨s - b, sub_sub_self s b⟩⟩

/-- Replace element `j` of a list with `0`, leaving all other positions unchanged. -/
def zeroAt {G : Type} [Zero G] : Nat → List G → List G
  | _, [] => []
  | 0, _ :: xs => 0 :: xs
  | j + 1, x :: xs => x :: zeroAt j xs

theorem zeroAt_length {G : Type} [Zero G] :
    ∀ (j : Nat) (xs : List G), (zeroAt j xs).length = xs.length
  | _, [] => by simp [zeroAt]
  | 0, _ :: _ => rfl
  | j + 1, _ :: xs => by simp [zeroAt, zeroAt_length j xs]

theorem zeroAt_getElem_of_ne {G : Type} [Zero G] :
    ∀ (j : Nat) (xs : List G) (i : Nat) (hi : i < xs.length) (hz : i < (zeroAt j xs).length),
      i ≠ j → (zeroAt j xs)[i]'hz = xs[i]'hi
  | _, [], _, hi, _, _ => by nomatch hi
  | 0, _ :: _, 0, _, _, hne => absurd rfl hne
  | 0, _ :: _, _ + 1, _, _, _ => rfl
  | _ + 1, _ :: _, 0, _, _, _ => rfl
  | j + 1, _ :: xs, i + 1, hi, hz, hne =>
      zeroAt_getElem_of_ne j xs i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hz)
        (fun h ↦ hne (congrArg Nat.succ h))

/-- Zeroing out any coordinate `j < n` in `splitAdditiveM ($ᵗ F) n s` makes the distribution
independent of `s`. -/
theorem splitAdditiveM_zeroAt_evalDistEq {F : Type} [Field F] [SampleableType F] :
    ∀ (n j : Nat), j < n → ∀ s₀ s₁ : F,
      (zeroAt j <$> splitAdditiveM ($ᵗ F : ProbComp F) n s₀) =ᵈ
        (zeroAt j <$> splitAdditiveM ($ᵗ F : ProbComp F) n s₁)
  | 0, _, hj, _, _ => by nomatch hj
  | 1, 0, _, _, _ => by simp [splitAdditiveM, zeroAt]
  | 1, _ + 1, hj, _, _ => by omega
  | n + 2, 0, _, s₀, s₁ => by
      have hExpand (s : F) :
          (zeroAt 0 <$> splitAdditiveM ($ᵗ F : ProbComp F) (n + 2) s) =
          (((fun r ↦ s - r) <$> ($ᵗ F : ProbComp F)) >>= fun u ↦
            splitAdditiveM ($ᵗ F : ProbComp F) (n + 1) u >>= fun rest ↦
              pure (0 :: rest)) := by
        simp [splitAdditiveM, zeroAt, ← bind_pure_comp, bind_assoc]
      rw [hExpand s₀, hExpand s₁]
      have hL := EvalDistEq.bind_left (uniformSample_sub_left_evalDistEq s₀)
        (fun u ↦ splitAdditiveM ($ᵗ F : ProbComp F) (n + 1) u >>= fun rest ↦ pure (0 :: rest))
      have hR := EvalDistEq.bind_left (uniformSample_sub_left_evalDistEq s₁)
        (fun u ↦ splitAdditiveM ($ᵗ F : ProbComp F) (n + 1) u >>= fun rest ↦ pure (0 :: rest))
      exact hL.trans hR.symm
  | n + 2, j + 1, hj, s₀, s₁ => by
      have hExpand (s : F) :
          (zeroAt (j + 1) <$> splitAdditiveM ($ᵗ F : ProbComp F) (n + 2) s) =
          (($ᵗ F : ProbComp F) >>= fun r ↦
            (zeroAt j <$> splitAdditiveM ($ᵗ F : ProbComp F) (n + 1) (s - r)) >>= fun rest ↦
              pure (r :: rest)) := by
        simp [splitAdditiveM, zeroAt, ← bind_pure_comp, bind_assoc]
      rw [hExpand s₀, hExpand s₁]
      refine EvalDistEq.bind_right ($ᵗ F) fun r ↦ ?_
      have ih := splitAdditiveM_zeroAt_evalDistEq (n + 1) j (Nat.lt_of_succ_lt_succ hj)
        (s₀ - r) (s₁ - r)
      exact EvalDistEq.bind_left ih (fun rest ↦ pure (r :: rest))

/-- `sampleListM ($ᵗ α) n` is equal in distribution to
`List.Vector.toList <$> ($ᵗ (List.Vector α n))`. -/
theorem sampleListM_evalDistEq_vector {α : Type} [SampleableType α] :
    ∀ n : Nat,
      sampleListM ($ᵗ α : ProbComp α) n =ᵈ
        (List.Vector.toList <$> ($ᵗ (List.Vector α n) : ProbComp (List.Vector α n)))
  | 0 => by
      refine EvalDistEq.of_forall_prEvent_eq fun p ↦ ?_
      have hconst : (List.Vector.toList <$> ($ᵗ (List.Vector α 0) : ProbComp (List.Vector α 0))) =
          ((fun _ ↦ ([] : List α)) <$> ($ᵗ (List.Vector α 0) : ProbComp (List.Vector α 0))) := by
        congr 1
        funext v
        cases v with
        | mk l hl => exact List.eq_nil_of_length_eq_zero hl
      rw [hconst, prEvent_map]
      simp only [sampleListM]
      by_cases hp : p []
      · have hL : Pr{let x ← (pure [] : ProbComp (List α))}[p x] = 1 := by simp [hp]
        have hR : Pr{let _ ← ($ᵗ (List.Vector α 0) : ProbComp (List.Vector α 0))}[p []] = 1 :=
          (SampleableType.prEvent_uniformSample_eq_one_iff
            (α := List.Vector α 0) (fun _ ↦ p [])).mpr fun _ ↦ hp
        exact hL.trans hR.symm
      · have hL : Pr{let x ← (pure [] : ProbComp (List α))}[p x] = 0 := by simp [hp]
        have hR : Pr{let _ ← ($ᵗ (List.Vector α 0) : ProbComp (List.Vector α 0))}[p []] = 0 :=
          (SampleableType.prEvent_uniformSample_eq_zero_iff
            (α := List.Vector α 0) (fun _ ↦ p [])).mpr fun _ ↦ hp
        exact hL.trans hR.symm
  | n + 1 => by
      have hsucc := SampleableType.evalDistEq_uniformSample_vector_succ (α := α) n
      have hmap := hsucc.map List.Vector.toList
      have hrhs :
          (List.Vector.toList <$> (do
            let a ← ($ᵗ α : ProbComp α)
            let rest ← ($ᵗ (List.Vector α n) : ProbComp (List.Vector α n))
            pure (a ::ᵥ rest))) =
          (($ᵗ α : ProbComp α) >>= fun a ↦
            (List.Vector.toList <$> ($ᵗ (List.Vector α n) : ProbComp (List.Vector α n))) >>=
              fun xs ↦ pure (a :: xs)) := by
        simp [← bind_pure_comp, bind_assoc, List.Vector.toList_cons]
      rw [hrhs] at hmap
      refine EvalDistEq.trans ?_ hmap.symm
      unfold sampleListM
      refine EvalDistEq.bind_right ($ᵗ α) fun a ↦ ?_
      exact EvalDistEq.bind_left (sampleListM_evalDistEq_vector n) (fun xs ↦ pure (a :: xs))

/-- Coordinatewise vector translation `v ↦ v + δ` on `List.Vector G n` is bijective. -/
theorem vector_add_bijective {G : Type} [AddGroup G] {n : Nat} (δ : List.Vector G n) :
    Function.Bijective (fun v : List.Vector G n ↦ v.map₂ (· + ·) δ) := by
  refine ⟨fun a b h ↦ ?_, fun w ↦ ⟨w.map₂ (· - ·) δ, ?_⟩⟩
  · apply List.Vector.ext
    intro i
    have hi := congrArg (fun u : List.Vector G n ↦ u.get i) h
    simp only [List.Vector.get_map₂] at hi
    exact add_right_cancel hi
  · apply List.Vector.ext
    intro i
    simp [List.Vector.get_map₂, sub_add_cancel]

theorem toList_map₂_add {G : Type} [AddGroup G] :
    ∀ {n : Nat} (v δ : List.Vector G n),
      (v.map₂ (· + ·) δ).toList = List.zipWith (· + ·) v.toList δ.toList
  | _, ⟨_, _⟩, ⟨_, _⟩ => rfl

end UniformHelpers

/-! ## 2. Vanishing Polynomial Shift Lemma for Shamir `< k` Shares -/

section VanishingShift

variable {F : Type} [Field F]

/-- Extract `len` consecutive polynomial coefficients
`[P.coeff start, …, P.coeff (start + len - 1)]`. -/
noncomputable def coeffsOfPoly (P : F[X]) : Nat → Nat → List F
  | _, 0 => []
  | start, len + 1 => P.coeff start :: coeffsOfPoly P (start + 1) len

theorem coeffsOfPoly_length (P : F[X]) :
    ∀ (start len : Nat), (coeffsOfPoly P start len).length = len
  | _, 0 => rfl
  | start, len + 1 => by simp [coeffsOfPoly, coeffsOfPoly_length P (start + 1) len]

theorem coeff_polyOfCoeffs :
    ∀ (cs : List F) (m : Nat),
      (polyOfCoeffs cs).coeff m = (cs[m]?).getD 0
  | [], _ => by simp [polyOfCoeffs]
  | _ :: _, 0 => by simp [polyOfCoeffs]
  | _ :: cs, m + 1 => by
      simp [polyOfCoeffs, coeff_X_mul, coeff_polyOfCoeffs cs m]

theorem getElem?_coeffsOfPoly (P : F[X]) :
    ∀ (start len m : Nat),
      (coeffsOfPoly P start len)[m]? = if m < len then some (P.coeff (start + m)) else none
  | _, 0, _ => by simp [coeffsOfPoly]
  | _, _ + 1, 0 => by simp [coeffsOfPoly]
  | start, len + 1, m + 1 => by
      simp only [coeffsOfPoly, List.getElem?_cons_succ, getElem?_coeffsOfPoly P (start + 1) len m]
      by_cases hm : m < len
      · have hm1 : m + 1 < len + 1 := Nat.succ_lt_succ hm
        simp only [hm, hm1, ↓reduceIte]
        congr 2
        omega
      · have hm1 : ¬ m + 1 < len + 1 := by omega
        simp [hm, hm1]

/-- If `P` has `natDegree < k`, `polyOfCoeffs (coeffsOfPoly P 0 k) = P`. -/
theorem polyOfCoeffs_coeffsOfPoly_eq {P : F[X]} {k : Nat}
    (hdeg : P.natDegree < k) :
    polyOfCoeffs (coeffsOfPoly P 0 k) = P := by
  ext m
  rw [coeff_polyOfCoeffs, getElem?_coeffsOfPoly, Nat.zero_add]
  by_cases hm : m < k
  · simp [hm]
  · simp only [hm, ↓reduceIte, Option.getD_none]
    exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (by omega))).symm

/-- `polyOfCoeffs` is additive under equal-length `List.zipWith (· + ·)`. -/
theorem polyOfCoeffs_zipWith_add :
    ∀ (as bs : List F), as.length = bs.length →
      polyOfCoeffs (List.zipWith (· + ·) as bs) = polyOfCoeffs as + polyOfCoeffs bs
  | [], [], _ => by simp [polyOfCoeffs]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: as, b :: bs, h => by
      have ih := polyOfCoeffs_zipWith_add as bs (by simpa using h)
      simp only [List.zipWith_cons_cons, polyOfCoeffs, ih, map_add]
      ring

/-- Vanishing polynomial `∏_{j ∈ idxs} (1 - (evalPoint j)⁻¹ · X)` taking value `1` at `0`
and `0` at `evalPoint j` for every `j ∈ idxs`. -/
noncomputable def vanishingAtPoints : List Nat → F[X]
  | [] => 1
  | j :: js => (1 - C (evalPoint j : F)⁻¹ * X) * vanishingAtPoints js

theorem vanishingAtPoints_eval_zero :
    ∀ js : List Nat, (vanishingAtPoints (F := F) js).eval 0 = 1
  | [] => by simp [vanishingAtPoints]
  | _ :: js => by simp [vanishingAtPoints, vanishingAtPoints_eval_zero js]

theorem vanishingAtPoints_eval_mem :
    ∀ {js : List Nat} {i : Nat},
      i ∈ js → (evalPoint i : F) ≠ 0 →
      (vanishingAtPoints (F := F) js).eval (evalPoint i) = 0
  | [], _, hmem, _ => by nomatch hmem
  | j :: js, i, hmem, hne => by
      simp only [vanishingAtPoints, eval_mul, eval_sub, eval_one, eval_C, eval_X]
      rcases List.mem_cons.mp hmem with rfl | htail
      · rw [inv_mul_cancel₀ hne, sub_self, zero_mul]
      · rw [vanishingAtPoints_eval_mem htail hne, mul_zero]

theorem natDegree_vanishingAtPoints_le :
    ∀ js : List Nat, (vanishingAtPoints (F := F) js).natDegree ≤ js.length
  | [] => by simp [vanishingAtPoints]
  | j :: js => by
      simp only [vanishingAtPoints, List.length_cons]
      refine (natDegree_mul_le (p := 1 - C (evalPoint j : F)⁻¹ * X)
        (q := vanishingAtPoints js)).trans ?_
      have h1 : (1 - C (evalPoint j : F)⁻¹ * X).natDegree ≤ 1 := by
        refine (natDegree_sub_le 1 (C (evalPoint j : F)⁻¹ * X)).trans ?_
        simp only [natDegree_one, Nat.zero_max]
        exact (natDegree_mul_le (p := C (evalPoint j : F)⁻¹) (q := X)).trans (by simp [natDegree_C])
      have ih := natDegree_vanishingAtPoints_le js
      omega

/-- **Shamir Coefficient Shift Existence**: For any set of satisfied indices `satIdxs` with
`satIdxs.length < k` (`1 ≤ k`) whose evaluation points are nonzero in `F`, and any secrets
`s₀, s₁ : F`, there exists a shift vector `δ : List.Vector F (k - 1)` such that for every
`v : List.Vector F (k - 1)` and every `i ∈ satIdxs`,
`evalCoeffs (s₀ :: (v.map₂ (· + ·) δ).toList) (evalPoint i)` equals
`evalCoeffs (s₁ :: v.toList) (evalPoint i)`. -/
theorem exists_shamir_coeff_shift {k : Nat} (hk1 : 1 ≤ k)
    (satIdxs : List Nat) (hlen : satIdxs.length < k)
    (hpt : ∀ i ∈ satIdxs, (evalPoint i : F) ≠ 0)
    (s₀ s₁ : F) :
    ∃ δ : List.Vector F (k - 1),
      ∀ (v : List.Vector F (k - 1)) (i : Nat), i ∈ satIdxs →
        evalCoeffs (s₀ :: (v.map₂ (· + ·) δ).toList) (evalPoint i) =
          evalCoeffs (s₁ :: v.toList) (evalPoint i) := by
  let Δ : F[X] := C (s₀ - s₁) * vanishingAtPoints satIdxs
  let δList : List F := coeffsOfPoly Δ 1 (k - 1)
  have hδlen : δList.length = k - 1 := coeffsOfPoly_length Δ 1 (k - 1)
  have hΔdeg : Δ.natDegree < k := by
    have h1 : Δ.natDegree ≤ (C (s₀ - s₁)).natDegree + (vanishingAtPoints satIdxs).natDegree :=
      natDegree_mul_le
    have h2 : (C (s₀ - s₁)).natDegree = 0 := natDegree_C _
    have h3 := natDegree_vanishingAtPoints_le (F := F) satIdxs
    omega
  have hΔ0 : Δ.coeff 0 = s₀ - s₁ := by
    rw [coeff_zero_eq_eval_zero]
    simp [Δ, vanishingAtPoints_eval_zero]
  have hΔcoeffs : coeffsOfPoly Δ 0 k = (s₀ - s₁) :: δList := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [coeffsOfPoly, hΔ0, δList]
  have hΔpoly : polyOfCoeffs ((s₀ - s₁) :: δList) = Δ := by
    rw [← hΔcoeffs]
    exact polyOfCoeffs_coeffsOfPoly_eq hΔdeg
  let δVec : List.Vector F (k - 1) := ⟨δList, hδlen⟩
  refine ⟨δVec, fun v i hi ↦ ?_⟩
  rw [toList_map₂_add v δVec]
  have hv : v.toList.length = k - 1 := v.2
  have hhead : s₀ :: List.zipWith (· + ·) v.toList δVec.toList =
      List.zipWith (· + ·) (s₁ :: v.toList) ((s₀ - s₁) :: δList) := by
    simp [δVec, add_sub_cancel]
  rw [← eval_polyOfCoeffs, ← eval_polyOfCoeffs, hhead,
    polyOfCoeffs_zipWith_add (s₁ :: v.toList) ((s₀ - s₁) :: δList) (by simp [hv, hδlen]),
    hΔpoly, eval_add]
  have hvan : Δ.eval (evalPoint i) = 0 := by
    simp [Δ, vanishingAtPoints_eval_mem hi (hpt i hi)]
  rw [hvan, add_zero]

end VanishingShift

/-! ## 3. Distributional Indistinguishability on Unauthorized Sets (`=ᵈ`) -/

section PrivacyTheorem

variable {F : Type} [Field F] [SampleableType F]

/-- Congruence of masked `shareListZipM` when two target secret lists agree on all satisfied
children and unsatisfied children have secret-independent masked distributions. -/
private theorem shareListZip_mask_congr_on_sat (auth : SignedLit → Bool) :
    ∀ (ps : List MonotonePolicy) (vs₀ vs₁ : List F),
      vs₀.length = ps.length →
      vs₁.length = ps.length →
      (∀ i (hp : i < ps.length) (h0 : i < vs₀.length) (h1 : i < vs₁.length),
        ((ps[i]'hp).satisfiedB auth = true → vs₀[i]'h0 = vs₁[i]'h1) ∧
        ((ps[i]'hp).satisfiedB auth = false →
          ∀ a b : F,
            (ShareTree.mask auth <$> shareProb (ps[i]'hp) a) =ᵈ
              (ShareTree.mask auth <$> shareProb (ps[i]'hp) b))) →
      (ShareTree.maskList auth <$> shareListZipM ($ᵗ F : ProbComp F) ps vs₀) =ᵈ
        (ShareTree.maskList auth <$> shareListZipM ($ᵗ F : ProbComp F) ps vs₁)
  | [], [], [], _, _, _ => by
      simp [shareListZipM, ShareTree.maskList]
  | _ :: _, [], _, h0, _, _ => by simp at h0
  | _, _ :: _, [], h0, h1, _ => by simp at h0 h1; omega
  | [], _ :: _, _, h0, _, _ => by simp at h0
  | p :: ps, v₀ :: vs₀, v₁ :: vs₁, h0, h1, hpt => by
      have ⟨hHeadEq, hHeadIndep⟩ := hpt 0 (by simp) (by simp) (by simp)
      have hTail := shareListZip_mask_congr_on_sat auth ps vs₀ vs₁
        (by simpa using h0) (by simpa using h1)
        (fun i hp hv0 hv1 ↦ hpt (i + 1) (Nat.succ_lt_succ hp)
          (Nat.succ_lt_succ hv0) (Nat.succ_lt_succ hv1))
      have hHeadDist : (ShareTree.mask auth <$> shareProb p v₀) =ᵈ
          (ShareTree.mask auth <$> shareProb p v₁) := by
        cases hpB : p.satisfiedB auth with
        | true =>
            have hv : v₀ = v₁ := hHeadEq hpB
            subst hv
            exact EvalDistEq.rfl
        | false =>
            exact hHeadIndep hpB v₀ v₁
      have hExpand (v : F) (vs : List F) :
          (ShareTree.maskList auth <$> shareListZipM ($ᵗ F : ProbComp F) (p :: ps) (v :: vs)) =
          ((ShareTree.mask auth <$> shareProb p v) >>= fun mt ↦
            (ShareTree.maskList auth <$> shareListZipM ($ᵗ F : ProbComp F) ps vs) >>= fun mts ↦
              pure (mt :: mts)) := by
        simp [shareListZipM, shareProb, ShareTree.maskList, ← bind_pure_comp, bind_assoc]
      rw [hExpand v₀ vs₀, hExpand v₁ vs₁]
      exact EvalDistEq.bind_congr hHeadDist fun mt ↦
        EvalDistEq.bind_left hTail (fun mts ↦ pure (mt :: mts))

/-- Total non-dependent index lookup checking whether child `i` of `ps` is satisfied. -/
private def satAtIdx (auth : SignedLit → Bool) (ps : List MonotonePolicy) (i : Nat) : Bool :=
  match ps[i]? with
  | some p => p.satisfiedB auth
  | none => false

private theorem filter_satAtIdx_length (auth : SignedLit → Bool) :
    ∀ ps : List MonotonePolicy,
      ((List.range ps.length).filter (satAtIdx auth ps)).length =
        MonotonePolicy.countSatisfied auth ps
  | [] => by simp [MonotonePolicy.countSatisfied]
  | p :: ps => by
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have h0 : satAtIdx auth (p :: ps) 0 = p.satisfiedB auth := rfl
      have hsucc : (satAtIdx auth (p :: ps) ∘ Nat.succ) = satAtIdx auth ps := by
        funext i
        rfl
      rw [h0, hsucc]
      simp only [MonotonePolicy.countSatisfied]
      split_ifs <;> (simp [filter_satAtIdx_length auth ps]; try omega)

/-- If `countSatisfied auth ps < ps.length`, some index `j < ps.length` has
`(ps[j]).satisfiedB auth = false`. -/
private theorem exists_unsat_idx_of_countSatisfied_lt (auth : SignedLit → Bool) :
    ∀ ps : List MonotonePolicy,
      MonotonePolicy.countSatisfied auth ps < ps.length →
      ∃ j : Nat, ∃ hj : j < ps.length, (ps[j]'hj).satisfiedB auth = false
  | [], hlt => by simp [MonotonePolicy.countSatisfied] at hlt
  | p :: ps, hlt => by
      cases hp : p.satisfiedB auth with
      | false => exact ⟨0, Nat.zero_lt_succ _, hp⟩
      | true =>
          simp only [MonotonePolicy.countSatisfied, hp, ↓reduceIte, List.length_cons] at hlt
          obtain ⟨j, hj, hunsat⟩ := exists_unsat_idx_of_countSatisfied_lt auth ps (by omega)
          exact ⟨j + 1, Nat.succ_lt_succ hj, hunsat⟩

mutual

/-- **Perfect Information-Theoretic Privacy (`EvalDistEq`)**:
For every well-formed `mp` over a valid Shamir field `F`, if `mp.satisfiedB auth = false`, then
for all secrets `s₀, s₁ : F`,
`ShareTree.mask auth <$> shareProb mp s₀ =ᵈ ShareTree.mask auth <$> shareProb mp s₁`. -/
theorem shareProb_mask_unauthorized_evalDistEq (auth : SignedLit → Bool) {W : Nat}
    (hW : ∀ m : Nat, 1 ≤ m → m ≤ W → (m : F) ≠ 0) :
    ∀ (mp : MonotonePolicy),
      mp.wellFormedB = true →
      mp.maxThreshWidth ≤ W →
      mp.satisfiedB auth = false →
      ∀ s₀ s₁ : F,
        (ShareTree.mask auth <$> shareProb mp s₀) =ᵈ
          (ShareTree.mask auth <$> shareProb mp s₁)
  | .lit _, _, _, hunsat, _, _ => by
      simp only [MonotonePolicy.satisfiedB] at hunsat
      simp [shareProb, shareM, ShareTree.mask, hunsat]
  | .all ps, hw, hmax, hunsat, s₀, s₁ => by
      simp only [MonotonePolicy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      simp only [MonotonePolicy.maxThreshWidth] at hmax
      simp only [MonotonePolicy.satisfiedB, hw.1, Bool.not_false, Bool.true_and,
        decide_eq_false_iff_not, not_le] at hunsat
      have hp1 : 1 ≤ ps.length := by cases ps with | nil => simp at hw | cons _ _ => simp
      obtain ⟨j, hj, hjUnsat⟩ := exists_unsat_idx_of_countSatisfied_lt auth ps hunsat
      have ⟨hindep, _⟩ := shareList_privacy_aux auth hW ps hw.2 hmax
      let runAll (parts : List F) : ProbComp (ShareTree (Option F)) :=
        ShareTree.all <$> (ShareTree.maskList auth <$> shareListZipM ($ᵗ F : ProbComp F) ps parts)
      have hwrap (s : F) :
          (ShareTree.mask auth <$> shareProb (.all ps) s) =
          (splitAdditiveM ($ᵗ F : ProbComp F) ps.length s >>= runAll) := by
        simp [shareProb, shareM, runAll, ShareTree.mask, ← bind_pure_comp, bind_assoc]
      rw [hwrap s₀, hwrap s₁]
      have hZeroCong (s : F) :
          (splitAdditiveM ($ᵗ F : ProbComp F) ps.length s >>= runAll) =ᵈ
          ((zeroAt j <$> splitAdditiveM ($ᵗ F : ProbComp F) ps.length s) >>= runAll) := by
        have hrhs : ((zeroAt j <$> splitAdditiveM ($ᵗ F : ProbComp F) ps.length s) >>= runAll) =
            (splitAdditiveM ($ᵗ F : ProbComp F) ps.length s >>= fun parts ↦
              runAll (zeroAt j parts)) := by
          simp [← bind_pure_comp, bind_assoc]
        rw [hrhs]
        refine OracleComp.EvalDistEq.bind_congr_of_support
          (splitAdditiveM ($ᵗ F : ProbComp F) ps.length s) fun parts hmem ↦ ?_
        have ⟨hplen, _⟩ := support_splitAdditiveM_spec ps.length s parts hp1 hmem
        have hcong := shareListZip_mask_congr_on_sat auth ps parts (zeroAt j parts)
          hplen ((zeroAt_length j parts).trans hplen)
          (fun i hp h0 h1 ↦ by
            refine ⟨fun hiSat ↦ ?_, fun hiU ↦ hindep (ps[i]'hp) (List.getElem_mem hp) hiU⟩
            have hne : i ≠ j := by
              intro heq; subst heq
              rw [hjUnsat] at hiSat; nomatch hiSat
            exact (zeroAt_getElem_of_ne j parts i h0 h1 hne).symm)
        exact hcong.map ShareTree.all
      have hMid := EvalDistEq.bind_left
        (splitAdditiveM_zeroAt_evalDistEq (F := F) ps.length j hj s₀ s₁) runAll
      exact (hZeroCong s₀).trans (hMid.trans (hZeroCong s₁).symm)
  | .any ps, hw, hmax, hunsat, s₀, s₁ => by
      simp only [MonotonePolicy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      simp only [MonotonePolicy.maxThreshWidth] at hmax
      simp only [MonotonePolicy.satisfiedB, decide_eq_false_iff_not] at hunsat
      have hallFalse : ∀ p ∈ ps, p.satisfiedB auth = false := by
        intro p hp
        cases hpB : p.satisfiedB auth with
        | false => rfl
        | true =>
            exfalso
            apply hunsat
            clear hw hmax hunsat
            induction ps with
            | nil => nomatch hp
            | cons q qs ih =>
                simp only [MonotonePolicy.countSatisfied]
                rcases List.mem_cons.mp hp with rfl | htl
                · simp [hpB]
                · have := ih htl
                  split_ifs <;> omega
      have ⟨_, hrep⟩ := shareList_privacy_aux auth hW ps hw.2 hmax
      have hwrap (s : F) :
          (ShareTree.mask auth <$> shareProb (.any ps) s) =
          (ShareTree.any <$> (ShareTree.maskList auth <$>
            shareListReplicateM ($ᵗ F : ProbComp F) ps s)) := by
        simp [shareProb, shareM, ShareTree.mask, ← bind_pure_comp, bind_assoc]
      rw [hwrap s₀, hwrap s₁]
      exact (hrep hallFalse s₀ s₁).map ShareTree.any
  | .thresh k ps, hw, hmax, hunsat, s₀, s₁ => by
      simp only [MonotonePolicy.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨hk1, hkn⟩, hlist⟩ := hw
      simp only [MonotonePolicy.maxThreshWidth, max_le_iff] at hmax
      simp only [MonotonePolicy.satisfiedB, Bool.and_eq_false_imp, decide_eq_true_eq,
        decide_eq_false_iff_not, not_le] at hunsat
      have hcntLt : MonotonePolicy.countSatisfied auth ps < k := hunsat hk1
      let satIdxs : List Nat := (List.range ps.length).filter (satAtIdx auth ps)
      have hsatLen : satIdxs.length < k := by
        rw [filter_satAtIdx_length auth ps]
        exact hcntLt
      have hsatNz : ∀ i ∈ satIdxs, (evalPoint i : F) ≠ 0 := by
        intro i hi
        have hiRange : i < ps.length := List.mem_range.mp (List.mem_of_mem_filter hi)
        exact evalPoint_ne_zero hW (Nat.lt_of_lt_of_le hiRange hmax.1)
      obtain ⟨δVec, hδeval⟩ := exists_shamir_coeff_shift hk1 satIdxs hsatLen hsatNz s₀ s₁
      have ⟨hindepElem, _⟩ := shareList_privacy_aux auth hW ps hlist hmax.2
      let runThresh (s : F) (coeffs : List F) : ProbComp (ShareTree (Option F)) :=
        ShareTree.thresh k <$>
          (ShareTree.maskList auth <$>
            shareListZipM ($ᵗ F : ProbComp F) ps (shamirEvaluations s coeffs ps.length))
      have hwrap (s : F) :
          (ShareTree.mask auth <$> shareProb (.thresh k ps) s) =
          (sampleListM ($ᵗ F : ProbComp F) (k - 1) >>= runThresh s) := by
        simp [shareProb, shareM, runThresh, ShareTree.mask, ← bind_pure_comp, bind_assoc]
      rw [hwrap s₀, hwrap s₁]
      have hVecL :
          (sampleListM ($ᵗ F : ProbComp F) (k - 1) >>= runThresh s₀) =ᵈ
          (($ᵗ (List.Vector F (k - 1)) : ProbComp (List.Vector F (k - 1))) >>=
            fun v ↦ runThresh s₀ v.toList) := by
        have hb := EvalDistEq.bind_left (sampleListM_evalDistEq_vector (α := F) (k - 1))
          (runThresh s₀)
        have hrhs : ((List.Vector.toList <$>
            ($ᵗ (List.Vector F (k - 1)) : ProbComp (List.Vector F (k - 1)))) >>= runThresh s₀) =
            (($ᵗ (List.Vector F (k - 1)) : ProbComp (List.Vector F (k - 1))) >>=
              fun v ↦ runThresh s₀ v.toList) := by
          simp [← bind_pure_comp, bind_assoc]
        exact hrhs ▸ hb
      have hVecR :
          (sampleListM ($ᵗ F : ProbComp F) (k - 1) >>= runThresh s₁) =ᵈ
          (($ᵗ (List.Vector F (k - 1)) : ProbComp (List.Vector F (k - 1))) >>=
            fun v ↦ runThresh s₁ v.toList) := by
        have hb := EvalDistEq.bind_left (sampleListM_evalDistEq_vector (α := F) (k - 1))
          (runThresh s₁)
        have hrhs : ((List.Vector.toList <$>
            ($ᵗ (List.Vector F (k - 1)) : ProbComp (List.Vector F (k - 1)))) >>= runThresh s₁) =
            (($ᵗ (List.Vector F (k - 1)) : ProbComp (List.Vector F (k - 1))) >>=
              fun v ↦ runThresh s₁ v.toList) := by
          simp [← bind_pure_comp, bind_assoc]
        exact hrhs ▸ hb
      have hShift :
          (($ᵗ (List.Vector F (k - 1)) : ProbComp (List.Vector F (k - 1))) >>=
            fun v ↦ runThresh s₀ v.toList) =ᵈ
          (($ᵗ (List.Vector F (k - 1)) : ProbComp (List.Vector F (k - 1))) >>=
            fun v ↦ runThresh s₀ (v.map₂ (· + ·) δVec).toList) := by
        have hbij := SampleableType.map_uniformSample_evalDistEq_of_bijective
          (vector_add_bijective δVec)
        have hb := EvalDistEq.bind_left hbij.symm
          (fun v : List.Vector F (k - 1) ↦ runThresh s₀ v.toList)
        have hrhs : (((fun v : List.Vector F (k - 1) ↦ v.map₂ (· + ·) δVec) <$>
            ($ᵗ (List.Vector F (k - 1)) : ProbComp (List.Vector F (k - 1)))) >>=
              fun v ↦ runThresh s₀ v.toList) =
            (($ᵗ (List.Vector F (k - 1)) : ProbComp (List.Vector F (k - 1))) >>=
              fun v ↦ runThresh s₀ (v.map₂ (· + ·) δVec).toList) := by
          simp [← bind_pure_comp, bind_assoc]
        exact hrhs ▸ hb
      refine hVecL.trans (hShift.trans (EvalDistEq.trans ?_ hVecR.symm))
      refine EvalDistEq.bind_right ($ᵗ (List.Vector F (k - 1))) fun v ↦ ?_
      have hcong := shareListZip_mask_congr_on_sat auth ps
        (shamirEvaluations s₀ (v.map₂ (· + ·) δVec).toList ps.length)
        (shamirEvaluations s₁ v.toList ps.length)
        (shamirEvaluationsAux_length _ _ 0 ps.length)
        (shamirEvaluationsAux_length _ _ 0 ps.length)
        (fun i hp h0 h1 ↦ by
          refine ⟨fun hiSat ↦ ?_,
            fun hiUnsat ↦ hindepElem (ps[i]'hp) (List.getElem_mem hp) hiUnsat⟩
          have hiMem : i ∈ satIdxs := by
            refine List.mem_filter.mpr ⟨List.mem_range.mpr hp, ?_⟩
            simpa [satAtIdx, List.getElem?_eq_getElem hp] using hiSat
          unfold shamirEvaluations at h0 h1 ⊢
          rw [shamirEvaluationsAux_getElem _ _ 0 ps.length i h0,
            shamirEvaluationsAux_getElem _ _ 0 ps.length i h1, Nat.zero_add]
          exact hδeval v i hiMem)
      exact hcong.map (ShareTree.thresh k)

/-- Combined structural list helper providing both element-wise secret-independence and
`shareListReplicateM` secret-independence. -/
theorem shareList_privacy_aux (auth : SignedLit → Bool) {W : Nat}
    (hW : ∀ m : Nat, 1 ≤ m → m ≤ W → (m : F) ≠ 0) :
    ∀ (ps : List MonotonePolicy),
      MonotonePolicy.wellFormedListB ps = true →
      MonotonePolicy.maxThreshWidthList ps ≤ W →
      (∀ p ∈ ps, p.satisfiedB auth = false →
        ∀ a b : F, (ShareTree.mask auth <$> shareProb p a) =ᵈ
          (ShareTree.mask auth <$> shareProb p b)) ∧
      ((∀ p ∈ ps, p.satisfiedB auth = false) →
        ∀ s₀ s₁ : F,
          (ShareTree.maskList auth <$> shareListReplicateM ($ᵗ F : ProbComp F) ps s₀) =ᵈ
            (ShareTree.maskList auth <$> shareListReplicateM ($ᵗ F : ProbComp F) ps s₁))
  | [], _, _ =>
      ⟨fun _ h ↦ (by nomatch h), fun _ _ _ ↦ EvalDistEq.rfl⟩
  | p :: ps, hw, hmax => by
      simp only [MonotonePolicy.wellFormedListB, Bool.and_eq_true] at hw
      simp only [MonotonePolicy.maxThreshWidthList, max_le_iff] at hmax
      have ⟨ihElem, ihRep⟩ := shareList_privacy_aux auth hW ps hw.2 hmax.2
      refine ⟨fun q hq hqU ↦ ?_, fun hall s₀ s₁ ↦ ?_⟩
      · rcases List.mem_cons.mp hq with heq | htl
        · rw [heq] at hqU ⊢
          exact shareProb_mask_unauthorized_evalDistEq auth hW p hw.1 hmax.1 hqU
        · exact ihElem q htl hqU
      · have hp := shareProb_mask_unauthorized_evalDistEq auth hW p hw.1 hmax.1
          (hall p List.mem_cons_self) s₀ s₁
        have hps := ihRep (fun u hu ↦ hall u (List.mem_cons_of_mem p hu)) s₀ s₁
        have hExpand (s : F) :
            (ShareTree.maskList auth <$> shareListReplicateM ($ᵗ F : ProbComp F) (p :: ps) s) =
            ((ShareTree.mask auth <$> shareProb p s) >>= fun mt ↦
              (ShareTree.maskList auth <$> shareListReplicateM ($ᵗ F : ProbComp F) ps s) >>=
                fun mts ↦ pure (mt :: mts)) := by
          simp [shareListReplicateM, shareProb, ShareTree.maskList, ← bind_pure_comp, bind_assoc]
        rw [hExpand s₀, hExpand s₁]
        exact EvalDistEq.bind_congr hp fun mt ↦
          EvalDistEq.bind_left hps (fun mts ↦ pure (mt :: mts))

end

/-- **Headline `VCVio` Measure Privacy Theorem**: Under the discrete measurable structure on
`ShareTree (Option F)`, whenever `mp.satisfiedB auth = false`, the output measure of masked shares
is identical for any two secrets `s₀, s₁ : F`:
`𝒟[ShareTree.mask auth <$> shareProb mp s₀] = 𝒟[ShareTree.mask auth <$> shareProb mp s₁]`. -/
theorem evalDist_share_unauthorized_eq {mp : MonotonePolicy} {auth : SignedLit → Bool}
    (hw : mp.WellFormed) (hF : ValidFieldFor F mp) (hunsat : mp.satisfiedB auth = false)
    (s₀ s₁ : F) :
    letI : MeasurableSpace (ShareTree (Option F)) := ⊤
    𝒟[ShareTree.mask auth <$> shareProb mp s₀] =
      𝒟[ShareTree.mask auth <$> shareProb mp s₁] := by
  let : MeasurableSpace (ShareTree (Option F)) := ⊤
  exact (shareProb_mask_unauthorized_evalDistEq auth hF mp hw (Nat.le_refl _)
    hunsat s₀ s₁).evalDist_eq

end PrivacyTheorem

end VeriDisclose.SecretSharing
