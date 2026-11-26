/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import VCVio.OracleComp.Support
public import VeriDisclose.Policy.Proofs
public import VeriDisclose.SecretSharing.Scheme

/-!
# Hierarchical Secret Sharing Reconstruction Soundness and Completeness

Establishes support-level soundness and completeness of `SecretSharing.shareProb` and
`SecretSharing.reconstructTree` over any field `F` whose non-zero small integers cover the
maximum threshold branching width of the policy (`ValidFieldFor F mp`):

1. **Tree Flattening Bijection (`unflattenShares_flatten_mask`)**: Mapping selective leaf
   decryption across `tree.flattenLeaves` and reassembling via `mp.unflattenShares` produces
   `some (tree.mask auth)`.
2. **Lagrange Interpolation at Zero (`lagrangeAtZero_eq_secret`)**: Evaluating `lagrangeAtZero`
   on any `k` distinct `(x_i, P(x_i))` pairs of a polynomial `P` of degree `< k` recovers `P(0)`.
3. **Tree Reconstruction Theorem (`reconstructTree_mask_spec`)**: For every well-formed `mp`,
   secret `s : F`, authorization predicate `auth`, and `tree ∈ support (shareProb mp s)`:
   - Soundness: `reconstructTree (tree.mask auth) = some v → v = s`;
   - Completeness: `mp.satisfiedB auth = true → reconstructTree (tree.mask auth) = some s`.
-/

@[expose] public section

namespace VeriDisclose

/-! ## 1. `ShareTree` Mapping and Flattening Roundtrip -/

namespace ShareTree

mutual

/-- Map leaf values using both their `SignedLit` label and payload while preserving skeleton. -/
def mapWithLit {α β : Type} (g : SignedLit → α → β) : ShareTree α → ShareTree β
  | .leaf l v => .leaf l (g l v)
  | .all cs => .all (mapWithLitList g cs)
  | .any cs => .any (mapWithLitList g cs)
  | .thresh k cs => .thresh k (mapWithLitList g cs)

/-- Map leaf values across a list of child share trees. -/
def mapWithLitList {α β : Type} (g : SignedLit → α → β) :
    List (ShareTree α) → List (ShareTree β)
  | [] => []
  | t :: ts => mapWithLit g t :: mapWithLitList g ts

end

theorem maskList_length {α : Type} (auth : SignedLit → Bool) :
    ∀ cs : List (ShareTree α), (maskList auth cs).length = cs.length
  | [] => rfl
  | _ :: ts => by simp [maskList, maskList_length auth ts]

mutual

/-- `mask auth` is a special case of `mapWithLit`. -/
theorem mapWithLit_mask_eq {α : Type} (auth : SignedLit → Bool) :
    ∀ t : ShareTree α,
      t.mapWithLit (fun l v ↦ if auth l then some v else none) = t.mask auth
  | .leaf _ _ => rfl
  | .all cs => by simp [mapWithLit, mask, mapWithLitList_mask_eq auth cs]
  | .any cs => by simp [mapWithLit, mask, mapWithLitList_mask_eq auth cs]
  | .thresh k cs => by simp [mapWithLit, mask, mapWithLitList_mask_eq auth cs]

/-- List helper for `mapWithLit_mask_eq`. -/
theorem mapWithLitList_mask_eq {α : Type} (auth : SignedLit → Bool) :
    ∀ cs : List (ShareTree α),
      mapWithLitList (fun l v ↦ if auth l then some v else none) cs = maskList auth cs
  | [] => rfl
  | t :: ts => by
      simp [mapWithLitList, maskList, mapWithLit_mask_eq auth t, mapWithLitList_mask_eq auth ts]

end

mutual

/-- `fillLeavesAux` on `t.skeleton` consumes the exact prefix `t.flattenLeaves` mapped by `g`. -/
theorem fillLeavesAux_flatten {α β : Type} (g : SignedLit → α → β) :
    ∀ (t : ShareTree α) (rest : List β),
      t.skeleton.fillLeavesAux ((t.flattenLeaves.map fun p ↦ g p.1 p.2) ++ rest) =
        some (t.mapWithLit g, rest)
  | .leaf _ _, _ => rfl
  | .all cs, rest => by
      have ih := fillLeavesListAux_flatten g cs rest
      simp [skeleton, flattenLeaves, mapWithLit, MonotonePolicy.fillLeavesAux, ih]
  | .any cs, rest => by
      have ih := fillLeavesListAux_flatten g cs rest
      simp [skeleton, flattenLeaves, mapWithLit, MonotonePolicy.fillLeavesAux, ih]
  | .thresh _ cs, rest => by
      have ih := fillLeavesListAux_flatten g cs rest
      simp [skeleton, flattenLeaves, mapWithLit, MonotonePolicy.fillLeavesAux, ih]

/-- List helper for `fillLeavesAux_flatten`. -/
theorem fillLeavesListAux_flatten {α β : Type} (g : SignedLit → α → β) :
    ∀ (cs : List (ShareTree α)) (rest : List β),
      MonotonePolicy.fillLeavesListAux (skeletonList cs)
        ((flattenLeavesList cs).map (fun p ↦ g p.1 p.2) ++ rest) =
        some (mapWithLitList g cs, rest)
  | [], _ => rfl
  | t :: ts, rest => by
      have iht :=
        fillLeavesAux_flatten g t ((flattenLeavesList ts).map (fun p ↦ g p.1 p.2) ++ rest)
      have ihts := fillLeavesListAux_flatten g ts rest
      simp [skeletonList, flattenLeavesList, mapWithLitList, MonotonePolicy.fillLeavesListAux,
        List.map_append, List.append_assoc, iht, ihts]

end

/-- Reassembling selective leaf decryptions along `t.skeleton` recovers `some (t.mask auth)`. -/
theorem unflattenShares_flatten_mask {α : Type} (auth : SignedLit → Bool) (t : ShareTree α) :
    t.skeleton.unflattenShares
      (t.flattenLeaves.map fun p ↦ if auth p.1 then some p.2 else none) =
      some (t.mask auth) := by
  unfold MonotonePolicy.unflattenShares
  have h := fillLeavesAux_flatten (fun l v ↦ if auth l then some v else none) t []
  rw [List.append_nil, mapWithLit_mask_eq] at h
  rw [h]

end ShareTree

namespace SecretSharing

open OracleComp Polynomial

/-- Field validity condition for Shamir thresholds in `mp`: all integers `1 ≤ m ≤ mp.maxThreshWidth`
cast to nonzero elements of `F`. -/
def ValidFieldFor (F : Type) [Field F] (mp : MonotonePolicy) : Prop :=
  ∀ m : Nat, 1 ≤ m → m ≤ mp.maxThreshWidth → (m : F) ≠ 0

section FieldDistinctness

variable {F : Type} [Field F]

/-- Under a bound `W` whose positive integers `≤ W` are nonzero in `F`, `evalPoint i ≠ 0` for
`i < W`. -/
theorem evalPoint_ne_zero {W : Nat} (hvalid : ∀ m : Nat, 1 ≤ m → m ≤ W → (m : F) ≠ 0)
    {i : Nat} (hi : i < W) :
    (evalPoint i : F) ≠ 0 := by
  unfold evalPoint
  exact hvalid (i + 1) (by omega) (by omega)

/-- Under the same bound `W`, `evalPoint` is injective on `{0, …, W - 1}`. -/
theorem evalPoint_injOn {W : Nat} (hvalid : ∀ m : Nat, 1 ≤ m → m ≤ W → (m : F) ≠ 0)
    {i j : Nat} (hi : i < W) (hj : j < W)
    (heq : (evalPoint i : F) = evalPoint j) :
    i = j := by
  unfold evalPoint at heq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hnat : (j - i) + (i + 1) = j + 1 := by omega
    have hsum : (((j - i : Nat) : F)) + ((i + 1 : Nat) : F) = 0 + ((i + 1 : Nat) : F) := by
      rw [zero_add, ← Nat.cast_add, hnat, heq]
    exact hvalid (j - i) (by omega) (by omega) (add_right_cancel hsum)
  · have hnat : (i - j) + (j + 1) = i + 1 := by omega
    have hsum : (((i - j : Nat) : F)) + ((j + 1 : Nat) : F) = 0 + ((j + 1 : Nat) : F) := by
      rw [zero_add, ← Nat.cast_add, hnat, ← heq]
    exact hvalid (i - j) (by omega) (by omega) (add_right_cancel hsum)

end FieldDistinctness

/-! ## 2. Polynomial Representation and Lagrange Interpolation at Zero -/

section LagrangeProof

variable {F : Type} [Field F]

/-- Convert coefficient list `[c₀, c₁, …]` to `c₀ + X * (c₁ + X * …) ∈ F[X]`. -/
noncomputable def polyOfCoeffs : List F → F[X]
  | [] => 0
  | c :: cs => C c + X * polyOfCoeffs cs

@[simp]
theorem eval_polyOfCoeffs (cs : List F) (x : F) :
    (polyOfCoeffs cs).eval x = evalCoeffs cs x := by
  induction cs with
  | nil => simp [polyOfCoeffs, evalCoeffs]
  | cons c cs ih => simp [polyOfCoeffs, evalCoeffs, ih]

@[simp]
theorem eval_zero_polyOfCoeffs (s : F) (cs : List F) :
    (polyOfCoeffs (s :: cs)).eval 0 = s := by
  simp [evalCoeffs]

theorem degree_polyOfCoeffs_lt :
    ∀ {cs : List F}, cs ≠ [] → (polyOfCoeffs cs).degree < (cs.length : WithBot ℕ)
  | [], h => absurd rfl h
  | [c], _ => by
      simp only [polyOfCoeffs, mul_zero, add_zero, List.length_singleton, Nat.cast_one]
      exact lt_of_le_of_lt degree_C_le (by decide)
  | c :: d :: cs, _ => by
      have ih := degree_polyOfCoeffs_lt (cs := d :: cs) (by simp)
      simp only [polyOfCoeffs, List.length_cons]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt degree_C_le
          (WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ (cs.length + 1)))
      · refine lt_of_le_of_lt (degree_mul_le X (polyOfCoeffs (d :: cs))) ?_
        rw [degree_X]
        have hlen : ((cs.length + 1 + 1 : ℕ) : WithBot ℕ) =
            1 + ((cs.length + 1 : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_add, Nat.cast_one, add_comm]
        rw [hlen]
        exact WithBot.add_lt_add_left (by simp) ih

private theorem foldl_mul_eq_prod {α : Type} (f : α → F) :
    ∀ (xs : List α) (init : F),
      xs.foldl (fun acc x ↦ acc * f x) init = init * (xs.map f).prod
  | [], init => by simp
  | x :: xs, init => by
      rw [List.foldl_cons, foldl_mul_eq_prod f xs (init * f x), List.map_cons, List.prod_cons,
        mul_assoc]

private theorem foldl_add_eq_sum {α : Type} (f : α → F) :
    ∀ (xs : List α) (init : F),
      xs.foldl (fun acc x ↦ acc + f x) init = init + (xs.map f).sum
  | [], init => by simp
  | x :: xs, init => by
      rw [List.foldl_cons, foldl_add_eq_sum f xs (init + f x), List.map_cons, List.sum_cons,
        add_assoc]

private theorem eval_zero_basisDivisor (x y : F) :
    (Lagrange.basisDivisor x y).eval 0 = y / (y - x) := by
  rw [Lagrange.basisDivisor]
  simp only [eval_mul, eval_C, eval_sub, eval_X, zero_sub, div_eq_mul_inv, ← neg_sub x y, inv_neg]
  ring

section DecidableLagrange

variable [DecidableEq F]

/-- On a duplicate-free node list `pts`, `lagrangeBasisAtZero` equals
`(Lagrange.basis univ v i).eval 0`. -/
theorem lagrangeBasisAtZero_eq_eval_basis (pts : List (F × F))
    (hnodup : (pts.map Prod.fst).Nodup) (i : Fin pts.length) :
    let v : Fin pts.length → F := fun j ↦ (pts[j.val]'j.isLt).1
    lagrangeBasisAtZero (pts.map Prod.fst) (v i) =
      (Lagrange.basis Finset.univ v i).eval 0 := by
  intro v
  have hinj : Function.Injective v := by
    intro a b hab
    have hnd := List.nodup_iff_injective_get.mp hnodup
    have hget : (pts.map Prod.fst).get (a.cast (by simp)) =
        (pts.map Prod.fst).get (b.cast (by simp)) := by
      simpa [v] using hab
    exact Fin.ext (Fin.mk.inj (hnd hget))
  have hxs : pts.map Prod.fst = (List.finRange pts.length).map v := by
    apply List.ext_getElem
    · simp
    · intro n _ _
      simp [v]
  unfold lagrangeBasisAtZero
  rw [foldl_mul_eq_prod, one_mul, hxs, List.filter_map]
  have hpred : (fun j : Fin pts.length ↦ (v j != v i)) = (fun j ↦ j != i) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · have hvne : v j ≠ v i := fun heq ↦ hji (hinj heq)
      rw [bne_iff_ne.mpr hvne, bne_iff_ne.mpr hji]
  rw [Function.comp_def]
  simp only [hpred, List.map_map]
  rw [Lagrange.basis, eval_prod]
  have hfin : ((List.finRange pts.length).filter (fun j ↦ j != i)).toFinset =
      Finset.univ.erase i := by
    ext j
    simp [Finset.mem_erase, and_comm]
  have hndFilt : ((List.finRange pts.length).filter (fun j ↦ j != i)).Nodup :=
    (List.nodup_finRange pts.length).filter _
  rw [← hfin, ← List.prod_toFinset _ hndFilt]
  congr 1
  ext j
  simp [eval_zero_basisDivisor]

/-- **Shamir Lagrange Reconstruction Lemma**: If `pts` has length `k ≥ 1`, distinct first
coordinates, and every pair `(x, y) ∈ pts` satisfies `y = evalCoeffs (s :: coeffs) x` with
`coeffs.length = k - 1`, then `lagrangeAtZero pts = s`. -/
theorem lagrangeAtZero_eq_secret {s : F} {coeffs : List F} {k : Nat} {pts : List (F × F)}
    (hk1 : 1 ≤ k) (hcoeffs : coeffs.length = k - 1) (hlen : pts.length = k)
    (hnodup : (pts.map Prod.fst).Nodup)
    (heval : ∀ p ∈ pts, p.2 = evalCoeffs (s :: coeffs) p.1) :
    lagrangeAtZero pts = s := by
  let v : Fin pts.length → F := fun j ↦ (pts[j.val]'j.isLt).1
  let r : Fin pts.length → F := fun j ↦ (pts[j.val]'j.isLt).2
  have hinj : Set.InjOn v ((Finset.univ : Finset (Fin pts.length)) : Set (Fin pts.length)) := by
    intro a _ b _ hab
    have hnd := List.nodup_iff_injective_get.mp hnodup
    have hget : (pts.map Prod.fst).get (a.cast (by simp)) =
        (pts.map Prod.fst).get (b.cast (by simp)) := by
      simpa [v] using hab
    exact Fin.ext (Fin.mk.inj (hnd hget))
  have hpts : pts = (List.finRange pts.length).map (fun j ↦ pts[j.val]'j.isLt) := by
    apply List.ext_getElem
    · simp
    · intro n _ _; simp
  have hsum : lagrangeAtZero pts = (Lagrange.interpolate Finset.univ v r).eval 0 := by
    unfold lagrangeAtZero
    set xs := pts.map Prod.fst with hxsDef
    rw [foldl_add_eq_sum, zero_add]
    have hmapEq : pts.map (fun p ↦ p.2 * lagrangeBasisAtZero xs p.1) =
        ((List.finRange pts.length).map (fun j ↦ pts[j.val]'j.isLt)).map
          (fun p ↦ p.2 * lagrangeBasisAtZero xs p.1) := by
      rw [← hpts]
    rw [hmapEq, List.map_map]
    have hfn : ((fun p : F × F ↦ p.2 * lagrangeBasisAtZero xs p.1) ∘
        fun j : Fin pts.length ↦ pts[j.val]'j.isLt) =
        fun j : Fin pts.length ↦ r j * (Lagrange.basis Finset.univ v j).eval 0 := by
      funext j
      simp only [Function.comp_apply, r, v, hxsDef]
      rw [lagrangeBasisAtZero_eq_eval_basis pts hnodup j]
    rw [hfn]
    have hfinUniv :
        (List.finRange pts.length).toFinset = (Finset.univ : Finset (Fin pts.length)) := by
      ext j; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange pts.length), hfinUniv,
      Lagrange.interpolate_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [eval_mul, eval_C]
  rw [hsum]
  let P := polyOfCoeffs (s :: coeffs)
  have hdeg : P.degree < ((Finset.univ : Finset (Fin pts.length)).card : WithBot ℕ) := by
    have hd := degree_polyOfCoeffs_lt (cs := s :: coeffs) (by simp)
    have hclen : (s :: coeffs).length = (Finset.univ : Finset (Fin pts.length)).card := by
      simp [hcoeffs, hlen]; omega
    simpa [P, hclen] using hd
  have hagree : ∀ j ∈ (Finset.univ : Finset (Fin pts.length)), P.eval (v j) = r j := by
    intro j _
    have hmem : pts[j.val]'j.isLt ∈ pts := List.getElem_mem j.isLt
    have hj := heval _ hmem
    simpa [P, v, r, eval_polyOfCoeffs] using hj.symm
  have hinterp : P = Lagrange.interpolate Finset.univ v r :=
    Lagrange.eq_interpolate_of_eval_eq r hinj hdeg hagree
  rw [← hinterp]
  exact eval_zero_polyOfCoeffs s coeffs

end DecidableLagrange

end LagrangeProof

/-! ## 3. Support Characterization of `shareProb` and Tree Reconstruction Proof -/

section SupportHelpers

theorem support_sampleListM {α : Type} [SampleableType α] :
    ∀ (n : Nat) (xs : List α),
      xs ∈ support (sampleListM ($ᵗ α : ProbComp α) n) → xs.length = n
  | 0, xs, h => by
      simp only [sampleListM, support_pure, Set.mem_singleton_iff] at h
      subst h; rfl
  | n + 1, xs, h => by
      simp only [sampleListM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨_, _, tail, htail, rfl⟩ := h
      simp [support_sampleListM n tail htail]

theorem shamirEvaluationsAux_length {F : Type} [Field F] (s : F) (coeffs : List F) :
    ∀ (start count : Nat), (shamirEvaluationsAux s coeffs start count).length = count
  | _, 0 => rfl
  | start, count + 1 => by
      simp [shamirEvaluationsAux, shamirEvaluationsAux_length s coeffs (start + 1) count]

theorem shamirEvaluationsAux_getElem {F : Type} [Field F] (s : F) (coeffs : List F) :
    ∀ (start count idx : Nat) (h : idx < (shamirEvaluationsAux s coeffs start count).length),
      (shamirEvaluationsAux s coeffs start count)[idx]'h =
        evalCoeffs (s :: coeffs) (evalPoint (start + idx))
  | _, 0, _, h => by simp [shamirEvaluationsAux] at h
  | start, _ + 1, 0, _ => by simp [shamirEvaluationsAux]
  | start, count + 1, idx + 1, h => by
      simp only [shamirEvaluationsAux, List.getElem_cons_succ]
      have h' : idx < (shamirEvaluationsAux s coeffs (start + 1) count).length :=
        Nat.lt_of_succ_lt_succ h
      rw [shamirEvaluationsAux_getElem s coeffs (start + 1) count idx h']
      congr 2
      omega

section FieldSampleSupport

variable {F : Type} [Field F] [SampleableType F]

theorem support_splitAdditiveM_spec :
    ∀ (n : Nat) (s : F) (xs : List F),
      1 ≤ n → xs ∈ support (splitAdditiveM ($ᵗ F : ProbComp F) n s) →
      xs.length = n ∧ xs.sum = s
  | 0, _, _, hn, _ => by omega
  | 1, s, xs, _, h => by
      simp only [splitAdditiveM, support_pure, Set.mem_singleton_iff] at h
      subst h
      simp
  | n + 2, s, xs, _, h => by
      simp only [splitAdditiveM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨r, _, rest, hrest, rfl⟩ := h
      have ⟨hlen, hsum⟩ := support_splitAdditiveM_spec (n + 1) (s - r) rest (by omega) hrest
      exact ⟨by simp [hlen], by simp [hsum]⟩

mutual

/-- Every `tree ∈ support (shareProb mp s)` preserves `tree.skeleton = mp`. -/
theorem skeleton_of_mem_support_shareProb :
    ∀ (mp : MonotonePolicy) (s : F) (t : ShareTree F),
      t ∈ support (shareProb mp s) → t.skeleton = mp
  | .lit _, _, t, h => by
      simp only [shareProb, shareM, support_pure, Set.mem_singleton_iff] at h
      subst h; rfl
  | .all ps, s, t, h => by
      simp only [shareProb, shareM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨parts, hparts, children, hcs, rfl⟩ := h
      by_cases hne : ps = []
      · subst hne
        simp only [shareListZipM, support_pure, Set.mem_singleton_iff] at hcs
        subst hcs; rfl
      · have hp1 : 1 ≤ ps.length := by cases ps with | nil => contradiction | cons _ _ => simp
        have ⟨hlen, _⟩ := support_splitAdditiveM_spec ps.length s parts hp1 hparts
        have hskel := skeletonList_of_mem_support_shareListZip ps parts children hlen.symm hcs
        simp [ShareTree.skeleton, hskel]
  | .any ps, s, t, h => by
      simp only [shareProb, shareM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨children, hcs, rfl⟩ := h
      have hskel := skeletonList_of_mem_support_shareListRep ps s children hcs
      simp [ShareTree.skeleton, hskel]
  | .thresh _ ps, s, t, h => by
      simp only [shareProb, shareM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨coeffs, _, children, hcs, rfl⟩ := h
      have hlen : ps.length = (shamirEvaluations s coeffs ps.length).length := by
        simp [shamirEvaluations, shamirEvaluationsAux_length]
      have hskel := skeletonList_of_mem_support_shareListZip ps _ children hlen hcs
      simp [ShareTree.skeleton, hskel]

/-- Skeleton helper for `shareListZipM`. -/
theorem skeletonList_of_mem_support_shareListZip :
    ∀ (ps : List MonotonePolicy) (vs : List F) (cs : List (ShareTree F)),
      ps.length = vs.length →
      cs ∈ support (shareListZipM ($ᵗ F : ProbComp F) ps vs) →
      ShareTree.skeletonList cs = ps
  | [], _, cs, _, h => by
      simp only [shareListZipM, support_pure, Set.mem_singleton_iff] at h
      subst h; rfl
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, cs, hlen, h => by
      simp only [shareListZipM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨t, ht, ts, hts, rfl⟩ := h
      simp [ShareTree.skeletonList,
        skeleton_of_mem_support_shareProb p v t ht,
        skeletonList_of_mem_support_shareListZip ps vs ts (by simpa using hlen) hts]

/-- Skeleton helper for `shareListReplicateM`. -/
theorem skeletonList_of_mem_support_shareListRep :
    ∀ (ps : List MonotonePolicy) (s : F) (cs : List (ShareTree F)),
      cs ∈ support (shareListReplicateM ($ᵗ F : ProbComp F) ps s) →
      ShareTree.skeletonList cs = ps
  | [], _, cs, h => by
      simp only [shareListReplicateM, support_pure, Set.mem_singleton_iff] at h
      subst h; rfl
  | p :: ps, s, cs, h => by
      simp only [shareListReplicateM, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at h
      obtain ⟨t, ht, ts, hts, rfl⟩ := h
      simp [ShareTree.skeletonList,
        skeleton_of_mem_support_shareProb p s t ht,
        skeletonList_of_mem_support_shareListRep ps s ts hts]

end

end FieldSampleSupport

end SupportHelpers

section TreeCorrectness

variable {F : Type} [Field F] [DecidableEq F] [SampleableType F]

omit [SampleableType F] in
/-- Properties of `collectIndexedShares` when child reconstructions match Shamir evaluations. -/
private theorem collectIndexedShares_spec (auth : SignedLit → Bool) (s : F) (coeffs : List F)
    {W : Nat} (hW : ∀ m : Nat, 1 ≤ m → m ≤ W → (m : F) ≠ 0) :
    ∀ (ps : List MonotonePolicy) (cs : List (ShareTree F)) (idx : Nat),
      ps.length = cs.length →
      idx + cs.length ≤ W →
      (∀ i (hp : i < ps.length) (hc : i < cs.length),
        (∀ y, reconstructTree ((cs[i]'hc).mask auth) = some y →
          y = evalCoeffs (s :: coeffs) (evalPoint (idx + i))) ∧
        ((ps[i]'hp).satisfiedB auth = true →
          reconstructTree ((cs[i]'hc).mask auth) =
            some (evalCoeffs (s :: coeffs) (evalPoint (idx + i))))) →
      let pts := collectIndexedShares idx (ShareTree.maskList auth cs)
      MonotonePolicy.countSatisfied auth ps ≤ pts.length ∧
      (∀ p ∈ pts, p.2 = evalCoeffs (s :: coeffs) p.1) ∧
      (∀ p ∈ pts, ∃ j : Nat, idx ≤ j ∧ j < idx + cs.length ∧ p.1 = evalPoint j) ∧
      (pts.map Prod.fst).Nodup
  | [], [], _, _, _, _ => by
      simp [collectIndexedShares, ShareTree.maskList, MonotonePolicy.countSatisfied]
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | p :: ps, c :: cs, idx, hlen, hbound, hchildren => by
      have ⟨hHeadSound, hHeadComp⟩ := hchildren 0 (by simp) (by simp)
      have ⟨ihCnt, ihEval, ihRange, ihNodup⟩ :=
        collectIndexedShares_spec auth s coeffs hW ps cs (idx + 1)
          (by simpa using hlen)
          (by simp only [List.length_cons] at hbound; omega)
          (fun i hp hc ↦ by
            have h := hchildren (i + 1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ hc)
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using h)
      simp only [ShareTree.maskList, collectIndexedShares]
      cases hrec : reconstructTree (c.mask auth) with
      | none =>
          have hpUnsat : p.satisfiedB auth = false := by
            cases hpB : p.satisfiedB auth with
            | false => rfl
            | true =>
                have hsome := hHeadComp hpB
                dsimp only [List.getElem_cons_zero] at hsome
                rw [hrec] at hsome
                nomatch hsome
          refine ⟨?_, ihEval, ?_, ihNodup⟩
          · simp only [MonotonePolicy.countSatisfied, hpUnsat, Bool.false_eq_true,
              ↓reduceIte, Nat.zero_add]
            exact ihCnt
          · intro pt hpt
            obtain ⟨j, hj1, hj2, hjp⟩ := ihRange pt hpt
            exact ⟨j, by omega, by simp only [List.length_cons]; omega, hjp⟩
      | some y =>
          have hy : y = evalCoeffs (s :: coeffs) (evalPoint idx) := by
            simpa using hHeadSound y hrec
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [MonotonePolicy.countSatisfied, List.length_cons]
            split_ifs <;> omega
          · intro pt hpt
            rcases List.mem_cons.mp hpt with rfl | htail
            · exact hy
            · exact ihEval pt htail
          · intro pt hpt
            rcases List.mem_cons.mp hpt with rfl | htail
            · exact ⟨idx, Nat.le_refl idx, by simp, rfl⟩
            · obtain ⟨j, hj1, hj2, hjp⟩ := ihRange pt htail
              exact ⟨j, by omega, by simp only [List.length_cons]; omega, hjp⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ihNodup⟩
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨pt, hpt, hfst⟩ := hmem
            obtain ⟨j, hj1, hj2, hjp⟩ := ihRange pt hpt
            have heqPt : (evalPoint j : F) = evalPoint idx := hjp.symm.trans hfst
            have hij := evalPoint_injOn hW
              (by simp only [List.length_cons] at hbound; omega)
              (by simp only [List.length_cons] at hbound; omega)
              heqPt
            omega

mutual

/-- **Soundness and Completeness of Hierarchical Secret Sharing**:
For every well-formed `mp`, `s : F`, `auth`, and `tree ∈ support (shareProb mp s)`:
1. `reconstructTree (tree.mask auth) = some v → v = s`;
2. `mp.satisfiedB auth = true → reconstructTree (tree.mask auth) = some s`. -/
theorem reconstructTree_mask_spec (auth : SignedLit → Bool) {W : Nat}
    (hW : ∀ m : Nat, 1 ≤ m → m ≤ W → (m : F) ≠ 0) :
    ∀ (mp : MonotonePolicy) (s : F) (t : ShareTree F),
      mp.wellFormedB = true →
      mp.maxThreshWidth ≤ W →
      t ∈ support (shareProb mp s) →
      (∀ v, reconstructTree (t.mask auth) = some v → v = s) ∧
      (mp.satisfiedB auth = true → reconstructTree (t.mask auth) = some s)
  | .lit _, s, t, _, _, ht => by
      simp only [shareProb, shareM, support_pure, Set.mem_singleton_iff] at ht
      subst ht
      simp only [ShareTree.mask, reconstructTree, MonotonePolicy.satisfiedB]
      constructor
      · intro v hv
        split_ifs at hv with ha
        simp only [Option.some.injEq] at hv
        exact hv.symm
      · intro ha
        simp [ha]
  | .all ps, s, t, hw, hmax, ht => by
      simp only [MonotonePolicy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      simp only [MonotonePolicy.maxThreshWidth] at hmax
      simp only [shareProb, shareM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
      obtain ⟨parts, hparts, cs, hcs, rfl⟩ := ht
      have hp1 : 1 ≤ ps.length := by
        cases ps with | nil => simp at hw | cons _ _ => simp
      have ⟨hlenParts, hsumParts⟩ := support_splitAdditiveM_spec ps.length s parts hp1 hparts
      have ⟨hlenCs, hsumSound, hsumComp⟩ :=
        reconstructSum_zip_spec auth hW ps parts cs hw.2 hmax hlenParts.symm hcs
      have hneMask : (ShareTree.maskList auth cs).isEmpty = false := by
        have hmlen := (ShareTree.maskList_length auth cs).trans hlenCs
        cases hm : ShareTree.maskList auth cs with
        | nil =>
            rw [hm] at hmlen
            simp only [List.length_nil] at hmlen
            omega
        | cons _ _ => rfl
      simp only [ShareTree.mask, reconstructTree, hneMask, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro v hv
        rw [← hsumParts]
        exact hsumSound v hv
      · intro hsat
        simp only [MonotonePolicy.satisfiedB, Bool.and_eq_true, decide_eq_true_eq] at hsat
        rw [← hsumParts]
        exact hsumComp hsat.2
  | .any ps, s, t, hw, hmax, ht => by
      simp only [MonotonePolicy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      simp only [MonotonePolicy.maxThreshWidth] at hmax
      simp only [shareProb, shareM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
      obtain ⟨cs, hcs, rfl⟩ := ht
      simp only [ShareTree.mask, reconstructTree, MonotonePolicy.satisfiedB, decide_eq_true_eq]
      exact reconstructAny_rep_spec auth hW ps s cs hw.2 hmax hcs
  | .thresh k ps, s, t, hw, hmax, ht => by
      simp only [MonotonePolicy.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨hk1, hkn⟩, hlist⟩ := hw
      simp only [MonotonePolicy.maxThreshWidth, max_le_iff] at hmax
      simp only [shareProb, shareM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht
      obtain ⟨coeffs, hcoeffs, cs, hcs, rfl⟩ := ht
      have hclen := support_sampleListM (k - 1) coeffs hcoeffs
      let evals := shamirEvaluations s coeffs ps.length
      have hevLen : ps.length = evals.length := by
        simp [evals, shamirEvaluations, shamirEvaluationsAux_length]
      have ⟨hcsLen, hptwise⟩ :=
        reconstructZip_indexed_spec auth hW ps evals cs hlist hmax.2 hevLen hcs
      have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
      have hchildren : ∀ i (hp : i < ps.length) (hc : i < cs.length),
          (∀ y, reconstructTree ((cs[i]'hc).mask auth) = some y →
            y = evalCoeffs (s :: coeffs) (evalPoint (0 + i))) ∧
          ((ps[i]'hp).satisfiedB auth = true →
            reconstructTree ((cs[i]'hc).mask auth) =
              some (evalCoeffs (s :: coeffs) (evalPoint (0 + i)))) := by
        intro i hp hc
        have hev : i < evals.length := hevLen ▸ hp
        have hval : evals[i]'hev = evalCoeffs (s :: coeffs) (evalPoint (0 + i)) :=
          shamirEvaluationsAux_getElem s coeffs 0 ps.length i hev
        rw [← hval]
        exact hptwise i hp hev hc
      have ⟨hptsCnt, hptsEval, _, hptsNodup⟩ :=
        collectIndexedShares_spec auth s coeffs hW ps cs 0 hcsLen.symm
          (by omega) hchildren
      simp only [ShareTree.mask, reconstructTree, hk0, Bool.false_eq_true, ↓reduceIte]
      set pts := collectIndexedShares 0 (ShareTree.maskList auth cs)
      constructor
      · intro v hv
        split_ifs at hv with hlt
        simp only [Option.some.injEq] at hv
        have htakeLen : (pts.take k).length = k := List.length_take_of_le (by omega)
        have htakeNodup : ((pts.take k).map Prod.fst).Nodup := by
          rw [List.map_take]
          exact hptsNodup.sublist (List.take_sublist k _)
        have htakeEval : ∀ p ∈ pts.take k, p.2 = evalCoeffs (s :: coeffs) p.1 :=
          fun p hp ↦ hptsEval p (List.mem_of_mem_take hp)
        rw [← hv]
        exact lagrangeAtZero_eq_secret hk1 hclen htakeLen htakeNodup htakeEval
      · intro hsat
        simp only [MonotonePolicy.satisfiedB, Bool.and_eq_true, decide_eq_true_eq] at hsat
        have hge : ¬ pts.length < k := by omega
        simp only [hge, ↓reduceIte, Option.some.injEq]
        have htakeLen : (pts.take k).length = k := List.length_take_of_le (by omega)
        have htakeNodup : ((pts.take k).map Prod.fst).Nodup := by
          rw [List.map_take]
          exact hptsNodup.sublist (List.take_sublist k _)
        have htakeEval : ∀ p ∈ pts.take k, p.2 = evalCoeffs (s :: coeffs) p.1 :=
          fun p hp ↦ hptsEval p (List.mem_of_mem_take hp)
        exact lagrangeAtZero_eq_secret hk1 hclen htakeLen htakeNodup htakeEval

/-- Helper for additive sums across `shareListZipM`. -/
theorem reconstructSum_zip_spec (auth : SignedLit → Bool) {W : Nat}
    (hW : ∀ m : Nat, 1 ≤ m → m ≤ W → (m : F) ≠ 0) :
    ∀ (ps : List MonotonePolicy) (vs : List F) (cs : List (ShareTree F)),
      MonotonePolicy.wellFormedListB ps = true →
      MonotonePolicy.maxThreshWidthList ps ≤ W →
      ps.length = vs.length →
      cs ∈ support (shareListZipM ($ᵗ F : ProbComp F) ps vs) →
      cs.length = ps.length ∧
      (∀ v, reconstructSum (ShareTree.maskList auth cs) = some v → v = vs.sum) ∧
      (MonotonePolicy.countSatisfied auth ps ≥ ps.length →
        reconstructSum (ShareTree.maskList auth cs) = some vs.sum)
  | [], [], cs, _, _, _, hcs => by
      simp only [shareListZipM, support_pure, Set.mem_singleton_iff] at hcs
      subst hcs
      simp [ShareTree.maskList, reconstructSum]
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, cs, hw, hmax, hlen, hcs => by
      simp only [MonotonePolicy.wellFormedListB, Bool.and_eq_true] at hw
      simp only [MonotonePolicy.maxThreshWidthList, max_le_iff] at hmax
      simp only [shareListZipM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hcs
      obtain ⟨t, ht, ts, hts, rfl⟩ := hcs
      have ⟨htSound, htComp⟩ := reconstructTree_mask_spec auth hW p v t hw.1 hmax.1 ht
      have ⟨htsLen, htsSound, htsComp⟩ :=
        reconstructSum_zip_spec auth hW ps vs ts hw.2 hmax.2 (by simpa using hlen) hts
      refine ⟨by simp [htsLen], ?_, ?_⟩
      · intro out hout
        simp only [ShareTree.maskList, reconstructSum, Option.bind_eq_bind] at hout
        cases h1 : reconstructTree (t.mask auth) with
        | none => simp [h1] at hout
        | some v1 =>
            rw [h1, Option.bind_some] at hout
            cases h2 : reconstructSum (ShareTree.maskList auth ts) with
            | none => simp [h2] at hout
            | some v2 =>
                rw [h2, Option.bind_some, Option.some.injEq] at hout
                subst hout
                simp [htSound v1 h1, htsSound v2 h2]
      · intro hcnt
        have hle := MonotonePolicy.countSatisfied_le_length auth ps
        simp only [MonotonePolicy.countSatisfied, List.length_cons] at hcnt
        have hpSat : p.satisfiedB auth = true := by
          by_contra hnp; simp [hnp] at hcnt; omega
        have hpsCnt : MonotonePolicy.countSatisfied auth ps ≥ ps.length := by
          simp [hpSat] at hcnt; omega
        simp [ShareTree.maskList, reconstructSum, htComp hpSat, htsComp hpsCnt]

/-- Helper for replication across `shareListReplicateM`. -/
theorem reconstructAny_rep_spec (auth : SignedLit → Bool) {W : Nat}
    (hW : ∀ m : Nat, 1 ≤ m → m ≤ W → (m : F) ≠ 0) :
    ∀ (ps : List MonotonePolicy) (s : F) (cs : List (ShareTree F)),
      MonotonePolicy.wellFormedListB ps = true →
      MonotonePolicy.maxThreshWidthList ps ≤ W →
      cs ∈ support (shareListReplicateM ($ᵗ F : ProbComp F) ps s) →
      (∀ v, reconstructAny (ShareTree.maskList auth cs) = some v → v = s) ∧
      (MonotonePolicy.countSatisfied auth ps ≥ 1 →
        reconstructAny (ShareTree.maskList auth cs) = some s)
  | [], _, cs, _, _, hcs => by
      simp only [shareListReplicateM, support_pure, Set.mem_singleton_iff] at hcs
      subst hcs
      simp [ShareTree.maskList, reconstructAny, MonotonePolicy.countSatisfied]
  | p :: ps, s, cs, hw, hmax, hcs => by
      simp only [MonotonePolicy.wellFormedListB, Bool.and_eq_true] at hw
      simp only [MonotonePolicy.maxThreshWidthList, max_le_iff] at hmax
      simp only [shareListReplicateM, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hcs
      obtain ⟨t, ht, ts, hts, rfl⟩ := hcs
      have ⟨htSound, htComp⟩ := reconstructTree_mask_spec auth hW p s t hw.1 hmax.1 ht
      have ⟨htsSound, htsComp⟩ := reconstructAny_rep_spec auth hW ps s ts hw.2 hmax.2 hts
      simp only [ShareTree.maskList, reconstructAny]
      constructor
      · intro out hout
        cases h1 : reconstructTree (t.mask auth) with
        | some v1 =>
            rw [h1] at hout
            simp only [Option.some.injEq] at hout
            exact hout.symm.trans (htSound v1 h1)
        | none =>
            rw [h1] at hout
            exact htsSound out hout
      · intro hcnt
        cases h1 : reconstructTree (t.mask auth) with
        | some v1 =>
            exact congrArg some (htSound v1 h1)
        | none =>
            have hpUnsat : p.satisfiedB auth = false := by
              cases hpB : p.satisfiedB auth with
              | false => rfl
              | true =>
                  have hs := htComp hpB
                  rw [h1] at hs; nomatch hs
            simp only [MonotonePolicy.countSatisfied, hpUnsat, Bool.false_eq_true,
              ↓reduceIte, Nat.zero_add] at hcnt
            exact htsComp hcnt

/-- Pointwise soundness/completeness helper for `shareListZipM` in threshold nodes. -/
theorem reconstructZip_indexed_spec (auth : SignedLit → Bool) {W : Nat}
    (hW : ∀ m : Nat, 1 ≤ m → m ≤ W → (m : F) ≠ 0) :
    ∀ (ps : List MonotonePolicy) (vs : List F) (cs : List (ShareTree F)),
      MonotonePolicy.wellFormedListB ps = true →
      MonotonePolicy.maxThreshWidthList ps ≤ W →
      ps.length = vs.length →
      cs ∈ support (shareListZipM ($ᵗ F : ProbComp F) ps vs) →
      cs.length = ps.length ∧
      ∀ i (hp : i < ps.length) (hv : i < vs.length) (hc : i < cs.length),
        (∀ y, reconstructTree ((cs[i]'hc).mask auth) = some y → y = vs[i]'hv) ∧
        ((ps[i]'hp).satisfiedB auth = true →
          reconstructTree ((cs[i]'hc).mask auth) = some (vs[i]'hv))
  | [], _, cs, _, _, _, hcs => by
      simp only [shareListZipM, support_pure, Set.mem_singleton_iff] at hcs
      subst hcs
      exact ⟨rfl, fun _ hp _ _ ↦ by nomatch hp⟩
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, cs, hw, hmax, hlen, hcs => by
      simp only [MonotonePolicy.wellFormedListB, Bool.and_eq_true] at hw
      simp only [MonotonePolicy.maxThreshWidthList, max_le_iff] at hmax
      simp only [shareListZipM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hcs
      obtain ⟨t, ht, ts, hts, rfl⟩ := hcs
      have hhead := reconstructTree_mask_spec auth hW p v t hw.1 hmax.1 ht
      have ⟨htsLen, htail⟩ :=
        reconstructZip_indexed_spec auth hW ps vs ts hw.2 hmax.2 (by simpa using hlen) hts
      refine ⟨by simp [htsLen], fun i hp hv hc ↦ ?_⟩
      cases i with
      | zero => exact hhead
      | succ j =>
          exact htail j (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hv)
            (Nat.lt_of_succ_lt_succ hc)

end

/-- **Headline Secret-Sharing Completeness Theorem**: On any well-formed `mp` and valid Shamir
field `F`, if `mp.satisfiedB auth = true`, every `tree ∈ support (shareProb mp s)` deterministically
reconstructs `some s`. -/
theorem reconstruct_share_eq_some {mp : MonotonePolicy} {auth : SignedLit → Bool}
    (hw : mp.WellFormed) (hF : ValidFieldFor F mp) (hsat : mp.satisfiedB auth = true)
    (s : F) {t : ShareTree F} (ht : t ∈ support (shareProb mp s)) :
    reconstructTree (t.mask auth) = some s :=
  (reconstructTree_mask_spec auth hF mp s t hw (Nat.le_refl _) ht).2 hsat

end TreeCorrectness

end SecretSharing

end VeriDisclose
