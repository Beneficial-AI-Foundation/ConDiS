/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.ByContra
public import ConDiS.Policy.Semantics

/-!
# Epistemic Policy Monotonicity and NNF Semantic Equivalence Proofs

Proves the three core meta-theorems of the policy layer:
1. **Structural Well-Formedness (`wellFormed_toNNF`)**: `Policy.toNNFPos` and `Policy.toNNFNeg`
   map every well-formed `Policy` to a well-formed `MonotonePolicy`.
2. **Epistemic Monotonicity (`eval3_monotone`, `satisfiedB_mono`)**: Extending a consistent set
   of signed oracle attestations only refines `.unknown` into `.true` or `.false` and never
   flips a settled `.true` or `.false` truth value.
3. **Three-Valued NNF Equivalence (`satisfied_toNNF_iff`)**: For every consistent set of signed
   literals `E` and every well-formed `p : Policy`,
   `p.toNNF.satisfied E = true ↔ p.eval3 (envOf E) = .true`.
-/

@[expose] public section

namespace ConDiS

/-! ## Basic Helper Lemmas on `TriVal` and `Consistent` -/

@[simp]
theorem TriVal.not_not (v : TriVal) : v.not.not = v := by
  cases v <;> rfl

@[simp]
theorem TriVal.not_eq_true_iff (v : TriVal) : v.not = .true ↔ v = .false := by
  cases v <;> simp [TriVal.not]

@[simp]
theorem TriVal.not_eq_false_iff (v : TriVal) : v.not = .false ↔ v = .true := by
  cases v <;> simp [TriVal.not]

/-- Total count of `.true` and `.false` entries in any `List TriVal` is at most its length. -/
theorem TriVal.countVal_true_add_false_le :
    ∀ vs : List TriVal, TriVal.countVal .true vs + TriVal.countVal .false vs ≤ vs.length
  | [] => by simp [TriVal.countVal]
  | v :: vs => by
      have ih := TriVal.countVal_true_add_false_le vs
      cases v <;> simp [TriVal.countVal] <;> omega

/-- `isConsistentB E = true` implies propositional `Consistent E`. -/
theorem consistent_of_isConsistentB {E : List SignedLit} (h : isConsistentB E = true) :
    Consistent E := by
  intro a ⟨ht, hf⟩
  unfold isConsistentB at h
  rw [List.all_eq_true] at h
  have h1 := h { atom := a, expected := Bool.true } ht
  have hcf : E.contains { atom := a, expected := Bool.false } = Bool.true :=
    List.contains_iff_mem.mpr hf
  change (!E.contains { atom := a, expected := Bool.false }) = Bool.true at h1
  rw [hcf] at h1
  nomatch h1

/-- `envOf E a = .true` iff `(a, true)` is contained in `E`. -/
theorem envOf_eq_true_iff {E : List SignedLit} (a : EventAtom) :
    envOf E a = .true ↔ E.contains { atom := a, expected := Bool.true } = Bool.true := by
  unfold envOf
  split_ifs with ht hf <;> simp_all

/-- Under `Consistent E`, `envOf E a = .false` iff `(a, false)` is contained in `E`. -/
theorem envOf_eq_false_iff {E : List SignedLit} (hcons : Consistent E) (a : EventAtom) :
    envOf E a = .false ↔ E.contains { atom := a, expected := Bool.false } = Bool.true := by
  unfold envOf
  cases ht : E.contains { atom := a, expected := Bool.true } <;>
    cases hf : E.contains { atom := a, expected := Bool.false }
  · simp
  · simp
  · simp
  · exfalso
    exact hcons a ⟨List.contains_iff_mem.mp ht, List.contains_iff_mem.mp hf⟩

/-! ## Length and Structural Well-Formedness of `toNNF` -/

theorem Policy.eval3List_length (env : EventAtom → TriVal) :
    ∀ ps : List Policy, (Policy.eval3List env ps).length = ps.length
  | [] => rfl
  | _ :: ps => by simp [Policy.eval3List, Policy.eval3List_length env ps]

theorem Policy.toNNFPosList_length :
    ∀ ps : List Policy, (Policy.toNNFPosList ps).length = ps.length
  | [] => rfl
  | _ :: ps => by simp [Policy.toNNFPosList, Policy.toNNFPosList_length ps]

theorem Policy.toNNFNegList_length :
    ∀ ps : List Policy, (Policy.toNNFNegList ps).length = ps.length
  | [] => rfl
  | _ :: ps => by simp [Policy.toNNFNegList, Policy.toNNFNegList_length ps]

private theorem nonEmpty_of_length_eq {α β : Type} {xs : List α} {ys : List β}
    (hne : xs.isEmpty = false) (hlen : ys.length = xs.length) :
    ys.isEmpty = false := by
  cases ys with
  | nil =>
      cases xs with
      | nil => exact hne
      | cons _ _ => simp at hlen
  | cons _ _ => rfl

theorem MonotonePolicy.shiftAfterList_length (d : Nat) :
    ∀ ps : List MonotonePolicy, (MonotonePolicy.shiftAfterList d ps).length = ps.length
  | [] => rfl
  | _ :: ps => by simp [MonotonePolicy.shiftAfterList, MonotonePolicy.shiftAfterList_length d ps]

mutual

/-- `shiftAfter` preserves `MonotonePolicy.wellFormedB`. -/
theorem MonotonePolicy.wellFormedB_shiftAfter (d : Nat) :
    ∀ mp : MonotonePolicy, mp.wellFormedB = true → (mp.shiftAfter d).wellFormedB = true
  | .lit _, _ => rfl
  | .all ps, hw => by
      simp only [MonotonePolicy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      have hne := nonEmpty_of_length_eq hw.1 (MonotonePolicy.shiftAfterList_length d ps)
      simp [MonotonePolicy.shiftAfter, MonotonePolicy.wellFormedB, hne,
        MonotonePolicy.wellFormedListB_shiftAfter d ps hw.2]
  | .any ps, hw => by
      simp only [MonotonePolicy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      have hne := nonEmpty_of_length_eq hw.1 (MonotonePolicy.shiftAfterList_length d ps)
      simp [MonotonePolicy.shiftAfter, MonotonePolicy.wellFormedB, hne,
        MonotonePolicy.wellFormedListB_shiftAfter d ps hw.2]
  | .thresh k ps, hw => by
      simp only [MonotonePolicy.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw
      have hlen := MonotonePolicy.shiftAfterList_length d ps
      simp [MonotonePolicy.shiftAfter, MonotonePolicy.wellFormedB, hlen, hw.1,
        MonotonePolicy.wellFormedListB_shiftAfter d ps hw.2]

/-- List helper for `MonotonePolicy.wellFormedB_shiftAfter`. -/
theorem MonotonePolicy.wellFormedListB_shiftAfter (d : Nat) :
    ∀ ps : List MonotonePolicy, MonotonePolicy.wellFormedListB ps = true →
      MonotonePolicy.wellFormedListB (MonotonePolicy.shiftAfterList d ps) = true
  | [], _ => rfl
  | p :: ps, hw => by
      simp only [MonotonePolicy.wellFormedListB, Bool.and_eq_true] at hw
      simp [MonotonePolicy.shiftAfterList, MonotonePolicy.wellFormedListB,
        MonotonePolicy.wellFormedB_shiftAfter d p hw.1,
        MonotonePolicy.wellFormedListB_shiftAfter d ps hw.2]

end

mutual

/-- Both `toNNFPos` and `toNNFNeg` preserve structural well-formedness. -/
theorem Policy.wellFormedB_toNNF :
    ∀ p : Policy, p.wellFormedB = true →
      p.toNNFPos.wellFormedB = true ∧ p.toNNFNeg.wellFormedB = true
  | .atom _, _ => by simp [Policy.toNNFPos, Policy.toNNFNeg, MonotonePolicy.wellFormedB]
  | .not p, hw => by
      simp only [Policy.wellFormedB] at hw
      have ⟨hp, hn⟩ := Policy.wellFormedB_toNNF p hw
      exact ⟨hn, hp⟩
  | .after d p, hw => by
      simp only [Policy.wellFormedB] at hw
      have ⟨hp, hn⟩ := Policy.wellFormedB_toNNF p hw
      exact ⟨MonotonePolicy.wellFormedB_shiftAfter d p.toNNFPos hp,
        MonotonePolicy.wellFormedB_shiftAfter d p.toNNFNeg hn⟩
  | .and ps, hw => by
      simp only [Policy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      have ⟨hlPos, hlNeg⟩ := Policy.wellFormedListB_toNNF ps hw.2
      have hnePos := nonEmpty_of_length_eq hw.1 (Policy.toNNFPosList_length ps)
      have hneNeg := nonEmpty_of_length_eq hw.1 (Policy.toNNFNegList_length ps)
      simp [Policy.toNNFPos, Policy.toNNFNeg, MonotonePolicy.wellFormedB,
        hnePos, hneNeg, hlPos, hlNeg]
  | .or ps, hw => by
      simp only [Policy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      have ⟨hlPos, hlNeg⟩ := Policy.wellFormedListB_toNNF ps hw.2
      have hnePos := nonEmpty_of_length_eq hw.1 (Policy.toNNFPosList_length ps)
      have hneNeg := nonEmpty_of_length_eq hw.1 (Policy.toNNFNegList_length ps)
      simp [Policy.toNNFPos, Policy.toNNFNeg, MonotonePolicy.wellFormedB,
        hnePos, hneNeg, hlPos, hlNeg]
  | .threshold k ps, hw => by
      simp only [Policy.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨hk1, hkn⟩, hlist⟩ := hw
      have ⟨hlPos, hlNeg⟩ := Policy.wellFormedListB_toNNF ps hlist
      have hlenPos := Policy.toNNFPosList_length ps
      have hlenNeg := Policy.toNNFNegList_length ps
      constructor
      · simp only [Policy.toNNFPos, MonotonePolicy.wellFormedB, hlenPos, hlPos,
          Bool.and_true, decide_eq_true_eq]
        exact ⟨hk1, hkn⟩
      · simp only [Policy.toNNFNeg, MonotonePolicy.wellFormedB, hlenNeg, hlNeg,
          Bool.and_true, decide_eq_true_eq]
        omega

/-- List helper for `Policy.wellFormedB_toNNF`. -/
theorem Policy.wellFormedListB_toNNF :
    ∀ ps : List Policy, Policy.wellFormedListB ps = true →
      MonotonePolicy.wellFormedListB (Policy.toNNFPosList ps) = true ∧
        MonotonePolicy.wellFormedListB (Policy.toNNFNegList ps) = true
  | [], _ => by
      simp [Policy.toNNFPosList, Policy.toNNFNegList, MonotonePolicy.wellFormedListB]
  | p :: ps, hw => by
      simp only [Policy.wellFormedListB, Bool.and_eq_true] at hw
      have ⟨hp1, hp2⟩ := Policy.wellFormedB_toNNF p hw.1
      have ⟨hl1, hl2⟩ := Policy.wellFormedListB_toNNF ps hw.2
      simp [Policy.toNNFPosList, Policy.toNNFNegList, MonotonePolicy.wellFormedListB,
        hp1, hp2, hl1, hl2]

end

/-- `Policy.toNNF` preserves `WellFormed`. -/
theorem Policy.wellFormed_toNNF {p : Policy} (hw : p.WellFormed) : p.toNNF.WellFormed :=
  (Policy.wellFormedB_toNNF p hw).1

/-! ## Monotonicity of `MonotonePolicy.satisfiedB` and `Policy.eval3` -/

mutual

/-- Monotonicity of `MonotonePolicy.satisfiedB`: enlarging the authorized literal set preserves
satisfaction. -/
theorem MonotonePolicy.satisfiedB_mono {auth₁ auth₂ : SignedLit → Bool}
    (hmono : ∀ l, auth₁ l = true → auth₂ l = true) :
    ∀ mp : MonotonePolicy, mp.satisfiedB auth₁ = true → mp.satisfiedB auth₂ = true
  | .lit l, h => hmono l h
  | .all ps, h => by
      simp only [MonotonePolicy.satisfiedB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      have hle := MonotonePolicy.countSatisfied_mono hmono ps
      exact ⟨h.1, by omega⟩
  | .any ps, h => by
      simp only [MonotonePolicy.satisfiedB, decide_eq_true_eq] at h ⊢
      have hle := MonotonePolicy.countSatisfied_mono hmono ps
      omega
  | .thresh k ps, h => by
      simp only [MonotonePolicy.satisfiedB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      have hle := MonotonePolicy.countSatisfied_mono hmono ps
      exact ⟨h.1, by omega⟩

/-- Helper monotonicity bound on `countSatisfied`. -/
theorem MonotonePolicy.countSatisfied_mono {auth₁ auth₂ : SignedLit → Bool}
    (hmono : ∀ l, auth₁ l = true → auth₂ l = true) :
    ∀ ps : List MonotonePolicy,
      MonotonePolicy.countSatisfied auth₁ ps ≤ MonotonePolicy.countSatisfied auth₂ ps
  | [] => Nat.le_refl 0
  | p :: ps => by
      have ih := MonotonePolicy.countSatisfied_mono hmono ps
      simp only [MonotonePolicy.countSatisfied]
      by_cases hp : p.satisfiedB auth₁ = true
      · have hp2 := MonotonePolicy.satisfiedB_mono hmono p hp
        simp [hp, hp2]
        omega
      · simp [hp]
        omega

end

/-- `countSatisfied` never exceeds the length of the list. -/
theorem MonotonePolicy.countSatisfied_le_length (auth : SignedLit → Bool) :
    ∀ ps : List MonotonePolicy, MonotonePolicy.countSatisfied auth ps ≤ ps.length
  | [] => Nat.le_refl 0
  | p :: ps => by
      have ih := MonotonePolicy.countSatisfied_le_length auth ps
      simp only [MonotonePolicy.countSatisfied, List.length_cons]
      split_ifs <;> omega

/-- Epistemic information order on valuations: `env₁` is refined by `env₂` when every atom is
either `.unknown` in `env₁` or unchanged in `env₂`. -/
def EnvRefines (env₁ env₂ : EventAtom → TriVal) : Prop :=
  ∀ a : EventAtom, (env₁ a).leInfo (env₂ a) = Bool.true

private theorem countVal_mono_of_leInfo :
    ∀ (vs₁ vs₂ : List TriVal),
      vs₁.length = vs₂.length →
      (∀ i (h₁ : i < vs₁.length) (h₂ : i < vs₂.length),
        (vs₁[i]'h₁).leInfo (vs₂[i]'h₂) = Bool.true) →
      TriVal.countVal .true vs₁ ≤ TriVal.countVal .true vs₂ ∧
        TriVal.countVal .false vs₁ ≤ TriVal.countVal .false vs₂
  | [], [], _, _ => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | v₁ :: vs₁, v₂ :: vs₂, hlen, hpt => by
      have hhead : v₁.leInfo v₂ = Bool.true := hpt 0 (by simp) (by simp)
      have ⟨ihT, ihF⟩ := countVal_mono_of_leInfo vs₁ vs₂ (by simpa using hlen) (fun i h₁ h₂ ↦
        hpt (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂))
      cases v₁ <;> cases v₂ <;> simp [TriVal.leInfo] at hhead <;>
        simp [TriVal.countVal] <;> omega

mutual

/-- Epistemic monotonicity of Kleene three-valued evaluation: refining `.unknown` atoms in `env₁`
to concrete truth values in `env₂` preserves all settled `.true` and `.false` evaluations. -/
-- ANCHOR: eval3_monotone
theorem Policy.eval3_monotone :
    ∀ (p : Policy) {env₁ env₂ : EventAtom → TriVal},
      EnvRefines env₁ env₂ → (p.eval3 env₁).leInfo (p.eval3 env₂) = Bool.true
-- ANCHOR_END: eval3_monotone
  | .atom a, _, _, href => href a
  | .not p, _, _, href => by
      have ih := Policy.eval3_monotone p href
      simp only [Policy.eval3]
      cases h1 : p.eval3 _ <;> cases h2 : p.eval3 _ <;>
        simp [h1, h2, TriVal.leInfo, TriVal.not] at ih ⊢
  | .after d p, _, _, href =>
      Policy.eval3_monotone p (fun a ↦ href (.after a d))
  | .and ps, env₁, env₂, href => by
      have ⟨hhl, hpt⟩ := Policy.eval3List_monotone ps href
      have ⟨hcT, hcF⟩ := countVal_mono_of_leInfo _ _ hhl hpt
      have hsum := TriVal.countVal_true_add_false_le (Policy.eval3List env₂ ps)
      have hlen2 := Policy.eval3List_length env₂ ps
      simp only [Policy.eval3]
      split_ifs <;> first | rfl | omega
  | .or ps, env₁, env₂, href => by
      have ⟨hhl, hpt⟩ := Policy.eval3List_monotone ps href
      have ⟨hcT, hcF⟩ := countVal_mono_of_leInfo _ _ hhl hpt
      have hsum := TriVal.countVal_true_add_false_le (Policy.eval3List env₂ ps)
      have hlen2 := Policy.eval3List_length env₂ ps
      simp only [Policy.eval3]
      split_ifs <;> first | rfl | omega
  | .threshold k ps, env₁, env₂, href => by
      have ⟨hhl, hpt⟩ := Policy.eval3List_monotone ps href
      have ⟨hcT, hcF⟩ := countVal_mono_of_leInfo _ _ hhl hpt
      have hsum := TriVal.countVal_true_add_false_le (Policy.eval3List env₂ ps)
      have hlen2 := Policy.eval3List_length env₂ ps
      simp only [Policy.eval3]
      split_ifs <;> first | rfl | omega

/-- Pointwise information-order lemma across `eval3List`. -/
theorem Policy.eval3List_monotone :
    ∀ (ps : List Policy) {env₁ env₂ : EventAtom → TriVal},
      EnvRefines env₁ env₂ →
      (Policy.eval3List env₁ ps).length = (Policy.eval3List env₂ ps).length ∧
      ∀ i (h₁ : i < (Policy.eval3List env₁ ps).length)
          (h₂ : i < (Policy.eval3List env₂ ps).length),
        ((Policy.eval3List env₁ ps)[i]'h₁).leInfo
          ((Policy.eval3List env₂ ps)[i]'h₂) = Bool.true
  | [], _, _, _ => ⟨rfl, fun _ h₁ _ ↦ by nomatch h₁⟩
  | p :: ps, _, _, href => by
      have hp := Policy.eval3_monotone p href
      have ⟨hlen, htail⟩ := Policy.eval3List_monotone ps href
      refine ⟨by simp [Policy.eval3List, hlen], fun i h₁ h₂ ↦ ?_⟩
      cases i with
      | zero => exact hp
      | succ j =>
          exact htail j (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

end

/-! ## Exact Equivalence Between Kleene Three-Valued `eval3` and `toNNF` Satisfaction -/

mutual

/-- `shiftAfter d` commutes with `satisfiedB` by pre-composing `auth` with `.after _ d`. -/
-- ANCHOR: satisfiedB_shiftAfter
theorem MonotonePolicy.satisfiedB_shiftAfter (d : Nat) (auth : SignedLit → Bool) :
    ∀ mp : MonotonePolicy,
      (mp.shiftAfter d).satisfiedB auth =
        mp.satisfiedB (fun l ↦ auth { l with atom := .after l.atom d })
-- ANCHOR_END: satisfiedB_shiftAfter
  | .lit _ => rfl
  | .all ps => by
      have hne : (MonotonePolicy.shiftAfterList d ps).isEmpty = ps.isEmpty := by
        cases ps <;> rfl
      simp [MonotonePolicy.shiftAfter, MonotonePolicy.satisfiedB, hne,
        MonotonePolicy.shiftAfterList_length d ps,
        MonotonePolicy.countSatisfied_shiftAfter d auth ps]
  | .any ps => by
      simp [MonotonePolicy.shiftAfter, MonotonePolicy.satisfiedB,
        MonotonePolicy.countSatisfied_shiftAfter d auth ps]
  | .thresh k ps => by
      simp [MonotonePolicy.shiftAfter, MonotonePolicy.satisfiedB,
        MonotonePolicy.countSatisfied_shiftAfter d auth ps]

/-- List helper for `MonotonePolicy.satisfiedB_shiftAfter`. -/
theorem MonotonePolicy.countSatisfied_shiftAfter (d : Nat) (auth : SignedLit → Bool) :
    ∀ ps : List MonotonePolicy,
      MonotonePolicy.countSatisfied auth (MonotonePolicy.shiftAfterList d ps) =
        MonotonePolicy.countSatisfied (fun l ↦ auth { l with atom := .after l.atom d }) ps
  | [] => rfl
  | p :: ps => by
      simp [MonotonePolicy.shiftAfterList, MonotonePolicy.countSatisfied,
        MonotonePolicy.satisfiedB_shiftAfter d auth p,
        MonotonePolicy.countSatisfied_shiftAfter d auth ps]

end

/-- Project literals `{ atom := .after a d, expected } ∈ E` down to `{ atom := a, expected }`. -/
def unAfterLiterals (d : Nat) (E : List SignedLit) : List SignedLit :=
  E.filterMap fun l ↦
    match l.atom with
    | .after a d' => if d' == d then some { atom := a, expected := l.expected } else none
    | _ => none

private theorem mem_unAfterLiterals_iff (d : Nat) (E : List SignedLit) (l : SignedLit) :
    l ∈ unAfterLiterals d E ↔ { l with atom := .after l.atom d } ∈ E := by
  unfold unAfterLiterals
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hmap⟩
    rcases x with ⟨xa, xe⟩
    cases xa with
    | after a d' =>
        simp only [beq_iff_eq] at hmap
        split_ifs at hmap with hd
        simp only [Option.some.injEq] at hmap
        subst hd
        subst hmap
        exact hx
    | _ => simp at hmap
  · intro hx
    exact ⟨{ l with atom := .after l.atom d }, hx, by rcases l with ⟨a, e⟩; simp⟩

private theorem contains_unAfterLiterals (d : Nat) (E : List SignedLit) (l : SignedLit) :
    (unAfterLiterals d E).contains l = E.contains { l with atom := .after l.atom d } := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, List.contains_iff_mem]
  exact mem_unAfterLiterals_iff d E l

private theorem consistent_unAfterLiterals (d : Nat) {E : List SignedLit} (hcons : Consistent E) :
    Consistent (unAfterLiterals d E) := by
  intro a ⟨ht, hf⟩
  rw [mem_unAfterLiterals_iff] at ht hf
  exact hcons (.after a d) ⟨ht, hf⟩

private theorem envOf_unAfterLiterals (d : Nat) (E : List SignedLit) :
    envOf (unAfterLiterals d E) = fun a ↦ envOf E (.after a d) := by
  funext a
  simp only [envOf, contains_unAfterLiterals]

private theorem satisfied_shiftAfter_eq (d : Nat) (E : List SignedLit) (mp : MonotonePolicy) :
    (mp.shiftAfter d).satisfied E = mp.satisfied (unAfterLiterals d E) := by
  unfold MonotonePolicy.satisfied
  rw [MonotonePolicy.satisfiedB_shiftAfter]
  congr 1
  funext l
  exact (contains_unAfterLiterals d E l).symm

mutual

/-- For any well-formed policy and consistent signed evidence, the positive translation
is satisfied exactly when the policy is true. The negative translation is satisfied exactly
when the policy is false. -/
-- ANCHOR: satisfied_toNNF_dual_iff
theorem Policy.satisfied_toNNF_dual_iff :
    ∀ (p : Policy) {E : List SignedLit}, Consistent E → p.wellFormedB = true →
      (p.toNNFPos.satisfied E = true ↔ p.eval3 (envOf E) = .true) ∧
      (p.toNNFNeg.satisfied E = true ↔ p.eval3 (envOf E) = .false)
-- ANCHOR_END: satisfied_toNNF_dual_iff
  | .atom a, E, hcons, _ => by
      constructor
      · simp only [Policy.toNNFPos, MonotonePolicy.satisfied, MonotonePolicy.satisfiedB,
          Policy.eval3, envOf_eq_true_iff]
      · simp only [Policy.toNNFNeg, MonotonePolicy.satisfied, MonotonePolicy.satisfiedB,
          Policy.eval3, envOf_eq_false_iff hcons]
  | .not p, _, hcons, hw => by
      simp only [Policy.wellFormedB] at hw
      have ⟨ihPos, ihNeg⟩ := Policy.satisfied_toNNF_dual_iff p hcons hw
      constructor
      · simp only [Policy.toNNFPos, Policy.eval3, TriVal.not_eq_true_iff, ihNeg]
      · simp only [Policy.toNNFNeg, Policy.eval3, TriVal.not_eq_false_iff, ihPos]
  | .after d p, E, hcons, hw => by
      simp only [Policy.wellFormedB] at hw
      have ⟨ihPos, ihNeg⟩ :=
        Policy.satisfied_toNNF_dual_iff p (consistent_unAfterLiterals d hcons) hw
      simp only [Policy.toNNFPos, Policy.toNNFNeg, Policy.eval3,
        satisfied_shiftAfter_eq, ← envOf_unAfterLiterals]
      exact ⟨ihPos, ihNeg⟩
  | .and ps, E, hcons, hw => by
      simp only [Policy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      obtain ⟨hne, hlist⟩ := hw
      have ⟨hcPos, hcNeg⟩ := Policy.countSatisfied_toNNF_eq ps hcons hlist
      have hlenPos := Policy.toNNFPosList_length ps
      have hlenEv := Policy.eval3List_length (envOf E) ps
      have hsum := TriVal.countVal_true_add_false_le (Policy.eval3List (envOf E) ps)
      have hpsPos : 1 ≤ ps.length := by
        cases ps with
        | nil => simp at hne
        | cons _ _ => simp
      have hnePos := nonEmpty_of_length_eq hne hlenPos
      constructor
      · simp only [Policy.toNNFPos, MonotonePolicy.satisfied, MonotonePolicy.satisfiedB,
          hnePos, Bool.not_false, Bool.true_and, decide_eq_true_eq, hlenPos, hcPos, Policy.eval3]
        split_ifs with hf ht
        · simp_all; omega
        · simp_all
        · simp_all
      · simp only [Policy.toNNFNeg, MonotonePolicy.satisfied, MonotonePolicy.satisfiedB,
          decide_eq_true_eq, hcNeg, Policy.eval3]
        split_ifs with hf ht <;> simp_all
  | .or ps, E, hcons, hw => by
      simp only [Policy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      obtain ⟨hne, hlist⟩ := hw
      have ⟨hcPos, hcNeg⟩ := Policy.countSatisfied_toNNF_eq ps hcons hlist
      have hlenNeg := Policy.toNNFNegList_length ps
      have hlenEv := Policy.eval3List_length (envOf E) ps
      have hsum := TriVal.countVal_true_add_false_le (Policy.eval3List (envOf E) ps)
      have hpsPos : 1 ≤ ps.length := by
        cases ps with
        | nil => simp at hne
        | cons _ _ => simp
      have hneNeg := nonEmpty_of_length_eq hne hlenNeg
      constructor
      · simp only [Policy.toNNFPos, MonotonePolicy.satisfied, MonotonePolicy.satisfiedB,
          decide_eq_true_eq, hcPos, Policy.eval3]
        split_ifs with ht hf <;> simp_all
      · simp only [Policy.toNNFNeg, MonotonePolicy.satisfied, MonotonePolicy.satisfiedB,
          hneNeg, Bool.not_false, Bool.true_and, decide_eq_true_eq, hlenNeg, hcNeg, Policy.eval3]
        split_ifs with ht hf
        · simp_all; omega
        · simp_all
        · simp_all
  | .threshold k ps, E, hcons, hw => by
      simp only [Policy.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨hk1, hkn⟩, hlist⟩ := hw
      have ⟨hcPos, hcNeg⟩ := Policy.countSatisfied_toNNF_eq ps hcons hlist
      have hlenEv := Policy.eval3List_length (envOf E) ps
      have hsum := TriVal.countVal_true_add_false_le (Policy.eval3List (envOf E) ps)
      constructor
      · simp only [Policy.toNNFPos, MonotonePolicy.satisfied, MonotonePolicy.satisfiedB,
          Bool.and_eq_true, decide_eq_true_eq, hcPos, Policy.eval3]
        split_ifs with ht hf <;> simp_all
      · have hdual1 : 1 ≤ ps.length - k + 1 := by omega
        simp only [Policy.toNNFNeg, MonotonePolicy.satisfied, MonotonePolicy.satisfiedB,
          Bool.and_eq_true, decide_eq_true_eq, hcNeg, Policy.eval3]
        split_ifs with ht hf
        · simp_all; omega
        · simp_all
        · simp_all

/-- Helper identifying `countSatisfied` on `toNNFPosList` / `toNNFNegList` with `countVal .true` /
`countVal .false` on `eval3List`. -/
theorem Policy.countSatisfied_toNNF_eq :
    ∀ (ps : List Policy) {E : List SignedLit}, Consistent E → Policy.wellFormedListB ps = true →
      MonotonePolicy.countSatisfied (fun l ↦ E.contains l) (Policy.toNNFPosList ps) =
        TriVal.countVal .true (Policy.eval3List (envOf E) ps) ∧
      MonotonePolicy.countSatisfied (fun l ↦ E.contains l) (Policy.toNNFNegList ps) =
        TriVal.countVal .false (Policy.eval3List (envOf E) ps)
  | [], _, _, _ => ⟨rfl, rfl⟩
  | p :: ps, E, hcons, hw => by
      simp only [Policy.wellFormedListB, Bool.and_eq_true] at hw
      have ⟨ihpPos, ihpNeg⟩ := Policy.satisfied_toNNF_dual_iff p hcons hw.1
      have ⟨ihlPos, ihlNeg⟩ := Policy.countSatisfied_toNNF_eq ps hcons hw.2
      unfold MonotonePolicy.satisfied at ihpPos ihpNeg
      constructor
      · simp only [Policy.toNNFPosList, MonotonePolicy.countSatisfied, Policy.eval3List,
          TriVal.countVal, ihlPos]
        by_cases h1 : p.toNNFPos.satisfiedB (fun l ↦ E.contains l) = true
        · have hev : (p.eval3 (envOf E) == .true) = true := beq_iff_eq.mpr (ihpPos.mp h1)
          rw [h1, hev]
        · have h1f : p.toNNFPos.satisfiedB (fun l ↦ E.contains l) = false :=
            Bool.eq_false_iff.mpr h1
          have hev : (p.eval3 (envOf E) == .true) = false :=
            beq_false_of_ne (fun hc ↦ h1 (ihpPos.mpr hc))
          rw [h1f, hev]
      · simp only [Policy.toNNFNegList, MonotonePolicy.countSatisfied, Policy.eval3List,
          TriVal.countVal, ihlNeg]
        by_cases h1 : p.toNNFNeg.satisfiedB (fun l ↦ E.contains l) = true
        · have hev : (p.eval3 (envOf E) == .false) = true := beq_iff_eq.mpr (ihpNeg.mp h1)
          rw [h1, hev]
        · have h1f : p.toNNFNeg.satisfiedB (fun l ↦ E.contains l) = false :=
            Bool.eq_false_iff.mpr h1
          have hev : (p.eval3 (envOf E) == .false) = false :=
            beq_false_of_ne (fun hc ↦ h1 (ihpNeg.mpr hc))
          rw [h1f, hev]

end

/-- **Headline NNF Semantic Equivalence Theorem**: For any consistent set of signed literals `E`
and any well-formed `p : Policy`, `p.toNNF` is satisfied by `E` if and only if `p` evaluates to
`.true` under strong Kleene three-valued logic. -/
theorem satisfied_toNNF_iff {E : List SignedLit} {p : Policy}
    (hcons : Consistent E) (hw : p.WellFormed) :
    p.toNNF.satisfied E = true ↔ p.eval3 (envOf E) = .true :=
  (Policy.satisfied_toNNF_dual_iff p hcons hw).1

/-! ## Soundness and Completeness of `MonotonePolicy.minimalWitness` -/

private theorem contains_singleton_self (l : SignedLit) :
    ([l] : List SignedLit).contains l = Bool.true := by
  exact List.contains_iff_mem.mpr (List.mem_singleton.mpr rfl)

private theorem contains_append_left (w1 w2 : List SignedLit) {l : SignedLit}
    (h : w1.contains l = Bool.true) :
    (w1 ++ w2).contains l = Bool.true := by
  rw [List.contains_iff_mem] at h ⊢
  exact List.mem_append_left w2 h

private theorem contains_append_right (w1 w2 : List SignedLit) {l : SignedLit}
    (h : w2.contains l = Bool.true) :
    (w1 ++ w2).contains l = Bool.true := by
  rw [List.contains_iff_mem] at h ⊢
  exact List.mem_append_right w1 h

mutual

/-- Soundness of `minimalWitness`: any returned witness list `w` consists solely of literals
authorized by `auth` and satisfies `mp`. -/
theorem MonotonePolicy.minimalWitness_sound (auth : SignedLit → Bool) :
    ∀ (mp : MonotonePolicy) {w : List SignedLit},
      mp.minimalWitness auth = some w →
      (∀ l ∈ w, auth l = true) ∧ mp.satisfied w = true
  | .lit l, w, h => by
      simp only [MonotonePolicy.minimalWitness] at h
      split_ifs at h with hal
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact hal, ?_⟩
      simp only [MonotonePolicy.satisfied, MonotonePolicy.satisfiedB]
      exact contains_singleton_self l
  | .all ps, w, h => by
      simp only [MonotonePolicy.minimalWitness] at h
      split_ifs at h with hemp
      have ⟨ha, hcs⟩ := MonotonePolicy.minimalWitnessAll_sound auth ps h
      refine ⟨ha, ?_⟩
      simp only [MonotonePolicy.satisfied, MonotonePolicy.satisfiedB, hemp, Bool.not_false,
        Bool.true_and, decide_eq_true_eq]
      exact hcs
  | .any ps, w, h => by
      simp only [MonotonePolicy.minimalWitness] at h
      have ⟨ha, hcs⟩ := MonotonePolicy.minimalWitnessAny_sound auth ps h
      refine ⟨ha, ?_⟩
      simp only [MonotonePolicy.satisfied, MonotonePolicy.satisfiedB, decide_eq_true_eq]
      exact hcs
  | .thresh k ps, w, h => by
      simp only [MonotonePolicy.minimalWitness] at h
      split_ifs at h with hk0
      have hk1 : 1 ≤ k := by simp at hk0; omega
      have ⟨ha, hcs⟩ := MonotonePolicy.minimalWitnessThresh_sound auth ps k h
      refine ⟨ha, ?_⟩
      simp only [MonotonePolicy.satisfied, MonotonePolicy.satisfiedB, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨hk1, hcs⟩

/-- Soundness helper for `minimalWitnessAll`. -/
theorem MonotonePolicy.minimalWitnessAll_sound (auth : SignedLit → Bool) :
    ∀ (ps : List MonotonePolicy) {w : List SignedLit},
      MonotonePolicy.minimalWitnessAll auth ps = some w →
      (∀ l ∈ w, auth l = true) ∧
      MonotonePolicy.countSatisfied (fun l ↦ w.contains l) ps ≥ ps.length
  | [], w, h => by
      simp only [MonotonePolicy.minimalWitnessAll, Option.some.injEq] at h
      subst h
      exact ⟨by simp, by simp [MonotonePolicy.countSatisfied]⟩
  | p :: ps, w, h => by
      simp only [MonotonePolicy.minimalWitnessAll, Option.bind_eq_bind] at h
      cases h1 : MonotonePolicy.minimalWitness auth p with
      | none => simp [h1] at h
      | some w1 =>
          rw [h1, Option.bind_some] at h
          cases h2 : MonotonePolicy.minimalWitnessAll auth ps with
          | none => simp [h2] at h
          | some w2 =>
              rw [h2, Option.bind_some, Option.some.injEq] at h
              subst h
              have ⟨ha1, hs1⟩ := MonotonePolicy.minimalWitness_sound auth p h1
              have ⟨ha2, hs2⟩ := MonotonePolicy.minimalWitnessAll_sound auth ps h2
              refine ⟨fun l hl ↦ ?_, ?_⟩
              · rcases List.mem_append.mp hl with hm | hm
                · exact ha1 l hm
                · exact ha2 l hm
              · have hpW := MonotonePolicy.satisfiedB_mono
                  (fun l hl ↦ contains_append_left w1 w2 hl) p hs1
                have hpsW := MonotonePolicy.countSatisfied_mono
                  (auth₁ := fun l ↦ w2.contains l)
                  (auth₂ := fun l ↦ (w1 ++ w2).contains l)
                  (fun l hl ↦ contains_append_right w1 w2 hl) ps
                rw [MonotonePolicy.countSatisfied, hpW]
                simp only [↓reduceIte, List.length_cons]
                omega

/-- Soundness helper for `minimalWitnessAny`. -/
theorem MonotonePolicy.minimalWitnessAny_sound (auth : SignedLit → Bool) :
    ∀ (ps : List MonotonePolicy) {w : List SignedLit},
      MonotonePolicy.minimalWitnessAny auth ps = some w →
      (∀ l ∈ w, auth l = true) ∧
      MonotonePolicy.countSatisfied (fun l ↦ w.contains l) ps ≥ 1
  | [], _, h => by simp [MonotonePolicy.minimalWitnessAny] at h
  | p :: ps, w, h => by
      simp only [MonotonePolicy.minimalWitnessAny] at h
      cases h1 : MonotonePolicy.minimalWitness auth p with
      | some w1 =>
          simp only [h1, Option.some.injEq] at h
          subst h
          have ⟨ha, hs⟩ := MonotonePolicy.minimalWitness_sound auth p h1
          have hpB : p.satisfiedB (fun l ↦ w1.contains l) = true := hs
          refine ⟨ha, ?_⟩
          simp only [MonotonePolicy.countSatisfied, hpB, ↓reduceIte]
          omega
      | none =>
          simp only [h1] at h
          have ⟨ha, hs⟩ := MonotonePolicy.minimalWitnessAny_sound auth ps h
          exact ⟨ha, by simp only [MonotonePolicy.countSatisfied]; omega⟩

/-- Soundness helper for `minimalWitnessThresh`. -/
theorem MonotonePolicy.minimalWitnessThresh_sound (auth : SignedLit → Bool) :
    ∀ (ps : List MonotonePolicy) (k : Nat) {w : List SignedLit},
      MonotonePolicy.minimalWitnessThresh auth k ps = some w →
      (∀ l ∈ w, auth l = true) ∧
      MonotonePolicy.countSatisfied (fun l ↦ w.contains l) ps ≥ k
  | [], k, w, h => by
      simp only [MonotonePolicy.minimalWitnessThresh] at h
      split_ifs at h with hk0
      simp only [Option.some.injEq] at h; subst h
      rw [beq_iff_eq] at hk0; subst hk0
      exact ⟨by simp, by simp [MonotonePolicy.countSatisfied]⟩
  | p :: ps, k, w, h => by
      simp only [MonotonePolicy.minimalWitnessThresh] at h
      split_ifs at h with hk0
      · simp only [Option.some.injEq] at h; subst h
        rw [beq_iff_eq] at hk0; subst hk0
        exact ⟨by simp, by omega⟩
      · cases h1 : MonotonePolicy.minimalWitness auth p with
        | some w1 =>
            simp only [h1] at h
            cases h2 : MonotonePolicy.minimalWitnessThresh auth (k - 1) ps with
            | none => simp [h2] at h
            | some w2 =>
                simp only [h2, Option.some.injEq] at h; subst h
                have ⟨ha1, hs1⟩ := MonotonePolicy.minimalWitness_sound auth p h1
                have ⟨ha2, hs2⟩ := MonotonePolicy.minimalWitnessThresh_sound auth ps (k - 1) h2
                refine ⟨fun l hl ↦ ?_, ?_⟩
                · rcases List.mem_append.mp hl with hm | hm
                  · exact ha1 l hm
                  · exact ha2 l hm
                · have hpW := MonotonePolicy.satisfiedB_mono
                    (fun l hl ↦ contains_append_left w1 w2 hl) p hs1
                  have hpsW := MonotonePolicy.countSatisfied_mono
                    (auth₁ := fun l ↦ w2.contains l)
                    (auth₂ := fun l ↦ (w1 ++ w2).contains l)
                    (fun l hl ↦ contains_append_right w1 w2 hl) ps
                  rw [MonotonePolicy.countSatisfied, hpW]
                  simp only [↓reduceIte]
                  simp at hk0
                  omega
        | none =>
            simp only [h1] at h
            have ⟨ha, hs⟩ := MonotonePolicy.minimalWitnessThresh_sound auth ps k h
            exact ⟨ha, by simp only [MonotonePolicy.countSatisfied]; omega⟩

end

/-! ## 5. Lock-Time Dynamic `Now + Δ` Resolution Preserves Well-Formedness -/

theorem Policy.resolveNowList_length (nowRound : Nat) :
    ∀ ps : List Policy, (Policy.resolveNowList nowRound ps).length = ps.length
  | [] => rfl
  | _ :: ps => by simp [Policy.resolveNowList, Policy.resolveNowList_length nowRound ps]

theorem Policy.resolveNowList_isEmpty (nowRound : Nat) :
    ∀ ps : List Policy, (Policy.resolveNowList nowRound ps).isEmpty = ps.isEmpty
  | [] => rfl
  | _ :: _ => rfl

mutual

/-- Resolving dynamic `Now + Δ` leaves at lock time preserves `Policy.wellFormedB`. -/
theorem Policy.wellFormedB_resolveNow (nowRound : Nat) :
    ∀ p : Policy, (p.resolveNow nowRound).wellFormedB = p.wellFormedB
  | .atom _ => rfl
  | .not p => Policy.wellFormedB_resolveNow nowRound p
  | .after _ p => Policy.wellFormedB_resolveNow nowRound p
  | .and ps => by
      simp [Policy.resolveNow, Policy.wellFormedB,
        Policy.resolveNowList_isEmpty, Policy.wellFormedListB_resolveNow]
  | .or ps => by
      simp [Policy.resolveNow, Policy.wellFormedB,
        Policy.resolveNowList_isEmpty, Policy.wellFormedListB_resolveNow]
  | .threshold _ ps => by
      simp [Policy.resolveNow, Policy.wellFormedB,
        Policy.resolveNowList_length, Policy.wellFormedListB_resolveNow]

/-- List helper for `Policy.wellFormedB_resolveNow`. -/
theorem Policy.wellFormedListB_resolveNow (nowRound : Nat) :
    ∀ ps : List Policy,
      Policy.wellFormedListB (Policy.resolveNowList nowRound ps) = Policy.wellFormedListB ps
  | [] => rfl
  | p :: ps => by
      simp [Policy.resolveNowList, Policy.wellFormedListB,
        Policy.wellFormedB_resolveNow nowRound p, Policy.wellFormedListB_resolveNow nowRound ps]

end

/-- Lock-time dynamic `Now + Δ` resolution preserves propositional `Policy.WellFormed`. -/
theorem Policy.wellFormed_resolveNow (nowRound : Nat) {p : Policy} (hw : p.WellFormed) :
    (p.resolveNow nowRound).WellFormed := by
  unfold Policy.WellFormed at *
  rw [Policy.wellFormedB_resolveNow]
  exact hw

theorem Policy.resolveBlobList_length (blobId : String) :
    ∀ ps : List Policy, (Policy.resolveBlobList blobId ps).length = ps.length
  | [] => rfl
  | _ :: ps => by simp [Policy.resolveBlobList, Policy.resolveBlobList_length blobId ps]

theorem Policy.resolveBlobList_isEmpty (blobId : String) :
    ∀ ps : List Policy, (Policy.resolveBlobList blobId ps).isEmpty = ps.isEmpty
  | [] => rfl
  | _ :: _ => rfl

mutual

/-- Resolving per-secret `blobScopeTag` (`"@blob"`) leaves at deposit time preserves
`Policy.wellFormedB`. -/
theorem Policy.wellFormedB_resolveBlob (blobId : String) :
    ∀ p : Policy, (p.resolveBlob blobId).wellFormedB = p.wellFormedB
  | .atom _ => rfl
  | .not p => Policy.wellFormedB_resolveBlob blobId p
  | .after _ p => Policy.wellFormedB_resolveBlob blobId p
  | .and ps => by
      simp [Policy.resolveBlob, Policy.wellFormedB,
        Policy.resolveBlobList_isEmpty, Policy.wellFormedListB_resolveBlob]
  | .or ps => by
      simp [Policy.resolveBlob, Policy.wellFormedB,
        Policy.resolveBlobList_isEmpty, Policy.wellFormedListB_resolveBlob]
  | .threshold _ ps => by
      simp [Policy.resolveBlob, Policy.wellFormedB,
        Policy.resolveBlobList_length, Policy.wellFormedListB_resolveBlob]

/-- List helper for `Policy.wellFormedB_resolveBlob`. -/
theorem Policy.wellFormedListB_resolveBlob (blobId : String) :
    ∀ ps : List Policy,
      Policy.wellFormedListB (Policy.resolveBlobList blobId ps) = Policy.wellFormedListB ps
  | [] => rfl
  | p :: ps => by
      simp [Policy.resolveBlobList, Policy.wellFormedListB,
        Policy.wellFormedB_resolveBlob blobId p, Policy.wellFormedListB_resolveBlob blobId ps]

end

/-- Deposit-time `blobId` resolution preserves propositional `Policy.WellFormed`. -/
theorem Policy.wellFormed_resolveBlob (blobId : String) {p : Policy} (hw : p.WellFormed) :
    (p.resolveBlob blobId).WellFormed := by
  unfold Policy.WellFormed at *
  rw [Policy.wellFormedB_resolveBlob]
  exact hw

end ConDiS
