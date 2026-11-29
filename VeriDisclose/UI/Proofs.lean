/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Mathlib.Tactic.SplitIfs
public import VeriDisclose.UI.Update

/-!
# Visual Policy Studio, Parameterizer & Ledger State Invariants and SVG Equivalence Proofs

Proves end-to-end correctness across all three workspaces (`Policies`, `Lock Secret`, `Ledger`):
1. **Canvas-to-Policy Well-Formedness & Isomorphism (`toPolicy_wellFormed`, `toPolicy_ofPolicy`)**.
2. **Visual-to-Policy Semantic Equivalence (`visualEval_eq_policyEval`)**.
3. **Rendered SVG Layout Soundness (`computeLayout_root_status_eq_policyEval`)**.
4. **MVU Invariant Preservation (`update_preserves_wellFormed`)**:
   Every user or world-simulation action preserves `WellFormedEditor`:
   - `s.canvas.WellFormed` (active Policy Designer circuit),
   - `(s.canvas.nodeAt? s.selectedPath).isSome = true`,
   - `s.lockCanvas.WellFormed` (instantiated Lock Secret circuit), and
   - `∀ sp ∈ s.savedPolicies, sp.policy.WellFormed` (entire Policy Library).
-/

@[expose] public section

namespace VeriDisclose.UI

open VeriDisclose.Exec

instance (c : CanvasNode) : Decidable c.WellFormed :=
  inferInstanceAs (Decidable (c.wellFormedB = true))

private theorem nonEmpty_of_len_eq {α β : Type} {xs : List α} {ys : List β}
    (hne : xs.isEmpty = false) (hlen : ys.length = xs.length) :
    ys.isEmpty = false := by
  cases ys with
  | nil =>
      cases xs with
      | nil => exact hne
      | cons _ _ => simp at hlen
  | cons _ _ => rfl

/-! ## 1. Canvas-to-Policy Well-Formedness and `ofPolicy` Right Inverse -/

theorem CanvasNode.toPolicyList_length :
    ∀ cs : List CanvasNode, (CanvasNode.toPolicyList cs).length = cs.length
  | [] => rfl
  | _ :: cs => by simp [CanvasNode.toPolicyList, CanvasNode.toPolicyList_length cs]

theorem CanvasNode.ofPolicyList_length :
    ∀ ps : List Policy, (CanvasNode.ofPolicyList ps).length = ps.length
  | [] => rfl
  | _ :: ps => by simp [CanvasNode.ofPolicyList, CanvasNode.ofPolicyList_length ps]

mutual

/-- Every well-formed visual `CanvasNode` translates to a well-formed cryptographic `Policy`. -/
theorem CanvasNode.toPolicy_wellFormedB :
    ∀ c : CanvasNode, c.wellFormedB = true → c.toPolicy.wellFormedB = true
  | .leaf _, _ => rfl
  | .gate .notGate cs, hw => by
      simp only [CanvasNode.wellFormedB, Bool.and_eq_true, beq_iff_eq] at hw
      rcases cs with _ | ⟨c, _ | _⟩
      · simp at hw
      · simp only [CanvasNode.wellFormedListB, Bool.and_true] at hw
        exact CanvasNode.toPolicy_wellFormedB c hw.2
      · simp at hw
  | .gate (.afterGate _) cs, hw => by
      simp only [CanvasNode.wellFormedB, Bool.and_eq_true, beq_iff_eq] at hw
      rcases cs with _ | ⟨c, _ | _⟩
      · simp at hw
      · simp only [CanvasNode.wellFormedListB, Bool.and_true] at hw
        exact CanvasNode.toPolicy_wellFormedB c hw.2
      · simp at hw
  | .gate .andGate cs, hw => by
      simp only [CanvasNode.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      have hne := nonEmpty_of_len_eq hw.1 (CanvasNode.toPolicyList_length cs)
      simp [CanvasNode.toPolicy, Policy.wellFormedB, hne,
        CanvasNode.toPolicyList_wellFormedB cs hw.2]
  | .gate .orGate cs, hw => by
      simp only [CanvasNode.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      have hne := nonEmpty_of_len_eq hw.1 (CanvasNode.toPolicyList_length cs)
      simp [CanvasNode.toPolicy, Policy.wellFormedB, hne,
        CanvasNode.toPolicyList_wellFormedB cs hw.2]
  | .gate (.thresholdGate k) cs, hw => by
      simp only [CanvasNode.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw
      have hlen := CanvasNode.toPolicyList_length cs
      simp [CanvasNode.toPolicy, Policy.wellFormedB, hlen, hw.1,
        CanvasNode.toPolicyList_wellFormedB cs hw.2]

/-- List helper for `CanvasNode.toPolicy_wellFormedB`. -/
theorem CanvasNode.toPolicyList_wellFormedB :
    ∀ cs : List CanvasNode, CanvasNode.wellFormedListB cs = true →
      Policy.wellFormedListB (CanvasNode.toPolicyList cs) = true
  | [], _ => rfl
  | c :: cs, hw => by
      simp only [CanvasNode.wellFormedListB, Bool.and_eq_true] at hw
      simp [CanvasNode.toPolicyList, Policy.wellFormedListB,
        CanvasNode.toPolicy_wellFormedB c hw.1, CanvasNode.toPolicyList_wellFormedB cs hw.2]

end

/-- Propositional wrapper: `c.WellFormed → c.toPolicy.WellFormed`. -/
theorem CanvasNode.toPolicy_wellFormed {c : CanvasNode} (hw : c.WellFormed) :
    c.toPolicy.WellFormed :=
  CanvasNode.toPolicy_wellFormedB c hw

mutual

/-- Loading any well-formed `Policy` onto the visual canvas yields a well-formed `CanvasNode`. -/
theorem CanvasNode.ofPolicy_wellFormedB :
    ∀ p : Policy, p.wellFormedB = true → (CanvasNode.ofPolicy p).wellFormedB = true
  | .atom _, _ => rfl
  | .not p, hw => by
      simp only [Policy.wellFormedB] at hw
      simp [CanvasNode.ofPolicy, CanvasNode.wellFormedB, CanvasNode.wellFormedListB,
        CanvasNode.ofPolicy_wellFormedB p hw]
  | .after _ p, hw => by
      simp only [Policy.wellFormedB] at hw
      simp [CanvasNode.ofPolicy, CanvasNode.wellFormedB, CanvasNode.wellFormedListB,
        CanvasNode.ofPolicy_wellFormedB p hw]
  | .and ps, hw => by
      simp only [Policy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      have hne := nonEmpty_of_len_eq hw.1 (CanvasNode.ofPolicyList_length ps)
      simp [CanvasNode.ofPolicy, CanvasNode.wellFormedB, hne,
        CanvasNode.ofPolicyList_wellFormedB ps hw.2]
  | .or ps, hw => by
      simp only [Policy.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
      have hne := nonEmpty_of_len_eq hw.1 (CanvasNode.ofPolicyList_length ps)
      simp [CanvasNode.ofPolicy, CanvasNode.wellFormedB, hne,
        CanvasNode.ofPolicyList_wellFormedB ps hw.2]
  | .threshold k ps, hw => by
      simp only [Policy.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw
      have hlen := CanvasNode.ofPolicyList_length ps
      simp [CanvasNode.ofPolicy, CanvasNode.wellFormedB, hlen, hw.1,
        CanvasNode.ofPolicyList_wellFormedB ps hw.2]

/-- List helper for `CanvasNode.ofPolicy_wellFormedB`. -/
theorem CanvasNode.ofPolicyList_wellFormedB :
    ∀ ps : List Policy, Policy.wellFormedListB ps = true →
      CanvasNode.wellFormedListB (CanvasNode.ofPolicyList ps) = true
  | [], _ => rfl
  | p :: ps, hw => by
      simp only [Policy.wellFormedListB, Bool.and_eq_true] at hw
      simp [CanvasNode.ofPolicyList, CanvasNode.wellFormedListB,
        CanvasNode.ofPolicy_wellFormedB p hw.1, CanvasNode.ofPolicyList_wellFormedB ps hw.2]

end

mutual

/-- Exact roundtrip `toPolicy (ofPolicy p) = p` for all surface policies `p`. -/
theorem CanvasNode.toPolicy_ofPolicy :
    ∀ p : Policy, (CanvasNode.ofPolicy p).toPolicy = p
  | .atom _ => rfl
  | .not p => by simp [CanvasNode.ofPolicy, CanvasNode.toPolicy, CanvasNode.toPolicy_ofPolicy p]
  | .after _ p => by simp [CanvasNode.ofPolicy, CanvasNode.toPolicy, CanvasNode.toPolicy_ofPolicy p]
  | .and ps => by
      simp [CanvasNode.ofPolicy, CanvasNode.toPolicy, CanvasNode.toPolicyList_ofPolicyList ps]
  | .or ps => by
      simp [CanvasNode.ofPolicy, CanvasNode.toPolicy, CanvasNode.toPolicyList_ofPolicyList ps]
  | .threshold k ps => by
      simp [CanvasNode.ofPolicy, CanvasNode.toPolicy, CanvasNode.toPolicyList_ofPolicyList ps]

/-- List helper for `CanvasNode.toPolicy_ofPolicy`. -/
theorem CanvasNode.toPolicyList_ofPolicyList :
    ∀ ps : List Policy, CanvasNode.toPolicyList (CanvasNode.ofPolicyList ps) = ps
  | [] => rfl
  | p :: ps => by
      simp [CanvasNode.ofPolicyList, CanvasNode.toPolicyList,
        CanvasNode.toPolicy_ofPolicy p, CanvasNode.toPolicyList_ofPolicyList ps]

end

/-! ## 2. Visual Circuit Semantics vs. `Policy.eval3` and SVG Layout Soundness -/

mutual

private theorem visualEval_eq_policyEvalAux :
    ∀ (c : CanvasNode) (env : EventAtom → TriVal),
      c.wellFormedB = true → c.evalVisual env = c.toPolicy.eval3 env
  | .leaf _, _, _ => rfl
  | .gate .notGate cs, env, hw => by
      simp only [CanvasNode.wellFormedB, Bool.and_eq_true, beq_iff_eq] at hw
      rcases cs with _ | ⟨c, _ | _⟩
      · simp at hw
      · simp only [CanvasNode.wellFormedListB, Bool.and_true] at hw
        simp [CanvasNode.evalVisual, CanvasNode.toPolicy, Policy.eval3,
          visualEval_eq_policyEvalAux c env hw.2]
      · simp at hw
  | .gate (.afterGate d) cs, env, hw => by
      simp only [CanvasNode.wellFormedB, Bool.and_eq_true, beq_iff_eq] at hw
      rcases cs with _ | ⟨c, _ | _⟩
      · simp at hw
      · simp only [CanvasNode.wellFormedListB, Bool.and_true] at hw
        simp [CanvasNode.evalVisual, CanvasNode.toPolicy, Policy.eval3,
          visualEval_eq_policyEvalAux c (fun a ↦ env (.after a d)) hw.2]
      · simp at hw
  | .gate .andGate cs, env, hw => by
      simp only [CanvasNode.wellFormedB, Bool.and_eq_true] at hw
      have hl := visualEvalList_eq_policyEvalListAux cs env hw.2
      have hlen := CanvasNode.toPolicyList_length cs
      simp [CanvasNode.evalVisual, CanvasNode.toPolicy, Policy.eval3, hl, hlen]
  | .gate .orGate cs, env, hw => by
      simp only [CanvasNode.wellFormedB, Bool.and_eq_true] at hw
      have hl := visualEvalList_eq_policyEvalListAux cs env hw.2
      have hlen := CanvasNode.toPolicyList_length cs
      simp [CanvasNode.evalVisual, CanvasNode.toPolicy, Policy.eval3, hl, hlen]
  | .gate (.thresholdGate k) cs, env, hw => by
      simp only [CanvasNode.wellFormedB, Bool.and_eq_true] at hw
      have hl := visualEvalList_eq_policyEvalListAux cs env hw.2
      have hlen := CanvasNode.toPolicyList_length cs
      simp [CanvasNode.evalVisual, CanvasNode.toPolicy, Policy.eval3, hl, hlen]

private theorem visualEvalList_eq_policyEvalListAux :
    ∀ (cs : List CanvasNode) (env : EventAtom → TriVal),
      CanvasNode.wellFormedListB cs = true →
      CanvasNode.evalVisualList env cs = Policy.eval3List env (CanvasNode.toPolicyList cs)
  | [], _, _ => rfl
  | c :: cs, env, hw => by
      simp only [CanvasNode.wellFormedListB, Bool.and_eq_true] at hw
      simp [CanvasNode.evalVisualList, CanvasNode.toPolicyList, Policy.eval3List,
        visualEval_eq_policyEvalAux c env hw.1, visualEvalList_eq_policyEvalListAux cs env hw.2]

end

/-- **Visual-to-Policy Semantic Equivalence**: For every well-formed `CanvasNode`, visual gate
and wire signal evaluation (`evalVisual`) coincides with `Policy.eval3` on `c.toPolicy`. -/
theorem visualEval_eq_policyEval (env : EventAtom → TriVal) (c : CanvasNode)
    (hw : c.wellFormedB = true) :
    c.evalVisual env = c.toPolicy.eval3 env :=
  visualEval_eq_policyEvalAux c env hw

mutual

/-- Every `PositionedNode` emitted by `layoutSubtree` has `pn.status = pn.node.evalVisual env`. -/
theorem layoutSubtree_status_sound (env : EventAtom → TriVal) (cutAtoms : List EventAtom)
    (maxD : Nat) :
    ∀ (c : CanvasNode) (path : NodePath) (topY depth : Nat) (pn : PositionedNode),
      pn ∈ (layoutSubtree env cutAtoms maxD path topY depth c).2.2.2.2.1 →
      pn.status = pn.node.evalVisual env
  | .leaf _, _, _, _, pn, hmem => by
      simp only [layoutSubtree, List.mem_singleton] at hmem
      subst hmem
      rfl
  | .gate kind cs, path, topY, depth, pn, hmem => by
      simp only [layoutSubtree, List.mem_cons] at hmem
      rcases hmem with rfl | hchild
      · rfl
      · exact layoutChildren_status_sound env cutAtoms maxD cs path 0 topY (depth + 1) pn hchild

/-- Helper for `layoutSubtree_status_sound` across sibling lists. -/
theorem layoutChildren_status_sound (env : EventAtom → TriVal) (cutAtoms : List EventAtom)
    (maxD : Nat) :
    ∀ (cs : List CanvasNode) (parentPath : NodePath) (idx curY depth : Nat) (pn : PositionedNode),
      pn ∈ (layoutChildren env cutAtoms maxD parentPath idx curY depth cs).2.2.1 →
      pn.status = pn.node.evalVisual env
  | [], _, _, _, _, _, hmem => by simp [layoutChildren] at hmem
  | c :: cs, parentPath, idx, curY, depth, pn, hmem => by
      simp only [layoutChildren, List.mem_append] at hmem
      rcases hmem with hc | hcs
      · exact layoutSubtree_status_sound env cutAtoms maxD c (parentPath ++ [idx]) curY depth pn hc
      · exact layoutChildren_status_sound env cutAtoms maxD cs parentPath
          (idx + 1) (curY + subtreeSpan c) depth pn hcs

end

/-- **SVG Node Status Soundness**: Every node card rendered in `computeLayout` displays
`pn.status = pn.node.evalVisual env`, and the root SVG card is non-empty and displays
`root.toPolicy.eval3 env` whenever `root.WellFormed`. -/
theorem computeLayout_root_status_eq_policyEval (env : EventAtom → TriVal)
    (cutAtoms : List EventAtom) {root : CanvasNode} (hw : root.WellFormed) :
    ∃ rootPn rest,
      (computeLayout env cutAtoms root).nodes = rootPn :: rest ∧
      rootPn.path = [] ∧
      rootPn.node = root ∧
      rootPn.status = root.toPolicy.eval3 env := by
  have hev := visualEval_eq_policyEval env root hw
  cases root with
  | leaf _ =>
      simp only [computeLayout, layoutSubtree]
      exact ⟨_, [], rfl, rfl, rfl, hev⟩
  | gate kind cs =>
      simp only [computeLayout, layoutSubtree]
      exact ⟨_, _, rfl, rfl, rfl, hev⟩

/-! ## 3. MVU State Invariant Preservation (`update_preserves_wellFormed`) -/

/-- Combined studio invariant across `1. Policies` (`canvas`, `savedPolicies`,
`policyInstances`) and `2. Secret` (`lockCanvas`). -/
def WellFormedEditor (s : EditorState) : Prop :=
  s.canvas.WellFormed ∧
  (s.canvas.nodeAt? s.selectedPath).isSome = true ∧
  s.lockCanvas.WellFormed ∧
  (∀ sp ∈ s.savedPolicies, sp.policy.WellFormed) ∧
  (∀ inst ∈ s.policyInstances, inst.policy.WellFormed)

private theorem clampThreshold_bounds (k len : Nat) (hlen : 1 ≤ len) :
    1 ≤ CanvasNode.clampThreshold k len ∧ CanvasNode.clampThreshold k len ≤ len := by
  unfold CanvasNode.clampThreshold
  omega

private theorem wellFormedListB_append {xs ys : List CanvasNode}
    (hx : CanvasNode.wellFormedListB xs = true) (hy : CanvasNode.wellFormedListB ys = true) :
    CanvasNode.wellFormedListB (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
      rw [CanvasNode.wellFormedListB, Bool.and_eq_true] at hx
      rw [List.cons_append, CanvasNode.wellFormedListB, Bool.and_eq_true]
      exact ⟨hx.1, ih hx.2⟩

private theorem wellFormedListB_eraseIdxList :
    ∀ (cs : List CanvasNode) (idx : Nat),
      CanvasNode.wellFormedListB cs = true →
      CanvasNode.wellFormedListB (CanvasNode.eraseIdxList cs idx) = true
  | [], _, _ => rfl
  | _ :: cs, 0, hw => by
      rw [CanvasNode.wellFormedListB, Bool.and_eq_true] at hw
      exact hw.2
  | c :: cs, i + 1, hw => by
      rw [CanvasNode.wellFormedListB, Bool.and_eq_true] at hw
      rw [CanvasNode.eraseIdxList, CanvasNode.wellFormedListB, Bool.and_eq_true]
      exact ⟨hw.1, wellFormedListB_eraseIdxList cs i hw.2⟩

theorem CanvasNode.appendLeafOp_preserves {leafNode n : CanvasNode}
    (hleaf : leafNode.wellFormedB = true) (hw : n.wellFormedB = true) :
    (CanvasNode.appendLeafOp leafNode n).wellFormedB = true := by
  cases n with
  | leaf _ => exact hw
  | gate kind cs =>
      have hdef : CanvasNode.wellFormedListB [leafNode] = true := by
        simp [CanvasNode.wellFormedListB, hleaf]
      cases kind with
      | notGate | afterGate _ => exact hw
      | andGate =>
          simp only [CanvasNode.wellFormedB, Bool.and_eq_true] at hw
          have hne : (cs ++ [leafNode]).isEmpty = false := by
            cases cs <;> rfl
          simp [CanvasNode.appendLeafOp, CanvasNode.wellFormedB, hne,
            wellFormedListB_append hw.2 hdef]
      | orGate =>
          simp only [CanvasNode.wellFormedB, Bool.and_eq_true] at hw
          have hne : (cs ++ [leafNode]).isEmpty = false := by
            cases cs <;> rfl
          simp [CanvasNode.appendLeafOp, CanvasNode.wellFormedB, hne,
            wellFormedListB_append hw.2 hdef]
      | thresholdGate k =>
          simp only [CanvasNode.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw
          simp only [CanvasNode.appendLeafOp, CanvasNode.wellFormedB, List.length_append,
            List.length_singleton, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hw.1.1, by omega⟩, wellFormedListB_append hw.2 hdef⟩

theorem CanvasNode.addChildOp_preserves {n : CanvasNode} (hw : n.wellFormedB = true) :
    (CanvasNode.addChildOp n).wellFormedB = true :=
  CanvasNode.appendLeafOp_preserves rfl hw

theorem CanvasNode.addTimeChildOp_preserves {n : CanvasNode} (hw : n.wellFormedB = true) :
    (CanvasNode.addTimeChildOp n).wellFormedB = true :=
  CanvasNode.appendLeafOp_preserves rfl hw

theorem CanvasNode.addSnarkChildOp_preserves {n : CanvasNode} (hw : n.wellFormedB = true) :
    (CanvasNode.addSnarkChildOp n).wellFormedB = true :=
  CanvasNode.appendLeafOp_preserves rfl hw

theorem CanvasNode.addPubWitnessChildOp_preserves {n : CanvasNode} (hw : n.wellFormedB = true) :
    (CanvasNode.addPubWitnessChildOp n).wellFormedB = true :=
  CanvasNode.appendLeafOp_preserves rfl hw

theorem CanvasNode.addKzgChildOp_preserves {n : CanvasNode} (hw : n.wellFormedB = true) :
    (CanvasNode.addKzgChildOp n).wellFormedB = true :=
  CanvasNode.appendLeafOp_preserves rfl hw

theorem CanvasNode.setGateKindOp_preserves (target : GateKind) {n : CanvasNode}
    (hw : n.wellFormedB = true) :
    (CanvasNode.setGateKindOp target n).wellFormedB = true := by
  cases n with
  | leaf _ => exact hw
  | gate kind cs =>
      have ⟨hne, hlist⟩ : cs.isEmpty = false ∧ CanvasNode.wellFormedListB cs = true := by
        cases kind with
        | notGate | afterGate _ =>
            simp only [CanvasNode.wellFormedB, Bool.and_eq_true, beq_iff_eq] at hw
            refine ⟨?_, hw.2⟩
            cases cs with
            | nil => simp at hw
            | cons _ _ => rfl
        | andGate | orGate =>
            simp only [CanvasNode.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw
            exact hw
        | thresholdGate k =>
            simp only [CanvasNode.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw
            refine ⟨?_, hw.2⟩
            cases cs with
            | nil => simp at hw; omega
            | cons _ _ => rfl
      have hlen1 : 1 ≤ cs.length := by
        cases cs with
        | nil => simp at hne
        | cons _ _ => simp
      cases target with
      | andGate => simp [CanvasNode.setGateKindOp, CanvasNode.wellFormedB, hne, hlist]
      | orGate => simp [CanvasNode.setGateKindOp, CanvasNode.wellFormedB, hne, hlist]
      | notGate =>
          rcases cs with _ | ⟨c, _ | ⟨c2, rest⟩⟩
          · simp at hne
          · simp [CanvasNode.setGateKindOp, CanvasNode.wellFormedB, hlist]
          · simp only [CanvasNode.wellFormedListB, Bool.and_eq_true] at hlist
            simp [CanvasNode.setGateKindOp, CanvasNode.wellFormedB, CanvasNode.wellFormedListB,
              hlist.1, hlist.2.1, hlist.2.2]
      | afterGate d =>
          rcases cs with _ | ⟨c, _ | ⟨c2, rest⟩⟩
          · simp at hne
          · simp [CanvasNode.setGateKindOp, CanvasNode.wellFormedB, hlist]
          · simp only [CanvasNode.wellFormedListB, Bool.and_eq_true] at hlist
            simp [CanvasNode.setGateKindOp, CanvasNode.wellFormedB, CanvasNode.wellFormedListB,
              hlist.1, hlist.2.1, hlist.2.2]
      | thresholdGate k =>
          have hb := clampThreshold_bounds k cs.length hlen1
          simp [CanvasNode.setGateKindOp, CanvasNode.wellFormedB, hb, hlist]

theorem CanvasNode.editAfterDelayOp_preserves (deltaHours : Nat) {n : CanvasNode}
    (hw : n.wellFormedB = true) :
    (CanvasNode.editAfterDelayOp deltaHours n).wellFormedB = true := by
  cases n with
  | leaf _ => exact hw
  | gate kind cs =>
      cases kind with
      | afterGate _ =>
          simpa [CanvasNode.editAfterDelayOp, CanvasNode.wellFormedB] using hw
      | _ => exact hw

theorem CanvasNode.adjustThresholdOp_preserves (delta : Int) {n : CanvasNode}
    (hw : n.wellFormedB = true) :
    (CanvasNode.adjustThresholdOp delta n).wellFormedB = true := by
  cases n with
  | leaf _ => exact hw
  | gate kind cs =>
      cases kind with
      | andGate | orGate | notGate | afterGate _ => exact hw
      | thresholdGate k =>
          simp only [CanvasNode.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw
          have hlen1 : 1 ≤ cs.length := by omega
          simp only [CanvasNode.adjustThresholdOp, CanvasNode.wellFormedB, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨clampThreshold_bounds _ cs.length hlen1, hw.2⟩

theorem CanvasNode.wrapNodeOp_preserves (kind : GateKind) {n : CanvasNode}
    (hw : n.wellFormedB = true) :
    (CanvasNode.wrapNodeOp kind n).wellFormedB = true := by
  cases kind with
  | notGate =>
      simp only [CanvasNode.wrapNodeOp]
      split_ifs <;> simp [CanvasNode.wellFormedB, CanvasNode.wellFormedListB, hw]
  | afterGate _ =>
      simp [CanvasNode.wrapNodeOp, CanvasNode.wellFormedB, CanvasNode.wellFormedListB, hw]
  | andGate | orGate | thresholdGate _ =>
      simp [CanvasNode.wrapNodeOp, CanvasNode.wellFormedB, CanvasNode.wellFormedListB,
        CanvasNode.defaultLeaf, hw]

theorem CanvasNode.wrapWithTimeOp_preserves {n : CanvasNode}
    (hw : n.wellFormedB = true) :
    (CanvasNode.wrapWithTimeOp n).wellFormedB = true := by
  simp [CanvasNode.wrapWithTimeOp, CanvasNode.wellFormedB, CanvasNode.wellFormedListB,
    CanvasNode.defaultTimeLeaf, hw]

theorem CanvasNode.editLeafAtomOp_preserves (atom : EventAtom) {n : CanvasNode}
    (hw : n.wellFormedB = true) :
    (CanvasNode.editLeafAtomOp atom n).wellFormedB = true := by
  cases n with
  | gate _ _ => exact hw
  | leaf _ =>
      cases atom <;> rfl

theorem CanvasNode.deleteChildOrUnwrapOp_preserves (idx : Nat) {n : CanvasNode}
    (hw : n.wellFormedB = true) :
    (CanvasNode.deleteChildOrUnwrapOp idx n).wellFormedB = true := by
  cases n with
  | leaf _ => exact hw
  | gate kind cs =>
      cases kind with
      | notGate | afterGate _ =>
          simp only [CanvasNode.wellFormedB, Bool.and_eq_true, beq_iff_eq] at hw
          rcases cs with _ | ⟨c, _ | _⟩
          · simp at hw
          · simp only [CanvasNode.wellFormedListB, Bool.and_true] at hw
            simpa [CanvasNode.deleteChildOrUnwrapOp] using hw.2
          · simp at hw
      | andGate =>
          simp only [CanvasNode.wellFormedB, Bool.and_eq_true] at hw
          have her := wellFormedListB_eraseIdxList cs idx hw.2
          simp only [CanvasNode.deleteChildOrUnwrapOp]
          rcases hcs' : CanvasNode.eraseIdxList cs idx with _ | ⟨sole, _ | ⟨c2, rest⟩⟩
          · rfl
          · rw [hcs'] at her
            simp only [CanvasNode.wellFormedListB, Bool.and_true] at her
            exact her
          · rw [hcs'] at her
            simp [CanvasNode.wellFormedB, her]
      | orGate =>
          simp only [CanvasNode.wellFormedB, Bool.and_eq_true] at hw
          have her := wellFormedListB_eraseIdxList cs idx hw.2
          simp only [CanvasNode.deleteChildOrUnwrapOp]
          rcases hcs' : CanvasNode.eraseIdxList cs idx with _ | ⟨sole, _ | ⟨c2, rest⟩⟩
          · rfl
          · rw [hcs'] at her
            simp only [CanvasNode.wellFormedListB, Bool.and_true] at her
            exact her
          · rw [hcs'] at her
            simp [CanvasNode.wellFormedB, her]
      | thresholdGate k =>
          simp only [CanvasNode.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw
          have her := wellFormedListB_eraseIdxList cs idx hw.2
          simp only [CanvasNode.deleteChildOrUnwrapOp]
          rcases hcs' : CanvasNode.eraseIdxList cs idx with _ | ⟨sole, _ | ⟨c2, rest⟩⟩
          · rfl
          · rw [hcs'] at her
            simp only [CanvasNode.wellFormedListB, Bool.and_true] at her
            exact her
          · rw [hcs'] at her
            simp only [CanvasNode.wellFormedB, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨clampThreshold_bounds k (sole :: c2 :: rest).length (by simp), her⟩

mutual

/-- Applying any `wellFormedB`-preserving local operator at `path` preserves `wellFormedB` of the
entire `CanvasNode` tree. -/
theorem CanvasNode.modifyAtPath_preserves (op : CanvasNode → CanvasNode)
    (hop : ∀ n, n.wellFormedB = true → (op n).wellFormedB = true) :
    ∀ (path : NodePath) (c : CanvasNode),
      c.wellFormedB = true → (c.modifyAtPath op path).wellFormedB = true
  | [], c, hw => by
      simp only [CanvasNode.modifyAtPath]
      exact hop c hw
  | _ :: _, .leaf _, hw => by
      simp only [CanvasNode.modifyAtPath]
      exact hw
  | idx :: rest, .gate kind cs, hw => by
      simp only [CanvasNode.modifyAtPath]
      cases kind with
      | notGate | afterGate _ =>
          simp only [CanvasNode.wellFormedB, Bool.and_eq_true, beq_iff_eq] at hw ⊢
          have ⟨hlen, hlist⟩ := CanvasNode.modifyListAt_preserves op hop idx rest cs hw.2
          exact ⟨by omega, hlist⟩
      | andGate | orGate =>
          simp only [CanvasNode.wellFormedB, Bool.and_eq_true, Bool.not_eq_true'] at hw ⊢
          have ⟨hlen, hlist⟩ := CanvasNode.modifyListAt_preserves op hop idx rest cs hw.2
          exact ⟨nonEmpty_of_len_eq hw.1 hlen, hlist⟩
      | thresholdGate k =>
          simp only [CanvasNode.wellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
          have ⟨hlen, hlist⟩ := CanvasNode.modifyListAt_preserves op hop idx rest cs hw.2
          exact ⟨⟨hw.1.1, by omega⟩, hlist⟩

/-- Length-preservation and `wellFormedListB`-preservation helper for `modifyListAt`. -/
theorem CanvasNode.modifyListAt_preserves (op : CanvasNode → CanvasNode)
    (hop : ∀ n, n.wellFormedB = true → (op n).wellFormedB = true) :
    ∀ (idx : Nat) (rest : NodePath) (cs : List CanvasNode),
      CanvasNode.wellFormedListB cs = true →
      (CanvasNode.modifyListAt idx op rest cs).length = cs.length ∧
        CanvasNode.wellFormedListB (CanvasNode.modifyListAt idx op rest cs) = true
  | _, _, [], _ => by simp [CanvasNode.modifyListAt, CanvasNode.wellFormedListB]
  | 0, rest, c :: cs, hw => by
      simp only [CanvasNode.wellFormedListB, Bool.and_eq_true] at hw
      simp [CanvasNode.modifyListAt, CanvasNode.wellFormedListB,
        CanvasNode.modifyAtPath_preserves op hop rest c hw.1, hw.2]
  | i + 1, rest, c :: cs, hw => by
      simp only [CanvasNode.wellFormedListB, Bool.and_eq_true] at hw
      have ⟨hlen, hlist⟩ := CanvasNode.modifyListAt_preserves op hop i rest cs hw.2
      simp [CanvasNode.modifyListAt, CanvasNode.wellFormedListB, hlen, hw.1, hlist]

end

theorem CanvasNode.deleteAtPath_preserves (path : NodePath) {root : CanvasNode}
    (hw : root.wellFormedB = true) :
    (root.deleteAtPath path).wellFormedB = true := by
  unfold CanvasNode.deleteAtPath
  cases path.reverse with
  | nil =>
      cases root with
      | leaf _ => exact hw
      | gate kind cs =>
          cases kind with
          | notGate | afterGate _ =>
              rcases cs with _ | ⟨c, _ | _⟩
              · exact hw
              · simp only [CanvasNode.wellFormedB, Bool.and_eq_true,
                  CanvasNode.wellFormedListB, Bool.and_true] at hw
                exact hw.2
              · exact hw
          | _ => exact hw
  | cons childIdx revParent =>
      exact CanvasNode.modifyAtPath_preserves (CanvasNode.deleteChildOrUnwrapOp childIdx)
        (fun _ hn ↦ CanvasNode.deleteChildOrUnwrapOp_preserves childIdx hn)
        revParent.reverse root hw

/-- `normalizeSelection` always yields a valid path resolving inside `canvas`. -/
theorem EditorState.normalizeSelection_isSome (canvas : CanvasNode) (sel : NodePath) :
    (canvas.nodeAt? (EditorState.normalizeSelection canvas sel)).isSome = true := by
  unfold EditorState.normalizeSelection
  split_ifs with h
  · exact h
  · rfl

/-- Updating a saved policy entry with a well-formed `pol` preserves library well-formedness. -/
theorem EditorState.syncSavedPolicyList_preserves (pid : String) {pol : Policy}
    (hpol : pol.WellFormed) :
    ∀ (sps : List SavedPolicy),
      (∀ sp ∈ sps, sp.policy.WellFormed) →
      ∀ sp ∈ EditorState.syncSavedPolicyList pid pol sps, sp.policy.WellFormed
  | [], _ => by simp [EditorState.syncSavedPolicyList]
  | head :: tail, hall => by
      intro x hx
      simp only [EditorState.syncSavedPolicyList] at hx
      split_ifs at hx with heq
      · rcases List.mem_cons.mp hx with rfl | htail
        · exact hpol
        · exact hall x (List.mem_cons_of_mem head htail)
      · rcases List.mem_cons.mp hx with rfl | htail
        · exact hall x List.mem_cons_self
        · exact EditorState.syncSavedPolicyList_preserves pid hpol tail
            (fun y hy ↦ hall y (List.mem_cons_of_mem head hy)) x htail

/-- Renaming a saved policy entry preserves library well-formedness. -/
theorem EditorState.renameSavedPolicyList_preserves (pid newTitle : String) :
    ∀ (sps : List SavedPolicy),
      (∀ sp ∈ sps, sp.policy.WellFormed) →
      ∀ sp ∈ EditorState.renameSavedPolicyList pid newTitle sps, sp.policy.WellFormed
  | [], _ => by simp [EditorState.renameSavedPolicyList]
  | head :: tail, hall => by
      intro x hx
      simp only [EditorState.renameSavedPolicyList] at hx
      split_ifs at hx with heq
      · rcases List.mem_cons.mp hx with rfl | htail
        · exact hall head List.mem_cons_self
        · exact hall x (List.mem_cons_of_mem head htail)
      · rcases List.mem_cons.mp hx with rfl | htail
        · exact hall x List.mem_cons_self
        · exact EditorState.renameSavedPolicyList_preserves pid newTitle tail
            (fun y hy ↦ hall y (List.mem_cons_of_mem head hy)) x htail

/-- Updating an instance's policy with a well-formed `pol` preserves instance well-formedness. -/
theorem EditorState.syncInstanceList_preserves (iid : String) {pol : Policy}
    (hpol : pol.WellFormed) :
    ∀ (insts : List PolicyInstance),
      (∀ i ∈ insts, i.policy.WellFormed) →
      ∀ i ∈ EditorState.syncInstanceList iid pol insts, i.policy.WellFormed
  | [], _ => by simp [EditorState.syncInstanceList]
  | head :: tail, hall => by
      intro x hx
      simp only [EditorState.syncInstanceList] at hx
      split_ifs at hx with heq
      · rcases List.mem_cons.mp hx with rfl | htail
        · exact hpol
        · exact hall x (List.mem_cons_of_mem head htail)
      · rcases List.mem_cons.mp hx with rfl | htail
        · exact hall x List.mem_cons_self
        · exact EditorState.syncInstanceList_preserves iid hpol tail
            (fun y hy ↦ hall y (List.mem_cons_of_mem head hy)) x htail

/-- Renaming an instance preserves `policyInstances` well-formedness. -/
theorem EditorState.renameInstanceList_preserves (iid newName : String) :
    ∀ (insts : List PolicyInstance),
      (∀ i ∈ insts, i.policy.WellFormed) →
      ∀ i ∈ EditorState.renameInstanceList iid newName insts, i.policy.WellFormed
  | [], _ => by simp [EditorState.renameInstanceList]
  | head :: tail, hall => by
      intro x hx
      simp only [EditorState.renameInstanceList] at hx
      split_ifs at hx with heq
      · rcases List.mem_cons.mp hx with rfl | htail
        · exact hall head List.mem_cons_self
        · exact hall x (List.mem_cons_of_mem head htail)
      · rcases List.mem_cons.mp hx with rfl | htail
        · exact hall x List.mem_cons_self
        · exact EditorState.renameInstanceList_preserves iid newName tail
            (fun y hy ↦ hall y (List.mem_cons_of_mem head hy)) x htail

/-- `applyDesignerCanvas` preserves `WellFormedEditor` whenever `c'.WellFormed`. -/
theorem EditorState.applyDesignerCanvas_preserves (s : EditorState) {c' : CanvasNode}
    (selHint : NodePath) (hs : WellFormedEditor s) (hc' : c'.WellFormed) :
    WellFormedEditor (s.applyDesignerCanvas c' selHint) := by
  obtain ⟨_, _, hlock, hsaved, hinsts⟩ := hs
  have hpol' : c'.toPolicy.WellFormed := CanvasNode.toPolicy_wellFormed hc'
  unfold EditorState.applyDesignerCanvas WellFormedEditor
  dsimp only
  exact ⟨hc', EditorState.normalizeSelection_isSome c' selHint, hlock,
    EditorState.syncSavedPolicyList_preserves s.activePolicyId hpol' s.savedPolicies hsaved,
    hinsts⟩

/-- `setCanvasElapsedDuration` preserves `CanvasNode.WellFormed`. -/
theorem EditorState.setCanvasElapsedDuration_preserves (cleanD : Nat) (n : CanvasNode)
    (hn : n.WellFormed) :
    (EditorState.setCanvasElapsedDuration cleanD n).WellFormed := by
  cases n with
  | leaf _ => rfl
  | gate kind cs =>
      cases kind with
      | afterGate _ =>
          cases cs with
          | nil => rfl
          | cons c rest =>
              cases rest with
              | nil =>
                  unfold EditorState.setCanvasElapsedDuration
                  exact hn
              | cons _ _ => rfl
      | _ => rfl

/-- `curTimelockCanvas` is well-formed whenever `WellFormedEditor s` holds. -/
theorem EditorState.curTimelockCanvas_wellFormed (s : EditorState) (hs : WellFormedEditor s) :
    s.curTimelockCanvas.WellFormed :=
  hs.1

/-- `applyTimelockCanvasUpdate` preserves `WellFormedEditor` whenever `newCanvas.WellFormed`. -/
theorem EditorState.applyTimelockCanvasUpdate_preserves (s : EditorState)
    {newCanvas : CanvasNode} (newTrigInstId : String)
    (hs : WellFormedEditor s) (hnew : newCanvas.WellFormed) :
    WellFormedEditor (s.applyTimelockCanvasUpdate newCanvas newTrigInstId) := by
  obtain ⟨hcwf, hsel, hlock, hsaved, hinsts⟩ := hs
  have hpol' : newCanvas.toPolicy.WellFormed := CanvasNode.toPolicy_wellFormed hnew
  unfold EditorState.applyTimelockCanvasUpdate
  dsimp only
  by_cases hpol1 : (s.activePolicyId == "timelock" || s.activePolicyId == "relative_time") = true
  · simp only [hpol1, ↓reduceIte]
    unfold WellFormedEditor
    dsimp only
    refine ⟨hnew, rfl, hnew, hsaved, ?_⟩
    split_ifs
    · exact hinsts
    · exact EditorState.syncInstanceList_preserves
        s.activeInstanceId hpol' s.policyInstances hinsts
  · simp only [hpol1, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩

/-- `defaultNewPolicy` is well-formed. -/
theorem defaultNewPolicy_wellFormed : defaultNewPolicy.WellFormed := by
  decide

/-- Every starter template in `starterPolicies` is well-formed. -/
theorem starterPolicies_wellFormed {p : SavedPolicy} (hmem : p ∈ starterPolicies) :
    p.policy.WellFormed := by
  have hall : starterPolicies.all (fun sp ↦ sp.policy.wellFormedB) = true := by decide
  exact List.all_eq_true.mp hall p hmem

/-- Every starter instance in `starterInstances` is well-formed. -/
theorem starterInstances_wellFormed {i : PolicyInstance} (hmem : i ∈ starterInstances) :
    i.policy.WellFormed := by
  have hall : starterInstances.all (fun inst ↦ inst.policy.wellFormedB) = true := by decide
  exact List.all_eq_true.mp hall i hmem

/-- Initial studio state satisfies `WellFormedEditor`. -/
theorem initialEditorState_wellFormed : WellFormedEditor initialEditorState :=
  ⟨by decide, rfl, by decide,
    fun _ hp ↦ starterPolicies_wellFormed hp,
    fun _ hi ↦ starterInstances_wellFormed hi⟩

/-- **MVU State Invariant Theorem**: Every `UIAction` preserves `WellFormedEditor`. -/
theorem update_preserves_wellFormed (s : EditorState) (act : UIAction)
    (hs : WellFormedEditor s) :
    WellFormedEditor (s.update act) := by
  obtain ⟨hcwf, hsel, hlock, hsaved, hinsts⟩ := hs
  cases act with
  | setTab _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | selectSavedPolicy pid =>
      simp only [EditorState.update]
      cases hfind : s.savedPolicies.find? (fun p ↦ p.id == pid) with
      | none => exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
      | some sp =>
          have hmemP : sp ∈ s.savedPolicies := List.mem_of_find?_eq_some hfind
          have hspWf := CanvasNode.ofPolicy_wellFormedB sp.policy (hsaved sp hmemP)
          exact ⟨hspWf, rfl, hspWf, hsaved, hinsts⟩
  | createNewPolicy _ =>
      simp only [EditorState.update]
      have hnewCanvas : (CanvasNode.ofPolicy defaultNewPolicy).WellFormed :=
        CanvasNode.ofPolicy_wellFormedB defaultNewPolicy defaultNewPolicy_wellFormed
      refine ⟨hnewCanvas, rfl, hnewCanvas, ?_, hinsts⟩
      intro sp hsp
      rcases List.mem_append.mp hsp with hold | hnew
      · exact hsaved sp hold
      · rw [List.mem_singleton] at hnew
        subst hnew
        exact defaultNewPolicy_wellFormed
  | renameActivePolicy _ =>
      simp only [EditorState.update]
      exact ⟨hcwf, hsel, hlock,
        EditorState.renameSavedPolicyList_preserves _ _ s.savedPolicies hsaved, hinsts⟩
  | toggleStructureMode =>
      simp only [EditorState.update]
      split_ifs
      · exact ⟨hcwf, rfl, hlock, hsaved, hinsts⟩
      · cases hfind : s.savedPolicies.find? (fun p ↦ p.id == s.activePolicyId) with
        | some sp =>
            have hmemP : sp ∈ s.savedPolicies := List.mem_of_find?_eq_some hfind
            exact ⟨CanvasNode.ofPolicy_wellFormedB sp.policy (hsaved sp hmemP),
              rfl, hlock, hsaved, hinsts⟩
        | none =>
            exact ⟨hcwf, rfl, hlock, hsaved, hinsts⟩
  | selectPolicyInstance iid =>
      simp only [EditorState.update]
      split_ifs
      · cases hfind : s.savedPolicies.find? (fun p ↦ p.id == s.activePolicyId) with
        | some sp =>
            have hmemP : sp ∈ s.savedPolicies := List.mem_of_find?_eq_some hfind
            exact ⟨CanvasNode.ofPolicy_wellFormedB sp.policy (hsaved sp hmemP),
              rfl, hlock, hsaved, hinsts⟩
        | none =>
            exact ⟨hcwf, rfl, hlock, hsaved, hinsts⟩
      · cases hfi : s.policyInstances.find? (fun i ↦ i.id == iid) with
        | none => exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        | some inst =>
            dsimp only
            have hmem : inst ∈ s.policyInstances := List.mem_of_find?_eq_some hfi
            exact ⟨CanvasNode.ofPolicy_wellFormedB inst.policy (hinsts inst hmem),
              rfl, hlock, hsaved, hinsts⟩
  | createPolicyInstance _ =>
      simp only [EditorState.update]
      have hpolWf := CanvasNode.toPolicy_wellFormed hcwf
      refine ⟨hcwf, rfl, hcwf, hsaved, ?_⟩
      intro inst hi
      rcases List.mem_append.mp hi with hold | hnew
      · exact hinsts inst hold
      · rw [List.mem_singleton] at hnew
        subst hnew
        exact hpolWf
  | renamePolicyInstance rawName =>
      simp only [EditorState.update]
      have hpolWf : s.canvas.toPolicy.WellFormed := CanvasNode.toPolicy_wellFormed hcwf
      have hsync :=
        EditorState.syncInstanceList_preserves s.activeInstanceId hpolWf s.policyInstances hinsts
      by_cases hemp : s.activeInstanceId.isEmpty = true
      · simp only [hemp, ↓reduceIte]
        exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        unfold WellFormedEditor
        dsimp only
        refine ⟨hcwf, hsel, ?_, hsaved, ?_⟩
        · split_ifs
          · exact hcwf
          · exact hlock
        · split_ifs
          · exact hsync
          · exact EditorState.renameInstanceList_preserves _ _ _ hsync
  | updateInstanceLeaf path atom =>
      simp only [EditorState.update]
      let cEdited := s.canvas.modifyAtPath (CanvasNode.editLeafAtomOp atom) path
      have hc' : cEdited.WellFormed :=
        CanvasNode.modifyAtPath_preserves (CanvasNode.editLeafAtomOp atom)
          (fun _ hn ↦ CanvasNode.editLeafAtomOp_preserves atom hn) path s.canvas hcwf
      have hpol' : cEdited.toPolicy.WellFormed := CanvasNode.toPolicy_wellFormed hc'
      unfold WellFormedEditor
      dsimp only
      refine ⟨hc', EditorState.normalizeSelection_isSome cEdited path, ?_, hsaved, ?_⟩
      · split_ifs
        · exact hc'
        · exact hlock
      · split_ifs
        · exact hinsts
        · exact EditorState.syncInstanceList_preserves
            s.activeInstanceId hpol' s.policyInstances hinsts
  | updateInstanceAfter path deltaHours =>
      simp only [EditorState.update]
      let cEdited := s.canvas.modifyAtPath (CanvasNode.editAfterDelayOp deltaHours) path
      have hc' : cEdited.WellFormed :=
        CanvasNode.modifyAtPath_preserves (CanvasNode.editAfterDelayOp deltaHours)
          (fun _ hn ↦ CanvasNode.editAfterDelayOp_preserves deltaHours hn) path s.canvas hcwf
      have hpol' : cEdited.toPolicy.WellFormed := CanvasNode.toPolicy_wellFormed hc'
      unfold WellFormedEditor
      dsimp only
      refine ⟨hc', EditorState.normalizeSelection_isSome cEdited path, ?_, hsaved, ?_⟩
      · split_ifs
        · exact hc'
        · exact hlock
      · split_ifs
        · exact hinsts
        · exact EditorState.syncInstanceList_preserves
            s.activeInstanceId hpol' s.policyInstances hinsts
  | setElapsedDuration deltaMinutes =>
      simp only [EditorState.update]
      let sMarked :=
        { s with selectedFeedPaths := EditorState.addEditedPath [] s.selectedFeedPaths }
      have hs0 : WellFormedEditor sMarked := ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
      have hcur := EditorState.curTimelockCanvas_wellFormed s ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
      exact EditorState.applyTimelockCanvasUpdate_preserves sMarked s.elapsedTriggerInstId hs0
        (EditorState.setCanvasElapsedDuration_preserves (max 1 deltaMinutes) _ hcur)
  | setElapsedTriggerType tplId =>
      simp only [EditorState.update]
      generalize
        (if s.selectedFeedPaths.contains [] = true then ([[]] : List NodePath) else []) = kept
      let hs0 : WellFormedEditor { s with selectedFeedPaths := kept, editedValuePaths := [] } :=
        ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
      split_ifs
      · exact EditorState.applyTimelockCanvasUpdate_preserves _ "" hs0 rfl
      · exact EditorState.applyTimelockCanvasUpdate_preserves _ "" hs0 rfl
      · exact EditorState.applyTimelockCanvasUpdate_preserves _ "" hs0 rfl
      · exact EditorState.applyTimelockCanvasUpdate_preserves _ "" hs0 rfl
      · exact EditorState.applyTimelockCanvasUpdate_preserves _ "" hs0 rfl
      · exact EditorState.applyTimelockCanvasUpdate_preserves _ "" hs0 rfl
      · cases hfi : s.policyInstances.find? (fun i ↦ i.templateId != "timelock") with
        | some ti =>
            dsimp only
            have hti := CanvasNode.ofPolicy_wellFormedB ti.policy
              (hinsts ti (List.mem_of_find?_eq_some hfi))
            have hgate :
                (CanvasNode.gate
                  (.afterGate (EditorState.extractCanvasElapsedMinutes s.curTimelockCanvas))
                  [CanvasNode.ofPolicy ti.policy]).WellFormed := by
              simpa [CanvasNode.WellFormed, CanvasNode.wellFormedB,
                CanvasNode.wellFormedListB] using hti
            exact EditorState.applyTimelockCanvasUpdate_preserves _ ti.id hs0 hgate
        | none =>
            dsimp only
            exact EditorState.applyTimelockCanvasUpdate_preserves _ "" hs0 rfl
      · cases hfi : s.policyInstances.find?
            (fun i ↦ i.templateId == tplId && i.templateId != "timelock") with
        | some ti =>
            dsimp only
            have hti := CanvasNode.ofPolicy_wellFormedB ti.policy
              (hinsts ti (List.mem_of_find?_eq_some hfi))
            have hgate :
                (CanvasNode.gate
                  (.afterGate (EditorState.extractCanvasElapsedMinutes s.curTimelockCanvas))
                  [CanvasNode.ofPolicy ti.policy]).WellFormed := by
              simpa [CanvasNode.WellFormed, CanvasNode.wellFormedB,
                CanvasNode.wellFormedListB] using hti
            exact EditorState.applyTimelockCanvasUpdate_preserves _ ti.id hs0 hgate
        | none =>
            dsimp only
            exact EditorState.applyTimelockCanvasUpdate_preserves _ "" hs0 rfl
  | setElapsedTriggerInstance trigInstId =>
      simp only [EditorState.update]
      let hs0 : WellFormedEditor s := ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
      split_ifs
      · exact EditorState.applyTimelockCanvasUpdate_preserves s "" hs0 rfl
      · cases hfi : s.policyInstances.find?
            (fun i ↦ i.id == trigInstId && i.templateId != "timelock") with
        | some ti =>
            dsimp only
            have hti := CanvasNode.ofPolicy_wellFormedB ti.policy
              (hinsts ti (List.mem_of_find?_eq_some hfi))
            have hgate :
                (CanvasNode.gate
                  (.afterGate (EditorState.extractCanvasElapsedMinutes s.curTimelockCanvas))
                  [CanvasNode.ofPolicy ti.policy]).WellFormed := by
              simpa [CanvasNode.WellFormed, CanvasNode.wellFormedB,
                CanvasNode.wellFormedListB] using hti
            exact EditorState.applyTimelockCanvasUpdate_preserves s ti.id hs0 hgate
        | none =>
            dsimp only
            exact EditorState.applyTimelockCanvasUpdate_preserves s "" hs0 rfl
  | setElapsedTriggerAtom atom negated =>
      cases atom <;> cases negated <;> simp only [EditorState.update] <;>
        exact EditorState.applyTimelockCanvasUpdate_preserves _ ""
          ⟨hcwf, hsel, hlock, hsaved, hinsts⟩ rfl
  | usePolicyToLock =>
      simp only [EditorState.update]
      cases hfi : s.policyInstances.find? (fun i ↦ i.id == s.activeInstanceId) with
      | some inst =>
          dsimp only
          have hmem : inst ∈ s.policyInstances := List.mem_of_find?_eq_some hfi
          exact ⟨hcwf, hsel,
            CanvasNode.ofPolicy_wellFormedB inst.policy (hinsts inst hmem),
            hsaved, hinsts⟩
      | none =>
          dsimp only
          split_ifs
          · exact ⟨hcwf, hsel, hcwf, hsaved, hinsts⟩
          · have hpolWf : s.canvas.toPolicy.WellFormed := CanvasNode.toPolicy_wellFormed hcwf
            refine ⟨hcwf, hsel, hcwf, hsaved, ?_⟩
            intro inst hi
            rcases List.mem_append.mp hi with hold | hnew
            · exact hinsts inst hold
            · rw [List.mem_singleton] at hnew
              subst hnew
              exact hpolWf
  | selectNode path =>
      simp only [EditorState.update]
      exact ⟨hcwf, EditorState.normalizeSelection_isSome s.canvas path, hlock, hsaved, hinsts⟩
  | closeEditor =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | addChildLeaf path =>
      exact EditorState.applyDesignerCanvas_preserves s path ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        (CanvasNode.modifyAtPath_preserves CanvasNode.addChildOp
          (fun _ hn ↦ CanvasNode.addChildOp_preserves hn) path s.canvas hcwf)
  | addTimeChild path =>
      exact EditorState.applyDesignerCanvas_preserves s path ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        (CanvasNode.modifyAtPath_preserves CanvasNode.addTimeChildOp
          (fun _ hn ↦ CanvasNode.addTimeChildOp_preserves hn) path s.canvas hcwf)
  | addSnarkChild path =>
      exact EditorState.applyDesignerCanvas_preserves s path ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        (CanvasNode.modifyAtPath_preserves CanvasNode.addSnarkChildOp
          (fun _ hn ↦ CanvasNode.addSnarkChildOp_preserves hn) path s.canvas hcwf)
  | addPubWitnessChild path =>
      exact EditorState.applyDesignerCanvas_preserves s path ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        (CanvasNode.modifyAtPath_preserves CanvasNode.addPubWitnessChildOp
          (fun _ hn ↦ CanvasNode.addPubWitnessChildOp_preserves hn) path s.canvas hcwf)
  | addKzgChild path =>
      exact EditorState.applyDesignerCanvas_preserves s path ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        (CanvasNode.modifyAtPath_preserves CanvasNode.addKzgChildOp
          (fun _ hn ↦ CanvasNode.addKzgChildOp_preserves hn) path s.canvas hcwf)
  | setGateKind path kind =>
      exact EditorState.applyDesignerCanvas_preserves s path ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        (CanvasNode.modifyAtPath_preserves (CanvasNode.setGateKindOp kind)
          (fun _ hn ↦ CanvasNode.setGateKindOp_preserves kind hn) path s.canvas hcwf)
  | adjustThreshold path delta =>
      exact EditorState.applyDesignerCanvas_preserves s path ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        (CanvasNode.modifyAtPath_preserves (CanvasNode.adjustThresholdOp delta)
          (fun _ hn ↦ CanvasNode.adjustThresholdOp_preserves delta hn) path s.canvas hcwf)
  | wrapNode path kind =>
      exact EditorState.applyDesignerCanvas_preserves s path ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        (CanvasNode.modifyAtPath_preserves (CanvasNode.wrapNodeOp kind)
          (fun _ hn ↦ CanvasNode.wrapNodeOp_preserves kind hn) path s.canvas hcwf)
  | wrapWithTime path =>
      exact EditorState.applyDesignerCanvas_preserves s path ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        (CanvasNode.modifyAtPath_preserves CanvasNode.wrapWithTimeOp
          (fun _ hn ↦ CanvasNode.wrapWithTimeOp_preserves hn) path s.canvas hcwf)
  | deleteNode path =>
      exact EditorState.applyDesignerCanvas_preserves s path.dropLast
        ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        (CanvasNode.deleteAtPath_preserves path hcwf)
  | updateLeaf path atom =>
      exact EditorState.applyDesignerCanvas_preserves s path ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
        (CanvasNode.modifyAtPath_preserves (CanvasNode.editLeafAtomOp atom)
          (fun _ hn ↦ CanvasNode.editLeafAtomOp_preserves atom hn) path s.canvas hcwf)
  | selectSecretInstance iid =>
      simp only [EditorState.update]
      cases hfi : s.policyInstances.find? (fun i ↦ i.id == iid) with
      | none => exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
      | some inst =>
          dsimp only
          have hmem : inst ∈ s.policyInstances := List.mem_of_find?_eq_some hfi
          exact ⟨hcwf, hsel,
            CanvasNode.ofPolicy_wellFormedB inst.policy (hinsts inst hmem),
            hsaved, hinsts⟩
  | selectLockPolicy pid =>
      simp only [EditorState.update]
      cases hfind : s.savedPolicies.find? (fun p ↦ p.id == pid) with
      | none => exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
      | some sp =>
          dsimp only
          cases hfi : s.policyInstances.find? (fun i ↦ i.templateId == sp.id) with
          | some inst =>
              have hmemI : inst ∈ s.policyInstances := List.mem_of_find?_eq_some hfi
              exact ⟨hcwf, hsel,
                CanvasNode.ofPolicy_wellFormedB inst.policy (hinsts inst hmemI),
                hsaved, hinsts⟩
          | none =>
              have hmemP : sp ∈ s.savedPolicies := List.mem_of_find?_eq_some hfind
              exact ⟨hcwf, hsel,
                CanvasNode.ofPolicy_wellFormedB sp.policy (hsaved sp hmemP),
                hsaved, hinsts⟩
  | instantiateLockLeaf path atom =>
      simp only [EditorState.update]
      exact ⟨hcwf, hsel,
        CanvasNode.modifyAtPath_preserves (CanvasNode.editLeafAtomOp atom)
          (fun _ hn ↦ CanvasNode.editLeafAtomOp_preserves atom hn) path s.lockCanvas hlock,
        hsaved, hinsts⟩
  | instantiateLockAfter path deltaHours =>
      simp only [EditorState.update]
      exact ⟨hcwf, hsel,
        CanvasNode.modifyAtPath_preserves (CanvasNode.editAfterDelayOp deltaHours)
          (fun _ hn ↦ CanvasNode.editAfterDelayOp_preserves deltaHours hn) path s.lockCanvas hlock,
        hsaved, hinsts⟩
  | setSecretNameDraft _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | setSecretDraft _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | sealSecret coins =>
      simp only [EditorState.update]
      cases execDepositWithCoins s.oracles s.kzgParams s.kzgEntries
          ((if (!s.lockInstanceId.isEmpty) = true then s.lockCanvas
            else s.canvas).toPolicy.resolveNow s.currentTime) _ coins <;>
        exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | seedDemoSecrets _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | toggleLedgerPolicy _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | stepWorld _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | stepWorldBy _ _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | tickWorld =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | toggleClockPause =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | replayWorld =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | resetWorld _ _ _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | publishCustomRecord _ _ _ _ _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | commitValues _ _ _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | commitNamedValues _ _ _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | setCommitmentMatch _ _ _ negated _ =>
      simp only [EditorState.update]
      cases negated <;> exact ⟨rfl, rfl, rfl, hsaved, hinsts⟩
  | openCommitment pid _ =>
      simp only [EditorState.update]
      cases s.kzgEntries.find? (·.id == pid) <;>
        exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | registerAuthority _ _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | registerZkConstraint _ _ _ _ _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | registerPubWitness _ _ _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | emitWorldEventsNow _ =>
      exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
  | switchLeafFeed path atom _ =>
      simp only [EditorState.update]
      let cEdited := s.canvas.modifyAtPath (CanvasNode.editLeafAtomOp atom) path
      have hc' : cEdited.WellFormed :=
        CanvasNode.modifyAtPath_preserves (CanvasNode.editLeafAtomOp atom)
          (fun _ hn ↦ CanvasNode.editLeafAtomOp_preserves atom hn) path s.canvas hcwf
      have hpol' : cEdited.toPolicy.WellFormed := CanvasNode.toPolicy_wellFormed hc'
      unfold WellFormedEditor
      dsimp only
      refine ⟨hc', EditorState.normalizeSelection_isSome cEdited path, ?_, hsaved, ?_⟩
      · split_ifs
        · exact hc'
        · exact hlock
      · split_ifs
        · exact hinsts
        · exact EditorState.syncInstanceList_preserves
            s.activeInstanceId hpol' s.policyInstances hinsts
  | switchElapsedTriggerFeed atom negated =>
      simp only [EditorState.update]
      have hsClean :
          ∀ b : Bool,
            WellFormedEditor
              (let feeds := EditorState.addEditedPath [0, 0]
                (EditorState.addEditedPath [0] s.selectedFeedPaths)
              if b then { s with selectedFeedPaths := feeds }
              else { s with selectedFeedPaths := feeds, editedValuePaths := [] }) := by
        intro b; cases b <;> exact ⟨hcwf, hsel, hlock, hsaved, hinsts⟩
      refine EditorState.applyTimelockCanvasUpdate_preserves _ "" (hsClean _) ?_
      split_ifs <;> rfl

end VeriDisclose.UI
