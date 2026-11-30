/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ConDiS.Policy.Semantics

/-!
# Share Trees Aligned with Monotone Policies

Defines the pure `ShareTree α` container and flattening/unflattening operations shared by both
the `VCVio` secret-sharing proofs (`ConDiS.SecretSharing`) and the standalone executable
runtime (`ConDiS.Exec`).
-/

@[expose] public section

namespace ConDiS

/-- Tree of values aligned with the syntactic structure of a `MonotonePolicy`. -/
inductive ShareTree (α : Type) where
  /-- Leaf carrying a signed literal label and a payload of type `α`. -/
  | leaf (lit : SignedLit) (val : α)
  /-- Conjunction node over child share trees. -/
  | all (children : List (ShareTree α))
  /-- Disjunction node over child share trees. -/
  | any (children : List (ShareTree α))
  /-- Threshold node requiring `k` reconstructed child values. -/
  | thresh (k : Nat) (children : List (ShareTree α))
  deriving Repr, Inhabited

mutual

/-- Structural decidable equality for `ShareTree α`. -/
def ShareTree.decEq {α : Type} [DecidableEq α] : (a b : ShareTree α) → Decidable (a = b)
  | .leaf lx vx, .leaf ly vy =>
      match _root_.decEq lx ly, _root_.decEq vx vy with
      | isTrue hl, isTrue hv => isTrue (by rw [hl, hv])
      | isFalse hl, _ => isFalse (by intro heq; injection heq with hl' _; exact hl hl')
      | _, isFalse hv => isFalse (by intro heq; injection heq with _ hv'; exact hv hv')
  | .all xs, .all ys =>
      match ShareTree.decEqList xs ys with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
  | .any xs, .any ys =>
      match ShareTree.decEqList xs ys with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
  | .thresh kx xs, .thresh ky ys =>
      match _root_.decEq kx ky, ShareTree.decEqList xs ys with
      | isTrue hk, isTrue hxs => isTrue (by rw [hk, hxs])
      | isFalse hk, _ => isFalse (by intro heq; injection heq with hk' _; exact hk hk')
      | _, isFalse hxs => isFalse (by intro heq; injection heq with _ hxs'; exact hxs hxs')
  | .leaf _ _, .all _ | .leaf _ _, .any _ | .leaf _ _, .thresh _ _
  | .all _, .leaf _ _ | .all _, .any _ | .all _, .thresh _ _
  | .any _, .leaf _ _ | .any _, .all _ | .any _, .thresh _ _
  | .thresh _ _, .leaf _ _ | .thresh _ _, .all _ | .thresh _ _, .any _ =>
      isFalse (by intro heq; nomatch heq)

/-- Structural decidable equality for `List (ShareTree α)`. -/
def ShareTree.decEqList {α : Type} [DecidableEq α] :
    (xs ys : List (ShareTree α)) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
      match ShareTree.decEq x y, ShareTree.decEqList xs ys with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (by intro heq; injection heq with h1' _; exact h1 h1')
      | _, isFalse h2 => isFalse (by intro heq; injection heq with _ h2'; exact h2 h2')
  | [], _ :: _ => isFalse (by intro heq; nomatch heq)
  | _ :: _, [] => isFalse (by intro heq; nomatch heq)

end

instance {α : Type} [DecidableEq α] : DecidableEq (ShareTree α) := ShareTree.decEq

namespace ShareTree

mutual

/-- Extract the underlying `MonotonePolicy` skeleton of a `ShareTree`. -/
def skeleton {α : Type} : ShareTree α → MonotonePolicy
  | .leaf lit _ => .lit lit
  | .all cs => .all (skeletonList cs)
  | .any cs => .any (skeletonList cs)
  | .thresh k cs => .thresh k (skeletonList cs)

/-- Extract skeletons for a list of child share trees. -/
def skeletonList {α : Type} : List (ShareTree α) → List MonotonePolicy
  | [] => []
  | t :: ts => skeleton t :: skeletonList ts

end

mutual

/-- Flatten leaf `(SignedLit, α)` pairs in left-to-right depth-first order. -/
def flattenLeaves {α : Type} : ShareTree α → List (SignedLit × α)
  | .leaf lit v => [(lit, v)]
  | .all cs => flattenLeavesList cs
  | .any cs => flattenLeavesList cs
  | .thresh _ cs => flattenLeavesList cs

/-- Flatten leaves across a list of child share trees. -/
def flattenLeavesList {α : Type} : List (ShareTree α) → List (SignedLit × α)
  | [] => []
  | t :: ts => flattenLeaves t ++ flattenLeavesList ts

end

mutual

/-- Masked share tree for a literal authorization predicate. Each authorized leaf retains
its share. Every other leaf carries `none`. The shape and all literal labels are public. -/
-- ANCHOR: mask
def mask {α : Type} (auth : SignedLit → Bool) : ShareTree α → ShareTree (Option α)
  | .leaf lit v => .leaf lit (if auth lit then some v else none)
  | .all cs => .all (maskList auth cs)
  | .any cs => .any (maskList auth cs)
  | .thresh k cs => .thresh k (maskList auth cs)
-- ANCHOR_END: mask

/-- Apply `mask` across a list of child share trees. -/
def maskList {α : Type} (auth : SignedLit → Bool) :
    List (ShareTree α) → List (ShareTree (Option α))
  | [] => []
  | t :: ts => mask auth t :: maskList auth ts

end

end ShareTree

namespace MonotonePolicy

mutual

/-- Populate the leaves of a `MonotonePolicy` sequentially from a flat list `vals`, returning
the populated `ShareTree` and any unconsumed tail. -/
def fillLeavesAux {α : Type} : MonotonePolicy → List α → Option (ShareTree α × List α)
  | .lit l, v :: rest => some (.leaf l v, rest)
  | .lit _, [] => none
  | .all ps, vals => do
      let (cs, rest) ← fillLeavesListAux ps vals
      some (.all cs, rest)
  | .any ps, vals => do
      let (cs, rest) ← fillLeavesListAux ps vals
      some (.any cs, rest)
  | .thresh k ps, vals => do
      let (cs, rest) ← fillLeavesListAux ps vals
      some (.thresh k cs, rest)

/-- Populate leaves across a list of monotone sub-policies. -/
def fillLeavesListAux {α : Type} :
    List MonotonePolicy → List α → Option (List (ShareTree α) × List α)
  | [], vals => some ([], vals)
  | p :: ps, vals => do
      let (t, vals') ← fillLeavesAux p vals
      let (ts, rest) ← fillLeavesListAux ps vals'
      some (t :: ts, rest)

end

/-- Reassemble a `ShareTree α` from `mp` and an exact-length flat list of leaf values. -/
def unflattenShares {α : Type} (mp : MonotonePolicy) (vals : List α) : Option (ShareTree α) :=
  match mp.fillLeavesAux vals with
  | some (t, []) => some t
  | _ => none

end MonotonePolicy

end ConDiS
