/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ConDiS.Policy.Syntax

/-!
# Policy evaluation and compilation

A consistent list of signed literals assigns each atom one of three values. A positive or
negative literal settles the atom as true or false. An atom with neither literal is unknown.
Negation fixes the unknown value.

The positive and negative translations of a policy are monotone formulas over signed literals.
For a well-formed policy and consistent evidence, they recognize exactly the true and false
outcomes of three-valued evaluation, respectively (`Policy.satisfied_toNNF_dual_iff`).
-/

@[expose] public section

namespace ConDiS

/-- Strong Kleene three-valued epistemic truth value for real-world events. -/
inductive TriVal where
  /-- Event is attested `true` (or compound policy is provably satisfied). -/
  | true
  /-- Event is attested `false` (or compound policy is provably refuted). -/
  | false
  /-- Event lacks a decisive attestation so far. -/
  | unknown
  deriving DecidableEq, Repr, Inhabited

namespace TriVal

/-- Strong Kleene negation: swaps `true` and `false`, preserving `unknown`. -/
-- ANCHOR: not
def not : TriVal → TriVal
  | .true => .false
  | .false => .true
  | .unknown => .unknown
-- ANCHOR_END: not

/-- Information-order comparison: `u.leInfo v` holds when `u = .unknown` or `u = v`. -/
def leInfo (u v : TriVal) : Bool :=
  match u, v with
  | .unknown, _ => Bool.true
  | .true, .true => Bool.true
  | .false, .false => Bool.true
  | _, _ => Bool.false

/-- Count occurrences of a target `TriVal` in a list. -/
def countVal (target : TriVal) : List TriVal → Nat
  | [] => 0
  | v :: vs => (if v == target then 1 else 0) + countVal target vs

end TriVal

/-- A list of signed oracle literals is *consistent* if no event atom is attested both `true`
and `false`. -/
def Consistent (E : List SignedLit) : Prop :=
  ∀ a : EventAtom, ¬ ({ atom := a, expected := Bool.true } ∈ E ∧
    { atom := a, expected := Bool.false } ∈ E)

/-- Executable check that `E` contains no contradictory literal pair `(a, true)` and `(a, false)`. -/
def isConsistentB (E : List SignedLit) : Bool :=
  E.all fun l ↦ !E.contains l.negate

/-- Epistemic valuation induced by a set of signed literals `E`: maps `a` to `.true` if
`(a, true) ∈ E`, else `.false` if `(a, false) ∈ E`, else `.unknown`. -/
def envOf (E : List SignedLit) (a : EventAtom) : TriVal :=
  if E.contains { atom := a, expected := Bool.true } then .true
  else if E.contains { atom := a, expected := Bool.false } then .false
  else .unknown

namespace Policy

mutual

/-- Evaluate a `Policy` under strong Kleene three-valued semantics.
- `and ps`: `.true` if all children are `.true`, `.false` if any child is `.false`, else `.unknown`.
- `or ps`: `.true` if any child is `.true`, `.false` if all children are `.false`, else `.unknown`.
- `threshold k ps`: `.true` if at least `k` children are `.true`, `.false` if at least
  `ps.length - k + 1` children are `.false`, else `.unknown`. -/
-- ANCHOR: eval3
def eval3 (env : EventAtom → TriVal) : Policy → TriVal
  | .atom a => env a
  | .not p => (eval3 env p).not
  | .after d p => eval3 (fun a ↦ env (.after a d)) p
  | .and ps =>
      let vs := eval3List env ps
      if TriVal.countVal .false vs ≥ 1 then .false
      else if TriVal.countVal .true vs ≥ ps.length then .true
      else .unknown
  | .or ps =>
      let vs := eval3List env ps
      if TriVal.countVal .true vs ≥ 1 then .true
      else if TriVal.countVal .false vs ≥ ps.length then .false
      else .unknown
  | .threshold k ps =>
      let vs := eval3List env ps
      if TriVal.countVal .true vs ≥ k then .true
      else if TriVal.countVal .false vs ≥ ps.length - k + 1 then .false
      else .unknown
-- ANCHOR_END: eval3

/-- Evaluate a list of sub-policies under `eval3`. -/
def eval3List (env : EventAtom → TriVal) : List Policy → List TriVal
  | [] => []
  | p :: ps => eval3 env p :: eval3List env ps

end

mutual

/-- Positive translation of a policy into a monotone formula over signed literals. An atom
requires its positive literal, and a negation invokes the negative translation of its child. -/
-- ANCHOR: toNNFPos
def toNNFPos : Policy → MonotonePolicy
  | .atom a => .lit { atom := a, expected := Bool.true }
  | .not p => toNNFNeg p
  | .after d p => (toNNFPos p).shiftAfter d
  | .and ps => .all (toNNFPosList ps)
  | .or ps => .any (toNNFPosList ps)
  | .threshold k ps => .thresh k (toNNFPosList ps)
-- ANCHOR_END: toNNFPos

/-- Negative translation of a policy into a monotone formula over signed literals. An atom
requires its negative literal. A threshold of `k` among `n` children requires negative evidence
for at least `n - k + 1` children. -/
-- ANCHOR: toNNFNeg
def toNNFNeg : Policy → MonotonePolicy
  | .atom a => .lit { atom := a, expected := Bool.false }
  | .not p => toNNFPos p
  | .after d p => (toNNFNeg p).shiftAfter d
  | .and ps => .any (toNNFNegList ps)
  | .or ps => .all (toNNFNegList ps)
  | .threshold k ps => .thresh (ps.length - k + 1) (toNNFNegList ps)
-- ANCHOR_END: toNNFNeg

/-- Map `toNNFPos` across a list of sub-policies. -/
def toNNFPosList : List Policy → List MonotonePolicy
  | [] => []
  | p :: ps => toNNFPos p :: toNNFPosList ps

/-- Map `toNNFNeg` across a list of sub-policies. -/
def toNNFNegList : List Policy → List MonotonePolicy
  | [] => []
  | p :: ps => toNNFNeg p :: toNNFNegList ps

end

/-- Compile a surface disclosure `Policy` into its Negation Normal Form `MonotonePolicy`. -/
abbrev toNNF (p : Policy) : MonotonePolicy :=
  p.toNNFPos

end Policy

namespace MonotonePolicy

mutual

/-- Evaluate a `MonotonePolicy` against a boolean literal authorization oracle `auth`. -/
def satisfiedB (auth : SignedLit → Bool) : MonotonePolicy → Bool
  | .lit l => auth l
  | .all ps => !ps.isEmpty && countSatisfied auth ps ≥ ps.length
  | .any ps => countSatisfied auth ps ≥ 1
  | .thresh k ps => decide (1 ≤ k) && countSatisfied auth ps ≥ k

/-- Count how many monotone sub-policies in a list satisfy `satisfiedB auth`. -/
def countSatisfied (auth : SignedLit → Bool) : List MonotonePolicy → Nat
  | [] => 0
  | p :: ps => (if satisfiedB auth p then 1 else 0) + countSatisfied auth ps

end

/-- Evaluate `mp` against an explicit list of attested signed literals `E`. -/
def satisfied (E : List SignedLit) (mp : MonotonePolicy) : Bool :=
  mp.satisfiedB (fun l ↦ E.contains l)

mutual

/-- Select a minimal satisfying list of signed literals from `auth` when `mp` is satisfied
(used both by `disclose` witness pruning and by the visual studio's active-cut highlighter). -/
def minimalWitness (auth : SignedLit → Bool) : MonotonePolicy → Option (List SignedLit)
  | .lit l => if auth l then some [l] else none
  | .all ps =>
      if ps.isEmpty then none else minimalWitnessAll auth ps
  | .any ps => minimalWitnessAny auth ps
  | .thresh k ps =>
      if k == 0 then none else minimalWitnessThresh auth k ps

/-- Collect witnesses from all children for an `all` gate. -/
def minimalWitnessAll (auth : SignedLit → Bool) : List MonotonePolicy → Option (List SignedLit)
  | [] => some []
  | p :: ps => do
      let w1 ← minimalWitness auth p
      let w2 ← minimalWitnessAll auth ps
      some (w1 ++ w2)

/-- Select the first satisfied child's witness for an `any` gate. -/
def minimalWitnessAny (auth : SignedLit → Bool) : List MonotonePolicy → Option (List SignedLit)
  | [] => none
  | p :: ps =>
      match minimalWitness auth p with
      | some w => some w
      | none => minimalWitnessAny auth ps

/-- Select witnesses from the first `k` satisfied children for a `thresh k` gate. -/
def minimalWitnessThresh (auth : SignedLit → Bool) (k : Nat) :
    List MonotonePolicy → Option (List SignedLit)
  | [] => if k == 0 then some [] else none
  | p :: ps =>
      if k == 0 then some []
      else
        match minimalWitness auth p with
        | some w =>
            match minimalWitnessThresh auth (k - 1) ps with
            | some rest => some (w ++ rest)
            | none => none
        | none => minimalWitnessThresh auth k ps

end

end MonotonePolicy

end ConDiS
