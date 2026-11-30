/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Mathlib.Algebra.Field.Basic
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import ConDiS.Policy.ShareTree

/-!
# Hierarchical secret sharing

For a well-formed monotone policy and a secret `s` in a field, each internal node distributes
its scalar to its children. A conjunction distributes additive shares summing to the scalar.
A disjunction gives every child the same scalar. A threshold of `k` distributes evaluations
of a polynomial of degree less than `k` whose constant coefficient is the scalar.

`shareProb` samples field elements uniformly. `reconstructTree` combines available child
shares by addition, selection, or interpolation at zero, respectively. Threshold correctness
requires distinct nonzero evaluation points, as expressed by `SecretSharing.ValidFieldFor`.
-/

@[expose] public section

namespace ConDiS.SecretSharing

open OracleComp

section FieldOps

variable {F : Type} [Field F]

/-- Evaluate polynomial `c₀ + c₁ x + c₂ x² + …` represented as `[c₀, c₁, …]` via Horner's rule. -/
def evalCoeffs : List F → F → F
  | [], _ => 0
  | c :: cs, x => c + x * evalCoeffs cs x

/-- Shamir evaluation point `idx + 1` in the field for child index `idx` starting at zero.
Field validity ensures distinct, nonzero points across the children of a threshold. -/
def evalPoint (idx : Nat) : F :=
  ((idx + 1 : Nat) : F)

/-- Evaluate Shamir polynomial with constant term `s` and higher coefficients `coeffs` at each
branch index `startIdx, startIdx + 1, …`. -/
def shamirEvaluationsAux (s : F) (coeffs : List F) (startIdx : Nat) : Nat → List F
  | 0 => []
  | count + 1 =>
      evalCoeffs (s :: coeffs) (evalPoint startIdx) ::
        shamirEvaluationsAux s coeffs (startIdx + 1) count

/-- Evaluate Shamir polynomial `(s :: coeffs)` at `1, 2, …, n` in `F`. -/
-- ANCHOR: shamirEvaluations
def shamirEvaluations (s : F) (coeffs : List F) (n : Nat) : List F :=
  shamirEvaluationsAux s coeffs 0 n
-- ANCHOR_END: shamirEvaluations

/-- Sample `count` independent field elements in a monad `m`. -/
def sampleListM {m : Type → Type*} [Monad m] (sample : m F) : Nat → m (List F)
  | 0 => pure []
  | count + 1 => do
      let x ← sample
      let xs ← sampleListM sample count
      pure (x :: xs)

/-- Split `secret : F` additively into `n` shares whose sum equals `secret` (for `n ≥ 1`),
using recursive binary splits `(r, s - r)`. -/
-- ANCHOR: splitAdditiveM
def splitAdditiveM {m : Type → Type*} [Monad m] (sample : m F) : Nat → F → m (List F)
  | 0, _ => pure []
  | 1, s => pure [s]
  | n + 2, s => do
      let r ← sample
      let rest ← splitAdditiveM sample (n + 1) (s - r)
      pure (r :: rest)
-- ANCHOR_END: splitAdditiveM

section DecidableField

variable [DecidableEq F]

/-- Lagrange basis polynomial `ℓ_i(0) = ∏_{x_j ≠ x_i} x_j / (x_j - x_i)` evaluated at `0`. -/
def lagrangeBasisAtZero (xs : List F) (xi : F) : F :=
  (xs.filter (fun xj ↦ xj != xi)).foldl (fun acc xj ↦ acc * (xj / (xj - xi))) 1

/-- Interpolate the constant term `P(0)` from a list of `(x_i, y_i)` evaluation pairs. -/
def lagrangeAtZero (pts : List (F × F)) : F :=
  let xs := pts.map Prod.fst
  pts.foldl (fun acc p ↦ acc + p.2 * lagrangeBasisAtZero xs p.1) 0

end DecidableField

end FieldOps

section ShareAndReconstruct

variable {F : Type} [Field F]

mutual

/-- Monadic hierarchical secret sharing along a `MonotonePolicy` tree, drawing fresh field
elements from `sample`. -/
def shareM {m : Type → Type*} [Monad m] (sample : m F) :
    MonotonePolicy → F → m (ShareTree F)
  | .lit l, s => pure (.leaf l s)
  | .all ps, s => do
      let childSecrets ← splitAdditiveM sample ps.length s
      let children ← shareListZipM sample ps childSecrets
      pure (.all children)
  | .any ps, s => do
      let children ← shareListReplicateM sample ps s
      pure (.any children)
  | .thresh k ps, s => do
      let coeffs ← sampleListM sample (k - 1)
      let evals := shamirEvaluations s coeffs ps.length
      let children ← shareListZipM sample ps evals
      pure (.thresh k children)

/-- Share a list of sub-policies against a matching list of target sub-secrets. -/
def shareListZipM {m : Type → Type*} [Monad m] (sample : m F) :
    List MonotonePolicy → List F → m (List (ShareTree F))
  | [], _ => pure []
  | _, [] => pure []
  | p :: ps, v :: vs => do
      let t ← shareM sample p v
      let ts ← shareListZipM sample ps vs
      pure (t :: ts)

/-- Share a list of sub-policies, giving every branch the same secret `s`. -/
-- ANCHOR: shareListReplicateM
def shareListReplicateM {m : Type → Type*} [Monad m] (sample : m F) :
    List MonotonePolicy → F → m (List (ShareTree F))
  | [], _ => pure []
  | p :: ps, s => do
      let t ← shareM sample p s
      let ts ← shareListReplicateM sample ps s
      pure (t :: ts)
-- ANCHOR_END: shareListReplicateM

end

/-- Distribution of the share tree for a root secret under a monotone policy. Each additive
split and each higher Shamir coefficient uses fresh uniform field randomness. -/
-- ANCHOR: shareProb
def shareProb [SampleableType F] (mp : MonotonePolicy) (secret : F) : ProbComp (ShareTree F) :=
  shareM ($ᵗ F) mp secret
-- ANCHOR_END: shareProb

section Reconstruct

variable [DecidableEq F]

mutual

/-- Deterministically reconstruct the root secret from a masked `ShareTree (Option F)`
containing `some s_i` at unlocked leaves and `none` at locked leaves. -/
-- ANCHOR: reconstructTree
def reconstructTree : ShareTree (Option F) → Option F
  | .leaf _ v? => v?
  | .all cs =>
      if cs.isEmpty then none else reconstructSum cs
  | .any cs => reconstructAny cs
  | .thresh k cs =>
      if k == 0 then none
      else
        let pts := collectIndexedShares 0 cs
        if pts.length < k then none
        else some (lagrangeAtZero (pts.take k))
-- ANCHOR_END: reconstructTree

/-- Sum reconstructed child secrets when all children succeed. -/
def reconstructSum : List (ShareTree (Option F)) → Option F
  | [] => some 0
  | c :: cs => do
      let v ← reconstructTree c
      let rest ← reconstructSum cs
      some (v + rest)

/-- Return the first reconstructed child secret that succeeds. -/
def reconstructAny : List (ShareTree (Option F)) → Option F
  | [] => none
  | c :: cs =>
      match reconstructTree c with
      | some v => some v
      | none => reconstructAny cs

/-- Collect `(evalPoint idx, y)` pairs for every child tree that successfully reconstructs. -/
def collectIndexedShares (idx : Nat) : List (ShareTree (Option F)) → List (F × F)
  | [] => []
  | c :: cs =>
      match reconstructTree c with
      | some y => (evalPoint idx, y) :: collectIndexedShares (idx + 1) cs
      | none => collectIndexedShares (idx + 1) cs

end

end Reconstruct

end ShareAndReconstruct

end ConDiS.SecretSharing
