/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Mathlib.Algebra.Module.Basic
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import ConDiS.Policy.Syntax

/-!
# Bilinear pairings and BLS signatures

Let `e : G₁ × G₂ → GT` be a bilinear map over a field `F`, and let `g₁` and `g₂`
be the distinguished points. A signer with secret scalar `sk` and public key `pk = sk • g₂`
signs a literal `l` as `σ = sk • H₁(l)`. Every such signature satisfies
`e(σ, g₂) = e(H₁(l), pk)` (`blsVerify_blsSign`).

In the computational bilinear Diffie–Hellman experiment (`bdhExperiment`), the adversary receives
`(a • g₁, b • g₁, b • g₂, c • g₂)` for independent uniform scalars `a, b, c` and wins if it
returns `(a * b * c) • e(g₁, g₂)`.
-/

@[expose] public section

namespace ConDiS

open OracleComp

/-- Asymmetric bilinear pairing over scalar field `F` with source groups `G₁`, `G₂` and target
group `GT`, written additively with scalar action `•`. -/
structure BilinearPairing (F G₁ G₂ GT : Type) [Field F]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup GT] [Module F GT] where
  /-- Distinguished point of `G₁`. -/
  g₁ : G₁
  /-- Distinguished point of `G₂`. -/
  g₂ : G₂
  /-- Bilinear pairing map `e : G₁ × G₂ → GT`. -/
  pair : G₁ → G₂ → GT
  /-- Bilinearity under scalar multiplication in both components. -/
  pair_smul : ∀ (a b : F) (P : G₁) (Q : G₂),
    pair (a • P) (b • Q) = (a * b) • pair P Q
  /-- Additivity in the first component. -/
  pair_add_left : ∀ (P₁ P₂ : G₁) (Q : G₂),
    pair (P₁ + P₂) Q = pair P₁ Q + pair P₂ Q
  /-- Additivity in the second component. -/
  pair_add_right : ∀ (P : G₁) (Q₁ Q₂ : G₂),
    pair P (Q₁ + Q₂) = pair P Q₁ + pair P Q₂

namespace BilinearPairing

section Basic

variable {F G₁ G₂ GT : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

/-- Shift left scalar multiplication to `GT` (`pair (a • P) Q = a • pair P Q`). -/
theorem pair_smul_left (bp : BilinearPairing F G₁ G₂ GT) (a : F) (P : G₁) (Q : G₂) :
    bp.pair (a • P) Q = a • bp.pair P Q := by
  have h := bp.pair_smul a 1 P Q
  simpa [one_smul, mul_one] using h

/-- Shift right scalar multiplication to `GT` (`pair P (b • Q) = b • pair P Q`). -/
theorem pair_smul_right (bp : BilinearPairing F G₁ G₂ GT) (b : F) (P : G₁) (Q : G₂) :
    bp.pair P (b • Q) = b • bp.pair P Q := by
  have h := bp.pair_smul 1 b P Q
  simpa [one_smul, one_mul] using h

/-- Public verification key of a signer with secret scalar `sk`. -/
def blsPubKey (bp : BilinearPairing F G₁ G₂ GT) (sk : F) : G₂ :=
  sk • bp.g₂

/-- BLS signature on `lit` under secret scalar `sk`. The hash covers the entire literal. -/
def blsSign {Lit : Type} (hashToG₁ : Lit → G₁) (sk : F) (lit : Lit) : G₁ :=
  sk • hashToG₁ lit

/-- Accept `σ` on literal `lit` under public key `pk` if `e(σ, g₂) = e(H₁(lit), pk)`. -/
-- ANCHOR: blsVerify
def blsVerify {Lit : Type} [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : Lit → G₁) (pk : G₂) (lit : Lit) (σ : G₁) : Bool :=
  decide (bp.pair σ bp.g₂ = bp.pair (hashToG₁ lit) pk)
-- ANCHOR_END: blsVerify

/-- For every literal and secret scalar, verification under the corresponding public key accepts
the signature on that literal. -/
-- ANCHOR: blsVerify_blsSign
theorem blsVerify_blsSign {Lit : Type} [DecidableEq GT]
    (bp : BilinearPairing F G₁ G₂ GT) (hashToG₁ : Lit → G₁) (sk : F) (lit : Lit) :
    bp.blsVerify hashToG₁ (bp.blsPubKey sk) lit (blsSign hashToG₁ sk lit) = true
-- ANCHOR_END: blsVerify_blsSign
    := by
  unfold blsVerify blsPubKey blsSign
  rw [bp.pair_smul_left, bp.pair_smul_right]
  exact decide_eq_true rfl

end Basic

section BDH

variable {F G₁ G₂ GT : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

/-- Adversary against the computational Bilinear Diffie–Hellman (BDH) problem in `bp`:
receives `(a • g₁, b • g₁, b • g₂, c • g₂)` and attempts to output `(a * b * c) • pair g₁ g₂`. -/
def BDHAdversary (_F G₁ G₂ GT : Type) : Type :=
  G₁ → G₁ → G₂ → G₂ → ProbComp GT

/-- Computational Bilinear Diffie–Hellman experiment in `ProbComp`. -/
def bdhExperiment [SampleableType F] [DecidableEq GT]
    (bp : BilinearPairing F G₁ G₂ GT) (adv : BDHAdversary F G₁ G₂ GT) : ProbComp Bool := do
  let a ← $ᵗ F
  let b ← $ᵗ F
  let c ← $ᵗ F
  let guess ← adv (a • bp.g₁) (b • bp.g₁) (b • bp.g₂) (c • bp.g₂)
  return decide (guess = (a * b * c) • bp.pair bp.g₁ bp.g₂)

end BDH

end BilinearPairing

end ConDiS
