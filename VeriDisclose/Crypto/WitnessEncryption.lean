/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import VeriDisclose.Crypto.BlobProtocol

/-!
# Regime A (Trustless KZG Linear Witness Encryption) & Regime C (Stateless zkSNARK Bridge)

Formalizes and proves both SNARK/proof-gated disclosure regimes in `VeriDisclose`:

1. **Regime A — Signer-Free KZG Polynomial Witness Encryption (`kzgPosStmt`, `kzgNegStmt`)**:
   - **Positive Evaluation (`f(z) = y`)**: Encrypts a leaf share directly under public KZG SRS
     `srs₂ = τ • g₂` and commitment `C₂ = f(τ) • g₂` via basis `srs₂ - z • g₂` and target
     `pair g₁ (C₂ - y • g₂)`. Proves completeness (`kzgPos_complete`) for the quotient witness
     `[(f /ₘ (X - C z)).eval τ • g₁]` with **zero signers**, and proves standard-model `q`-SDH
     evaluation binding (`kzgPos_false_witness_solves_qSDH`): any witness accepted when `f(z) ≠ y`
     computes `(τ - z)⁻¹ • g₁` directly.
   - **Negative Evaluation / Bézout Disequality (`f(z) ≠ y`)**: Encrypts under the 2-element
     linear pairing statement `bases = [C₂ - y • g₂, srs₂ - z • g₂]`, `target = pair g₁ g₂`.
     Proves completeness (`kzgNeg_complete`) for the Bézout witness
     `[(f(z) - y)⁻¹ • g₁, (-(f(z) - y)⁻¹ * q(τ)) • g₁]`.
2. **Regime C — Stateless zkSNARK Verifier Bridge (`statelessSnarkBridge`)**:
   - Pure stateless verifier checking an arbitrary NP SNARK proof `snarkVerify cid pub expected π`
     (without seeing `ServerBlob`, `Policy`, or `Secret`) and emitting a BLS signature under
     `zkVerifierId` iff verification succeeds. Proves completeness (`statelessSnarkBridge_complete`)
     and gatekeeper soundness (`statelessSnarkBridge_sound`).
3. **Hybrid Statement Resolver (`hybridStmtResolver`)**:
   - Combines oracle public keys (for `.sig`, `.time`, `.snark`) with keyless KZG commitments
     (for `.kzg`) into a single `SignedLit → Option (LinearPairingStmt G₂ GT)`.
-/

@[expose] public section

namespace VeriDisclose.Crypto

open Polynomial

/-! ## 1. Regime A: Signer-Free KZG Linear Pairing Witness Encryption -/

section RegimeAKZG

variable {F G₁ G₂ GT : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

/-- Polynomial remainder identity `f.eval τ - f.eval z = (τ - z) * (f /ₘ (X - C z)).eval τ`. -/
theorem eval_sub_eval_eq_mul_divByMonic (f : F[X]) (z τ : F) :
    f.eval τ - f.eval z = (τ - z) * (f /ₘ (X - C z)).eval τ := by
  have hmod := modByMonic_eq_sub_mul_div f (X - C z)
  rw [modByMonic_X_sub_C_eq_C_eval] at hmod
  have hev := congrArg (Polynomial.eval τ) hmod
  simp only [eval_C, eval_sub, eval_mul, eval_X] at hev
  linear_combination -hev

/-- Public 1-element `LinearPairingStmt` for KZG evaluation `C₂(z) = y`:
`pair π (srs₂ - z • g₂) = pair g₁ (C₂ - y • g₂)`. -/
def kzgPosStmt (bp : BilinearPairing F G₁ G₂ GT) (srs₂ C₂ : G₂) (z y : F) :
    LinearPairingStmt G₂ GT :=
  { bases := [srs₂ - z • bp.g₂]
    target := bp.pair bp.g₁ (C₂ - y • bp.g₂) }

/-- Public 2-element Bézout `LinearPairingStmt` for KZG disequality `C₂(z) ≠ y`:
`pair π₁ (C₂ - y • g₂) + pair π₂ (srs₂ - z • g₂) = pair g₁ g₂`. -/
def kzgNegStmt (bp : BilinearPairing F G₁ G₂ GT) (srs₂ C₂ : G₂) (z y : F) :
    LinearPairingStmt G₂ GT :=
  { bases := [C₂ - y • bp.g₂, srs₂ - z • bp.g₂]
    target := bp.pair bp.g₁ bp.g₂ }

/-- Honest KZG quotient witness `[q(τ) • g₁]` for `f(z) = y`. -/
noncomputable def kzgPosWitness (bp : BilinearPairing F G₁ G₂ GT) (f : F[X]) (z τ : F) :
    List G₁ :=
  [((f /ₘ (X - C z)).eval τ) • bp.g₁]

/-- Honest 2-element Bézout KZG disequality witness `[c • g₁, (-c * q(τ)) • g₁]` for `f(z) ≠ y`,
where `c = (f(z) - y)⁻¹`. -/
noncomputable def kzgNegWitness (bp : BilinearPairing F G₁ G₂ GT) (f : F[X]) (z y τ : F) :
    List G₁ :=
  let c := (f.eval z - y)⁻¹
  let qτ := (f /ₘ (X - C z)).eval τ
  [c • bp.g₁, (-c * qτ) • bp.g₁]

/-- **Regime A Positive Completeness**: Whenever `f.eval z = y`, `kzgPosWitness` passes
`verifyLinearWitness` on `kzgPosStmt` and decrypts `linEncryptDet` to `share` — with **zero**
oracle secret keys. -/
theorem kzgPos_complete [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F) (f : F[X]) (z y τ share r : F)
    (heval : f.eval z = y) :
    let stmt := kzgPosStmt bp (τ • bp.g₂) ((f.eval τ) • bp.g₂) z y
    let π := kzgPosWitness bp f z τ
    bp.verifyLinearWitness stmt π = true ∧
      BonehFranklin.linDecrypt bp hashGTToF π
        (BonehFranklin.linEncryptDet bp hashGTToF stmt share r) = share := by
  intro stmt π
  have hver : bp.verifyLinearWitness stmt π = true := by
    simp only [stmt, π, kzgPosStmt, kzgPosWitness, BilinearPairing.verifyLinearWitness,
      BilinearPairing.multiPair, List.length_singleton, beq_self_eq_true, Bool.true_and,
      decide_eq_true_eq, add_zero]
    have hsub1 : τ • bp.g₂ - z • bp.g₂ = (τ - z) • bp.g₂ := (sub_smul τ z bp.g₂).symm
    have hsub2 : (f.eval τ) • bp.g₂ - y • bp.g₂ = (f.eval τ - y) • bp.g₂ :=
      (sub_smul (f.eval τ) y bp.g₂).symm
    rw [hsub1, hsub2, bp.pair_smul, bp.pair_smul_right]
    have hpoly := eval_sub_eval_eq_mul_divByMonic f z τ
    rw [heval] at hpoly
    have hmul : (f /ₘ (X - C z)).eval τ * (τ - z) = f.eval τ - y := by
      linear_combination -hpoly
    rw [hmul]
  exact ⟨hver, BonehFranklin.linDecrypt_of_verify bp hashGTToF stmt π share r hver⟩

/-- **Regime A Negative (Bézout Disequality) Completeness**: Whenever `f.eval z ≠ y`,
`kzgNegWitness` passes `verifyLinearWitness` on `kzgNegStmt` and decrypts `linEncryptDet`
to `share` — enabling `NOT(KZG)` in Kleene NNF policies with **zero** signers. -/
theorem kzgNeg_complete [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F) (f : F[X]) (z y τ share r : F)
    (hne : f.eval z ≠ y) :
    let stmt := kzgNegStmt bp (τ • bp.g₂) ((f.eval τ) • bp.g₂) z y
    let π := kzgNegWitness bp f z y τ
    bp.verifyLinearWitness stmt π = true ∧
      BonehFranklin.linDecrypt bp hashGTToF π
        (BonehFranklin.linEncryptDet bp hashGTToF stmt share r) = share := by
  intro stmt π
  have hver : bp.verifyLinearWitness stmt π = true := by
    simp only [stmt, π, kzgNegStmt, kzgNegWitness, BilinearPairing.verifyLinearWitness,
      BilinearPairing.multiPair, List.length_cons, List.length_nil, beq_self_eq_true,
      Bool.true_and, decide_eq_true_eq, add_zero]
    have hsub1 : (f.eval τ) • bp.g₂ - y • bp.g₂ = (f.eval τ - y) • bp.g₂ :=
      (sub_smul (f.eval τ) y bp.g₂).symm
    have hsub2 : τ • bp.g₂ - z • bp.g₂ = (τ - z) • bp.g₂ := (sub_smul τ z bp.g₂).symm
    rw [hsub1, hsub2, bp.pair_smul, bp.pair_smul, ← add_smul]
    have hdelta : f.eval z - y ≠ 0 := sub_ne_zero.mpr hne
    have hpoly := eval_sub_eval_eq_mul_divByMonic f z τ
    have hbezout :
        (f.eval z - y)⁻¹ * (f.eval τ - y) +
          -(f.eval z - y)⁻¹ * (f /ₘ (X - C z)).eval τ * (τ - z) = 1 := by
      have hsplit : f.eval τ - y = (τ - z) * (f /ₘ (X - C z)).eval τ + (f.eval z - y) := by
        linear_combination hpoly
      rw [hsplit]
      calc
        (f.eval z - y)⁻¹ * ((τ - z) * (f /ₘ (X - C z)).eval τ + (f.eval z - y)) +
            -(f.eval z - y)⁻¹ * (f /ₘ (X - C z)).eval τ * (τ - z)
          = (f.eval z - y)⁻¹ * (f.eval z - y) := by ring
        _ = 1 := inv_mul_cancel₀ hdelta
    rw [hbezout, one_smul]
  exact ⟨hver, BonehFranklin.linDecrypt_of_verify bp hashGTToF stmt π share r hver⟩

/-- **Regime A Standard-Model `q`-SDH Evaluation Binding Reduction**:
Suppose `f.eval z ≠ y` and `τ ≠ z` on a pairing whose right pairing with `g₂` is injective.
If *any* adversary produces a 1-element witness `[w]` passing `verifyLinearWitness` on
`kzgPosStmt`, then `(f.eval z - y)⁻¹ • (w - q(τ) • g₁) = (τ - z)⁻¹ • g₁`, directly solving the
Boneh–Boyen `q`-Strong Diffie–Hellman problem at point `z` with zero reduction loss. -/
theorem kzgPos_false_witness_solves_qSDH [DecidableEq GT]
    (bp : BilinearPairing F G₁ G₂ GT)
    (hnondeg : ∀ P Q : G₁, bp.pair P bp.g₂ = bp.pair Q bp.g₂ → P = Q)
    (f : F[X]) (z y τ : F) (w : G₁)
    (hne : f.eval z ≠ y) (hτ : τ ≠ z)
    (hver : bp.verifyLinearWitness
      (kzgPosStmt bp (τ • bp.g₂) ((f.eval τ) • bp.g₂) z y) [w] = true) :
    (f.eval z - y)⁻¹ • (w - ((f /ₘ (X - C z)).eval τ) • bp.g₁) = (τ - z)⁻¹ • bp.g₁ := by
  simp only [kzgPosStmt, BilinearPairing.verifyLinearWitness, BilinearPairing.multiPair,
    List.length_singleton, beq_self_eq_true, Bool.true_and, decide_eq_true_eq, add_zero] at hver
  have hsub1 : τ • bp.g₂ - z • bp.g₂ = (τ - z) • bp.g₂ := (sub_smul τ z bp.g₂).symm
  have hsub2 : (f.eval τ) • bp.g₂ - y • bp.g₂ = (f.eval τ - y) • bp.g₂ :=
    (sub_smul (f.eval τ) y bp.g₂).symm
  rw [hsub1, hsub2, bp.pair_smul_right, bp.pair_smul_right] at hver
  set qτ := (f /ₘ (X - C z)).eval τ
  set δ := f.eval z - y
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  have hτz : τ - z ≠ 0 := sub_ne_zero.mpr hτ
  have hpoly := eval_sub_eval_eq_mul_divByMonic f z τ
  -- Compute `(τ - z) • pair (w - qτ • g₁) g₂ = δ • pair g₁ g₂`
  have hdiff : (τ - z) • bp.pair (w - qτ • bp.g₁) bp.g₂ = δ • bp.pair bp.g₁ bp.g₂ := by
    rw [sub_eq_add_neg w (qτ • bp.g₁), bp.pair_add_left, smul_add, hver, ← neg_smul,
      bp.pair_smul_left, smul_smul, ← add_smul]
    have hsc : (f.eval τ - y) + (τ - z) * (-qτ) = δ := by
      dsimp only [δ, qτ]
      linear_combination hpoly
    rw [hsc]
  -- Scale both sides by `(τ - z)⁻¹ * δ⁻¹` and apply `hnondeg`
  apply hnondeg
  rw [bp.pair_smul_left, bp.pair_smul_left]
  have h1 : δ⁻¹ • bp.pair (w - qτ • bp.g₁) bp.g₂ = (τ - z)⁻¹ • bp.pair bp.g₁ bp.g₂ := by
    calc
      δ⁻¹ • bp.pair (w - qτ • bp.g₁) bp.g₂
        = (δ⁻¹ * (τ - z)⁻¹ * (τ - z)) • bp.pair (w - qτ • bp.g₁) bp.g₂ := by
            rw [inv_mul_cancel_right₀ hτz]
      _ = (δ⁻¹ * (τ - z)⁻¹) • ((τ - z) • bp.pair (w - qτ • bp.g₁) bp.g₂) := by
            rw [smul_smul]
      _ = (δ⁻¹ * (τ - z)⁻¹) • (δ • bp.pair bp.g₁ bp.g₂) := by rw [hdiff]
      _ = ((τ - z)⁻¹ * (δ⁻¹ * δ)) • bp.pair bp.g₁ bp.g₂ := by
            rw [smul_smul]; ring_nf
      _ = (τ - z)⁻¹ • bp.pair bp.g₁ bp.g₂ := by
            rw [inv_mul_cancel₀ hδ, mul_one]
  exact h1

end RegimeAKZG

/-! ## 2. Regime C: Stateless zkSNARK Verifier Bridge -/

section RegimeCSnarkBridge

variable {F G₁ G₂ GT SnarkProof : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

/-- **Stateless zkSNARK Verifier Bridge (Regime C)**:
Given an arbitrary succinct proof verifier `snarkVerify` for polynomial witness claims
`(a2, a1, a0, y, expected)`, checks `π` without receiving any `ServerBlob`, `Policy`, or `Secret`,
and deterministically emits a 1-element BLS `SignedAttestation` under `skZk` iff accepted. -/
def statelessSnarkBridge (hashToG₁ : SignedLit → G₁) (skZk : F)
    (snarkVerify : Nat → Nat → Nat → Nat → Bool → SnarkProof → Bool)
    (a2 a1 a0 y : Nat) (expected : Bool) (π : SnarkProof) :
    Option (SignedAttestation G₁) :=
  let lit : SignedLit := { atom := .snark a2 a1 a0 y, expected := expected }
  if snarkVerify a2 a1 a0 y expected π then
    some (SignedAttestation.ofBls lit (BilinearPairing.blsSign hashToG₁ skZk lit))
  else
    none

/-- **Regime C Completeness**: Every valid SNARK proof `π` (`snarkVerify ... = true`) produces an
attestation accepted by `verifyLinearWitness` under `pkZk = bp.blsPubKey skZk` that unlocks any
encrypted leaf share for `(.snark a2 a1 a0 y, expected)`. -/
theorem statelessSnarkBridge_complete [DecidableEq GT]
    (bp : BilinearPairing F G₁ G₂ GT) (hashToG₁ : SignedLit → G₁) (hashGTToF : GT → F)
    (skZk : F) (snarkVerify : Nat → Nat → Nat → Nat → Bool → SnarkProof → Bool)
    (a2 a1 a0 y : Nat) (expected : Bool) (π : SnarkProof)
    (share r : F)
    (hsnark : snarkVerify a2 a1 a0 y expected π = true) :
    let lit : SignedLit := { atom := .snark a2 a1 a0 y, expected := expected }
    let stmt := bp.blsLinearStmt hashToG₁ (bp.blsPubKey skZk) lit
    ∃ att,
      statelessSnarkBridge hashToG₁ skZk snarkVerify a2 a1 a0 y expected π = some att ∧
      att.lit = lit ∧
      bp.verifyLinearWitness stmt att.witness = true ∧
      BonehFranklin.linDecrypt bp hashGTToF att.witness
        (BonehFranklin.linEncryptDet bp hashGTToF stmt share r) = share := by
  intro lit stmt
  refine ⟨SignedAttestation.ofBls lit (BilinearPairing.blsSign hashToG₁ skZk lit), ?_, rfl, ?_, ?_⟩
  · simp [statelessSnarkBridge, lit, hsnark]
  · simp only [SignedAttestation.ofBls, stmt, bp.verifyLinearWitness_blsLinearStmt]
    exact bp.blsVerify_blsSign hashToG₁ skZk lit
  · refine BonehFranklin.linDecrypt_of_verify bp hashGTToF stmt _ share r ?_
    simp only [SignedAttestation.ofBls, stmt, bp.verifyLinearWitness_blsLinearStmt]
    exact bp.blsVerify_blsSign hashToG₁ skZk lit

/-- **Regime C Gatekeeper Soundness**: `statelessSnarkBridge` emits `some att` *only if*
`snarkVerify a2 a1 a0 y expected π = true`. Combined with `blsSingleForgery_eq_cdh`, an
adversary cannot obtain a valid `.snark` witness without either supplying an accepting SNARK proof
or breaking CDH under `pkZk`. -/
theorem statelessSnarkBridge_sound (hashToG₁ : SignedLit → G₁) (skZk : F)
    (snarkVerify : Nat → Nat → Nat → Nat → Bool → SnarkProof → Bool)
    {a2 a1 a0 y : Nat} {expected : Bool} {π : SnarkProof}
    {att : SignedAttestation G₁}
    (h : statelessSnarkBridge hashToG₁ skZk snarkVerify a2 a1 a0 y expected π = some att) :
    snarkVerify a2 a1 a0 y expected π = true ∧
      att.lit = { atom := .snark a2 a1 a0 y, expected := expected } := by
  unfold statelessSnarkBridge at h
  split_ifs at h with hs
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨hs, rfl⟩

/-- **Public-Witness Stateless Evaluator Bridge (`pubWitness`)**:
When `w : Witness` is publicly revealed, the stateless bridge directly evaluates ANY computable
predicate `evalPred kind target w : Bool` (hash preimages, higher-degree inequalities,
factorization, Collatz loops, etc.) without zero-knowledge circuit degree limits, and emits a
1-element BLS attestation iff `evalPred kind target w = true`. -/
def statelessPubWitnessBridge {Witness : Type} (hashToG₁ : SignedLit → G₁) (skPub : F)
    (evalPred : PubPredKind → Nat → Witness → Bool)
    (kind : PubPredKind) (target : Nat) (w : Witness) :
    Option (SignedAttestation G₁) :=
  let lit : SignedLit := { atom := .pubWitness kind target, expected := true }
  if evalPred kind target w then
    some (SignedAttestation.ofBls lit (BilinearPairing.blsSign hashToG₁ skPub lit))
  else
    none

/-- **Public-Witness Bridge Completeness & Soundness**: `statelessPubWitnessBridge` outputs an
accepting attestation unlocking the leaf share iff the revealed `w` satisfies
`evalPred kind target w = true`. -/
theorem statelessPubWitnessBridge_spec [DecidableEq GT] {Witness : Type}
    (bp : BilinearPairing F G₁ G₂ GT) (hashToG₁ : SignedLit → G₁) (hashGTToF : GT → F)
    (skPub : F) (evalPred : PubPredKind → Nat → Witness → Bool)
    (kind : PubPredKind) (target : Nat) (w : Witness) (share r : F) :
    let lit : SignedLit := { atom := .pubWitness kind target, expected := true }
    let stmt := bp.blsLinearStmt hashToG₁ (bp.blsPubKey skPub) lit
    (evalPred kind target w = true →
      ∃ att,
        statelessPubWitnessBridge hashToG₁ skPub evalPred kind target w = some att ∧
        bp.verifyLinearWitness stmt att.witness = true ∧
        BonehFranklin.linDecrypt bp hashGTToF att.witness
          (BonehFranklin.linEncryptDet bp hashGTToF stmt share r) = share) ∧
    (∀ att,
      statelessPubWitnessBridge hashToG₁ skPub evalPred kind target w = some att →
      evalPred kind target w = true ∧ att.lit = lit) := by
  intro lit stmt
  constructor
  · intro heval
    refine ⟨SignedAttestation.ofBls lit (BilinearPairing.blsSign hashToG₁ skPub lit), ?_, ?_, ?_⟩
    · simp [statelessPubWitnessBridge, lit, heval]
    · simp only [SignedAttestation.ofBls, stmt, bp.verifyLinearWitness_blsLinearStmt]
      exact bp.blsVerify_blsSign hashToG₁ skPub lit
    · refine BonehFranklin.linDecrypt_of_verify bp hashGTToF stmt _ share r ?_
      simp only [SignedAttestation.ofBls, stmt, bp.verifyLinearWitness_blsLinearStmt]
      exact bp.blsVerify_blsSign hashToG₁ skPub lit
  · intro att h
    unfold statelessPubWitnessBridge at h
    split_ifs at h with heval
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨heval, rfl⟩

/-- **Stateless Relative-Time Verifier Bridge (`rel_time_verifier`)**:
Takes an append-only Timestamp Log inclusion receipt `τLog` attesting that `anchorLit` was
verified on the ledger at round `r0` (under `pkLog`), together with an oblivious beacon round
signature `σBeacon` for `r1` (under `pkBeacon`), checks both pairing equations and
`r0 + delta ≤ r1`, and emits a 1-element BLS attestation unlocking
`{ atom := .after anchorLit.atom delta, expected := anchorLit.expected }`. -/
def statelessAfterBridge [DecidableEq GT]
    (bp : BilinearPairing F G₁ G₂ GT) (hashToG₁ : SignedLit → G₁)
    (hashLog : SignedLit → Nat → G₁) (skRel : F)
    (pkLog pkBeacon : G₂)
    (anchorLit : SignedLit) (delta r0 : Nat) (τLog : G₁)
    (r1 : Nat) (σBeacon : G₁) :
    Option (SignedAttestation G₁) :=
  let logOk := decide (bp.pair τLog bp.g₂ = bp.pair (hashLog anchorLit r0) pkLog)
  let beaconLit : SignedLit := { atom := .time r1, expected := true }
  let beaconOk := bp.blsVerify hashToG₁ pkBeacon beaconLit σBeacon
  let elapsedOk := decide (r0 + delta ≤ r1)
  let lit : SignedLit := { atom := .after anchorLit.atom delta, expected := anchorLit.expected }
  if logOk && beaconOk && elapsedOk then
    some (SignedAttestation.ofBls lit (BilinearPairing.blsSign hashToG₁ skRel lit))
  else
    none

/-- **Relative-Time Bridge Completeness & Soundness**: `statelessAfterBridge` outputs an
accepting attestation unlocking the shifted leaf share iff the inclusion receipt for `anchorLit`
at `r0` is valid under `pkLog`, the oblivious beacon signature at `r1` is valid under `pkBeacon`,
and `r0 + delta ≤ r1`. -/
theorem statelessAfterBridge_spec [DecidableEq GT]
    (bp : BilinearPairing F G₁ G₂ GT) (hashToG₁ : SignedLit → G₁) (hashGTToF : GT → F)
    (hashLog : SignedLit → Nat → G₁) (skRel skLog skBeacon : F)
    (anchorLit : SignedLit) (delta r0 r1 : Nat) (share r : F) :
    let lit : SignedLit := { atom := .after anchorLit.atom delta, expected := anchorLit.expected }
    let stmt := bp.blsLinearStmt hashToG₁ (bp.blsPubKey skRel) lit
    let pkL := bp.blsPubKey skLog
    let pkB := bp.blsPubKey skBeacon
    let τL := skLog • hashLog anchorLit r0
    let σB := BilinearPairing.blsSign hashToG₁ skBeacon { atom := .time r1, expected := true }
    (r0 + delta ≤ r1 →
      ∃ att,
        statelessAfterBridge bp hashToG₁ hashLog skRel pkL pkB anchorLit delta r0 τL r1 σB =
          some att ∧
        bp.verifyLinearWitness stmt att.witness = true ∧
        BonehFranklin.linDecrypt bp hashGTToF att.witness
          (BonehFranklin.linEncryptDet bp hashGTToF stmt share r) = share) ∧
    (∀ τLog σBeacon att,
      statelessAfterBridge bp hashToG₁ hashLog skRel pkL pkB
          anchorLit delta r0 τLog r1 σBeacon = some att →
        bp.pair τLog bp.g₂ = bp.pair (hashLog anchorLit r0) pkL ∧
        bp.blsVerify hashToG₁ pkB { atom := .time r1, expected := true } σBeacon = true ∧
        r0 + delta ≤ r1 ∧
        att.lit = lit) := by
  intro lit stmt pkL pkB τL σB
  constructor
  · intro hel
    have hL : bp.pair τL bp.g₂ = bp.pair (hashLog anchorLit r0) pkL := by
      simp [τL, pkL, BilinearPairing.blsPubKey, bp.pair_smul_left, bp.pair_smul_right]
    have hB : bp.blsVerify hashToG₁ pkB { atom := .time r1, expected := true } σB = true :=
      bp.blsVerify_blsSign hashToG₁ skBeacon { atom := .time r1, expected := true }
    refine ⟨SignedAttestation.ofBls lit (BilinearPairing.blsSign hashToG₁ skRel lit), ?_, ?_, ?_⟩
    · simp [statelessAfterBridge, lit, hL, hB, hel]
    · simp only [SignedAttestation.ofBls, stmt, bp.verifyLinearWitness_blsLinearStmt]
      exact bp.blsVerify_blsSign hashToG₁ skRel lit
    · refine BonehFranklin.linDecrypt_of_verify bp hashGTToF stmt _ share r ?_
      simp only [SignedAttestation.ofBls, stmt, bp.verifyLinearWitness_blsLinearStmt]
      exact bp.blsVerify_blsSign hashToG₁ skRel lit
  · intro τLog σBeacon att h
    dsimp only [statelessAfterBridge] at h
    split_ifs at h with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hcond.1.1, hcond.1.2, hcond.2, rfl⟩

end RegimeCSnarkBridge

/-! ## 3. Unified Hybrid Statement Resolver Across All Condition Classes -/

section HybridResolver

variable {F G₁ G₂ GT : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

/-- Resolve any `SignedLit` across all `VeriDisclose` classes into its public
`LinearPairingStmt`. -/
def hybridStmtResolver (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : SignedLit → G₁)
    (lookupOraclePk : OracleId → Option G₂)
    (srs₂ : G₂) (lookupKzgComm : String → Option G₂)
    (lit : SignedLit) : Option (LinearPairingStmt G₂ GT) :=
  match lit.atom with
  | .sig _ _ | .time _ | .after _ _ | .snark _ _ _ _ | .pubWitness _ _ =>
      (lookupOraclePk lit.atom.oracleId).map fun pk ↦
        bp.blsLinearStmt hashToG₁ pk lit
  | .kzg polyId z y =>
      (lookupKzgComm polyId).map fun C₂ ↦
        if lit.expected then
          kzgPosStmt bp srs₂ C₂ (z : F) (y : F)
        else
          kzgNegStmt bp srs₂ C₂ (z : F) (y : F)

end HybridResolver

end VeriDisclose.Crypto
