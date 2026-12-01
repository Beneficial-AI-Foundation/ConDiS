/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import ConDiS.Crypto.BlobProtocol

/-!
# Witnesses for disclosure conditions

For a committed polynomial `f`, the quotient and Bézout openings decrypt shares conditioned
on `f(z) = y` and `f(z) ≠ y`, respectively. The other definitions are checkers: each signs a
literal after checking a proof predicate, a revealed witness, or a receipt, a signed time and
an elapsed-time bound. The proof predicate is a parameter. Names containing `Snark` are older
than the proof the program uses, a Fiat–Shamir sigma protocol (`Exec.execVerifyR1csNizk`).
-/

@[expose] public section

namespace ConDiS.Crypto

open Polynomial

/-! ## Polynomial commitment openings -/

section KzgOpenings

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

/-- Public one-point pairing statement for the claim `f(z) = y` under commitment `C₂` to `f`. -/
-- ANCHOR: kzgPosStmt
def kzgPosStmt (bp : BilinearPairing F G₁ G₂ GT) (srs₂ C₂ : G₂) (z y : F) :
    LinearPairingStmt G₂ GT :=
  { bases := [srs₂ - z • bp.g₂]
    target := bp.pair bp.g₁ (C₂ - y • bp.g₂) }
-- ANCHOR_END: kzgPosStmt

/-- Public two-point pairing statement for the claim `f(z) ≠ y` under commitment `C₂` to `f`. -/
-- ANCHOR: kzgNegStmt
def kzgNegStmt (bp : BilinearPairing F G₁ G₂ GT) (srs₂ C₂ : G₂) (z y : F) :
    LinearPairingStmt G₂ GT :=
  { bases := [C₂ - y • bp.g₂, srs₂ - z • bp.g₂]
    target := bp.pair bp.g₁ bp.g₂ }
-- ANCHOR_END: kzgNegStmt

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

/-- When `f(z) = y`, its quotient opening verifies and decrypts every equality leaf share. -/
-- ANCHOR: kzgPos_complete
theorem kzgPos_complete [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F) (f : F[X]) (z y τ share r : F)
    (heval : f.eval z = y) :
    let stmt := kzgPosStmt bp (τ • bp.g₂) ((f.eval τ) • bp.g₂) z y
    let π := kzgPosWitness bp f z τ
    bp.verifyLinearWitness stmt π = true ∧
      BonehFranklin.linDecrypt bp hashGTToF π
        (BonehFranklin.linEncryptDet bp hashGTToF stmt share r) = share
-- ANCHOR_END: kzgPos_complete
    := by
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

/-- When `f(z) ≠ y`, its Bézout opening verifies and decrypts every disequality leaf share. -/
-- ANCHOR: kzgNeg_complete
theorem kzgNeg_complete [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F) (f : F[X]) (z y τ share r : F)
    (hne : f.eval z ≠ y) :
    let stmt := kzgNegStmt bp (τ • bp.g₂) ((f.eval τ) • bp.g₂) z y
    let π := kzgNegWitness bp f z y τ
    bp.verifyLinearWitness stmt π = true ∧
      BonehFranklin.linDecrypt bp hashGTToF π
        (BonehFranklin.linEncryptDet bp hashGTToF stmt share r) = share
-- ANCHOR_END: kzgNeg_complete
    := by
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

/-- If `f(z) ≠ y`, `τ ≠ z`, and pairing against `g₂` is injective, an accepted equality
opening and the honest quotient opening yield `(τ − z)⁻¹ • g₁`. -/
-- ANCHOR: kzgPos_false_witness_solves_qSDH
theorem kzgPos_false_witness_solves_qSDH [DecidableEq GT]
    (bp : BilinearPairing F G₁ G₂ GT)
    (hnondeg : ∀ P Q : G₁, bp.pair P bp.g₂ = bp.pair Q bp.g₂ → P = Q)
    (f : F[X]) (z y τ : F) (w : G₁)
    (hne : f.eval z ≠ y) (hτ : τ ≠ z)
    (hver : bp.verifyLinearWitness
      (kzgPosStmt bp (τ • bp.g₂) ((f.eval τ) • bp.g₂) z y) [w] = true) :
    (f.eval z - y)⁻¹ • (w - ((f /ₘ (X - C z)).eval τ) • bp.g₁) = (τ - z)⁻¹ • bp.g₁
-- ANCHOR_END: kzgPos_false_witness_solves_qSDH
    := by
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

end KzgOpenings

/-! ## The checkers of Private Proof, Public Proof and the time gate -/

section Checkers

variable {F G₁ G₂ GT SnarkProof : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

/-- Sign the submitted literal exactly when the supplied verifier accepts its proof. -/
-- ANCHOR: statelessSnarkBridge
def statelessSnarkBridge (hashToG₁ : SignedLit → G₁) (skZk : F)
    (snarkVerify : Nat → Nat → Nat → Nat → Bool → SnarkProof → Bool)
    (a2 a1 a0 y : Nat) (expected : Bool) (π : SnarkProof) :
    Option (SignedAttestation G₁) :=
  let lit : SignedLit := { atom := .snark a2 a1 a0 y, expected := expected }
  if snarkVerify a2 a1 a0 y expected π then
    some (SignedAttestation.ofBls lit (BilinearPairing.blsSign hashToG₁ skZk lit))
  else
    none
-- ANCHOR_END: statelessSnarkBridge

/-- An accepted proof yields a verifying attestation on its literal that decrypts the leaf. -/
-- ANCHOR: statelessSnarkBridge_complete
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
        (BonehFranklin.linEncryptDet bp hashGTToF stmt share r) = share
-- ANCHOR_END: statelessSnarkBridge_complete
    := by
  intro lit stmt
  refine ⟨SignedAttestation.ofBls lit (BilinearPairing.blsSign hashToG₁ skZk lit), ?_, rfl, ?_, ?_⟩
  · simp [statelessSnarkBridge, lit, hsnark]
  · simp only [SignedAttestation.ofBls, stmt, bp.verifyLinearWitness_blsLinearStmt]
    exact bp.blsVerify_blsSign hashToG₁ skZk lit
  · refine BonehFranklin.linDecrypt_of_verify bp hashGTToF stmt _ share r ?_
    simp only [SignedAttestation.ofBls, stmt, bp.verifyLinearWitness_blsLinearStmt]
    exact bp.blsVerify_blsSign hashToG₁ skZk lit

/-- An emitted attestation names the submitted literal, and its proof passed verification. -/
-- ANCHOR: statelessSnarkBridge_sound
theorem statelessSnarkBridge_sound (hashToG₁ : SignedLit → G₁) (skZk : F)
    (snarkVerify : Nat → Nat → Nat → Nat → Bool → SnarkProof → Bool)
    {a2 a1 a0 y : Nat} {expected : Bool} {π : SnarkProof}
    {att : SignedAttestation G₁}
    (h : statelessSnarkBridge hashToG₁ skZk snarkVerify a2 a1 a0 y expected π = some att) :
    snarkVerify a2 a1 a0 y expected π = true ∧
      att.lit = { atom := .snark a2 a1 a0 y, expected := expected }
-- ANCHOR_END: statelessSnarkBridge_sound
    := by
  unfold statelessSnarkBridge at h
  split_ifs at h with hs
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨hs, rfl⟩

/-- Sign the positive literal exactly when the supplied predicate accepts the revealed witness. -/
-- ANCHOR: statelessPubWitnessBridge
def statelessPubWitnessBridge {Witness : Type} (hashToG₁ : SignedLit → G₁) (skPub : F)
    (evalPred : PubPredKind → Nat → Witness → Bool)
    (kind : PubPredKind) (target : Nat) (w : Witness) :
    Option (SignedAttestation G₁) :=
  let lit : SignedLit := { atom := .pubWitness kind target, expected := true }
  if evalPred kind target w then
    some (SignedAttestation.ofBls lit (BilinearPairing.blsSign hashToG₁ skPub lit))
  else
    none
-- ANCHOR_END: statelessPubWitnessBridge

/-- The bridge issues an attestation exactly when the witness satisfies the predicate.
The attestation names the positive literal, verifies, and decrypts its leaf share. -/
-- ANCHOR: statelessPubWitnessBridge_spec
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
      evalPred kind target w = true ∧ att.lit = lit)
-- ANCHOR_END: statelessPubWitnessBridge_spec
    := by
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

/-- Sign the shifted literal with its original polarity if its log receipt and the time
source's signature on `r1` verify and `r0 + delta ≤ r1`. -/
-- ANCHOR: statelessAfterBridge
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
-- ANCHOR_END: statelessAfterBridge

/-- Honest signatures and `r0 + delta ≤ r1` yield an attestation that verifies and decrypts
the shifted leaf. Any returned attestation names the shifted literal and implies that the log
receipt and the time source's signature verify and that `r0 + delta ≤ r1`. -/
-- ANCHOR: statelessAfterBridge_spec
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
        att.lit = lit)
-- ANCHOR_END: statelessAfterBridge_spec
    := by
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

end Checkers

/-! ## Resolving literals to public pairing statements -/

section HybridResolver

variable {F G₁ G₂ GT : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

/-- Resolve a commitment literal to its equality or disequality statement and each other literal
to its authority’s BLS statement. Missing entries yield `none`. -/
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

end ConDiS.Crypto
