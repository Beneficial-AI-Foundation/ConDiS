/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VCVio.CryptoFoundations.CommitmentScheme
public import VCVio.CryptoFoundations.HashCommitment
public import VCVio.CryptoFoundations.SymmEncAlg.OneTimeINDCPA
public import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman
public import ToMathlib.MeasureTheory.Measure.Bool
public import VeriDisclose.Crypto.WitnessEncryption
public import VeriDisclose.SecretSharing.Privacy

/-!
# Cryptographic Completeness, Soundness, Binding, and `VCVio` IND-CPA Secrecy

Establishes the cryptographic pillars of `VeriDisclose` across all four disclosure regimes
(Signers, Time, Regime C Stateless zkSNARK Bridge, and Regime A Trustless KZG Linear WE):

1. **Provable Disclosure Completeness (`disclose_deposit_complete`)**:
   For any well-formed `policy` and deposited `blob ∈ support (depositM … policy secret)`, any
   consistent set of verified linear pairing witnesses satisfying `policy.eval3 == .true`
   deterministically yields `some proof` from `disclose` with `proof.secret = secret` and
   `verifyDisclosure … blob proof = true`.
2. **Soundness, Commitment Binding, and BLS Unforgeability
   (`verifyDisclosure_sound`, `doubleDisclosure_le_keyedCRAdvantage`, `blsSingleForgery_eq_cdh`)**:
   - Any accepted `DisclosureProof` implies `blob.policy.eval3 (envOf lits) = .true` over valid
     linear pairing witnesses and a valid commitment opening;
   - Opening a `ServerBlob` commitment to two distinct secrets reduces to keyed collision
     resistance (`CollisionResistance.keyedCRAdvantage`);
   - Forging a BLS signature on an unqueried random-oracle point `a • g` under `pk = sk • g`
     solves `DiffieHellman.cdhExperiment` (and forging a false KZG witness solves `q`-SDH via
     `kzgPos_false_witness_solves_qSDH`).
3. **Selective-Policy IND-CPA Secrecy in `VCVio`
   (`linLeaf_rom_mask_evalDistEq`, `idealLeaves_evalDistEq_of_unsatisfied`,
   `selectivePolicy_boolDist_le`)**:
   - Unqueried ROM leaf masks hide each unauthorized leaf share perfectly (`=ᵈ`) for any
     multi-term `LinearPairingStmt`;
   - Under `policy.eval3 (envOf authLits) ≠ .true`, the idealized leaf ciphertext view is
     statistically independent of the root scalar `k₀` (`=ᵈ`, zero gap via `SecretSharing.Privacy`);
   - Switching `(secret_b, opening_b)` inside the DEM payload and commitment is bounded via
     `Measure.boolDist_triangle` by the DEM IND-CPA hop plus the commitment-hiding hop.
-/

@[expose] public section

namespace VeriDisclose.Crypto

open OracleComp MeasureTheory ENNReal

/-! ## 1. Protocol Completeness (`⇐` Provable Disclosure) and Verification Soundness (`⇒`) -/

section CompletenessAndSoundness

variable {F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt : Type}
  [Field F] [DecidableEq F] [SampleableType F]
  [DecidableEq GT] [DecidableEq Comm] [SampleableType Opening]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

omit [DecidableEq F] [SampleableType F] [DecidableEq Comm] [SampleableType Opening] in
/-- Every attestation in `verifiedAttestations` passes `verifyLinearWitness` under `resolveStmt`. -/
theorem mem_verifiedAttestations_spec
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (resolveStmt : SignedLit → Option (LinearPairingStmt G₂ GT))
    {atts : List (SignedAttestation G₁)} {a : SignedAttestation G₁}
    (ha : a ∈ BlobProtocol.verifiedAttestations suite resolveStmt atts) :
    ∃ stmt, resolveStmt a.lit = some stmt ∧
      suite.bp.verifyLinearWitness stmt a.witness = true := by
  unfold BlobProtocol.verifiedAttestations at ha
  rw [List.mem_filter] at ha
  cases hst : resolveStmt a.lit with
  | none => simp [hst] at ha
  | some stmt => exact ⟨stmt, rfl, by simpa [hst] using ha.2⟩

omit [Field F] [DecidableEq F] [SampleableType F] [DecidableEq GT] [DecidableEq Comm]
  [SampleableType Opening] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT] in
/-- Characterization of `findWitnessFor`: returns `some π` iff `(lit, π)` is the first matching
entry in `validAtts`, and `none` iff `lit ∉ validAtts.map SignedAttestation.lit`. -/
private theorem findWitnessFor_spec (validAtts : List (SignedAttestation G₁)) (lit : SignedLit) :
    (BlobProtocol.findWitnessFor validAtts lit = none →
      (validAtts.map SignedAttestation.lit).contains lit = false) ∧
    (∀ π, BlobProtocol.findWitnessFor validAtts lit = some π →
      (validAtts.map SignedAttestation.lit).contains lit = true ∧
      { lit := lit, witness := π } ∈ validAtts) := by
  unfold BlobProtocol.findWitnessFor
  cases hfind : validAtts.find? (fun a ↦ a.lit == lit) with
  | none =>
      refine ⟨fun _ ↦ ?_, fun _ h ↦ by simp at h⟩
      rw [List.find?_eq_none] at hfind
      rw [Bool.eq_false_iff]
      intro hcont
      rw [List.contains_iff_mem, List.mem_map] at hcont
      obtain ⟨a, haMem, haEq⟩ := hcont
      exact hfind a haMem (beq_iff_eq.mpr haEq)
  | some a =>
      have haMem : a ∈ validAtts := List.mem_of_find?_eq_some hfind
      have haLit : a.lit = lit :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : SignedAttestation G₁) ↦ x.lit == lit) hfind)
      refine ⟨fun h ↦ by simp at h, fun π hπ ↦ ?_⟩
      simp only [Option.map_some, Option.some.injEq] at hπ
      cases a with
      | mk al awit =>
          dsimp only at haLit hπ
          subst haLit hπ
          refine ⟨?_, haMem⟩
          rw [List.contains_iff_mem, List.mem_map]
          exact ⟨{ lit := al, witness := awit }, haMem, rfl⟩

omit [DecidableEq F] [DecidableEq Comm] [SampleableType Opening] in
/-- Support of `encryptLeavesM`: decrypting each leaf with `findWitnessFor validAtts` produces
`some s` when `lit ∈ validLits` and `none` otherwise. -/
private theorem encryptLeavesM_decrypt_eq_mask
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (resolveStmt : SignedLit → Option (LinearPairingStmt G₂ GT))
    (validAtts : List (SignedAttestation G₁))
    (hvalid : ∀ a ∈ validAtts, ∃ stmt, resolveStmt a.lit = some stmt ∧
      suite.bp.verifyLinearWitness stmt a.witness = true) :
    ∀ (leaves : List (SignedLit × F)) (encLeaves : List (EncryptedLeaf G₂ F)),
      some encLeaves ∈ support
        (BlobProtocol.encryptLeavesM ($ᵗ F : ProbComp F) suite resolveStmt leaves) →
      (encLeaves.map fun leaf ↦
        match BlobProtocol.findWitnessFor validAtts leaf.lit with
        | none => none
        | some π => some (BonehFranklin.linDecrypt suite.bp suite.hashGTToF π leaf.ct)) =
      (leaves.map fun p ↦
        if (validAtts.map SignedAttestation.lit).contains p.1 then some p.2 else none)
  | [], encLeaves, hmem => by
      simp only [BlobProtocol.encryptLeavesM, support_pure, Set.mem_singleton_iff,
        Option.some.injEq] at hmem
      subst hmem
      rfl
  | (lit, s) :: rest, encLeaves, hmem => by
      simp only [BlobProtocol.encryptLeavesM] at hmem
      cases hst : resolveStmt lit with
      | none =>
          rw [hst] at hmem
          simp at hmem
      | some stmt =>
          rw [hst] at hmem
          simp only [BonehFranklin.linEncryptM, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at hmem
          obtain ⟨ct, ⟨r, _, rfl⟩, tailOpt, htail, hcons⟩ := hmem
          cases tailOpt with
          | none => simp at hcons
          | some tail =>
              simp only [Option.map_some, Option.some.injEq] at hcons
              subst hcons
              have ih := encryptLeavesM_decrypt_eq_mask suite resolveStmt validAtts
                hvalid rest tail htail
              simp only [List.map_cons, ih, List.cons.injEq, and_true]
              have ⟨hNone, hSome⟩ := findWitnessFor_spec validAtts lit
              cases hwit : BlobProtocol.findWitnessFor validAtts lit with
              | none =>
                  rw [hNone hwit]
                  rfl
              | some π =>
                  obtain ⟨hcont, haMem⟩ := hSome π hwit
                  obtain ⟨stmt', hst', hver⟩ := hvalid _ haMem
                  dsimp only at hst' hver
                  rw [hst] at hst'
                  injection hst' with hstEq
                  subst hstEq
                  rw [hcont]
                  simp only [↓reduceIte]
                  rw [BonehFranklin.linDecrypt_of_verify suite.bp suite.hashGTToF
                    stmt π s r hver]

omit [Field F] [DecidableEq F] [SampleableType F] [DecidableEq GT] [DecidableEq Comm]
  [SampleableType Opening] [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT] in
/-- Filtering `validAtts` by a predicate preserves literal consistency (`isConsistentB`). -/
private theorem isConsistentB_filter_atts (validAtts : List (SignedAttestation G₁))
    (pred : SignedAttestation G₁ → Bool)
    (hcons : isConsistentB (validAtts.map SignedAttestation.lit) = true) :
    isConsistentB ((validAtts.filter pred).map SignedAttestation.lit) = true := by
  unfold isConsistentB at hcons ⊢
  rw [List.all_eq_true] at hcons ⊢
  intro l hl
  have hlOrig : l ∈ validAtts.map SignedAttestation.lit := by
    rw [List.mem_map] at hl ⊢
    obtain ⟨a, ha, rfl⟩ := hl
    exact ⟨a, List.mem_of_mem_filter ha, rfl⟩
  have h1 := hcons l hlOrig
  rw [Bool.not_eq_true'] at h1 ⊢
  rw [Bool.eq_false_iff] at h1 ⊢
  intro hneg
  apply h1
  rw [List.contains_iff_mem, List.mem_map] at hneg ⊢
  obtain ⟨a, ha, haLit⟩ := hneg
  exact ⟨a, List.mem_of_mem_filter ha, haLit⟩

/-- **Provable Disclosure Completeness Theorem (`⇐` Direction)**:
Whenever an honestly deposited `ServerBlob` is paired with any candidate witness/attestation list
`atts` whose verified witnesses are consistent and satisfy `blob.policy` (`eval3 == .true`),
`BlobProtocol.disclose` deterministically outputs `some proof` recovering the exact `secret` and
passing public `BlobProtocol.verifyDisclosure`. -/
theorem disclose_deposit_complete
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (resolveStmt : SignedLit → Option (LinearPairingStmt G₂ GT))
    (hsym : ∀ k x, suite.symDecrypt k (suite.symEncryptDet k x) = some x)
    {policy : Policy} (hw : policy.WellFormed)
    (hF : SecretSharing.ValidFieldFor F policy.toNNF)
    (secret : Secret)
    {blob : ServerBlob Comm G₂ F PayloadCt}
    (hblob : some blob ∈ support
      (BlobProtocol.depositM ($ᵗ F : ProbComp F) ($ᵗ Opening : ProbComp Opening)
        suite resolveStmt policy secret))
    (atts : List (SignedAttestation G₁))
    (hcons : isConsistentB
      ((BlobProtocol.verifiedAttestations suite resolveStmt atts).map
        SignedAttestation.lit) = true)
    (hsat : policy.eval3 (envOf
      ((BlobProtocol.verifiedAttestations suite resolveStmt atts).map
        SignedAttestation.lit)) = .true) :
    ∃ proof,
      BlobProtocol.disclose suite resolveStmt blob atts = some proof ∧
      proof.secret = secret ∧
      BlobProtocol.verifyDisclosure suite resolveStmt blob proof = true := by
  have hwfB : policy.wellFormedB = true := hw
  simp only [BlobProtocol.depositM, hwfB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    mem_support_bind_iff] at hblob
  obtain ⟨opening, _, k₀, _, tree, htree, encOpt, henc, hblobEq⟩ := hblob
  cases encOpt with
  | none => simp at hblobEq
  | some encLeaves =>
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hblobEq
      subst hblobEq
      set validAtts := BlobProtocol.verifiedAttestations suite resolveStmt atts
      set validLits := validAtts.map SignedAttestation.lit
      have hdecLeaves := encryptLeavesM_decrypt_eq_mask suite resolveStmt validAtts
        (fun _ ha ↦ mem_verifiedAttestations_spec suite resolveStmt ha)
        tree.flattenLeaves encLeaves henc
      have hskel : tree.skeleton = policy.toNNF :=
        SecretSharing.skeleton_of_mem_support_shareProb policy.toNNF k₀ tree htree
      have hunflat : policy.toNNF.unflattenShares
          (tree.flattenLeaves.map fun p ↦ if validLits.contains p.1 then some p.2 else none) =
          some (tree.mask (fun l ↦ validLits.contains l)) := by
        rw [← hskel]
        exact ShareTree.unflattenShares_flatten_mask (fun l ↦ validLits.contains l) tree
      have hconsProp : Consistent validLits := consistent_of_isConsistentB hcons
      have hnnfSat : policy.toNNF.satisfied validLits = true :=
        (satisfied_toNNF_iff hconsProp hw).mpr hsat
      have hnnfWf : policy.toNNF.WellFormed := Policy.wellFormed_toNNF hw
      have hrec : SecretSharing.reconstructTree (tree.mask (fun l ↦ validLits.contains l)) =
          some k₀ :=
        SecretSharing.reconstruct_share_eq_some hnnfWf hF hnnfSat k₀ htree
      have hsatBeq : (policy.eval3 (envOf validLits) == .true) = true := beq_iff_eq.mpr hsat
      have hdisclose : BlobProtocol.disclose suite resolveStmt
          { policy := policy
            commitment := suite.commitDet secret opening
            encryptedLeaves := encLeaves
            payloadCt := suite.symEncryptDet (suite.kdf k₀) (secret, opening) } atts =
          some {
            secret := secret
            opening := opening
            attestations :=
              match policy.toNNF.minimalWitness (fun l ↦ validLits.contains l) with
              | some minLits => validAtts.filter (fun a ↦ minLits.contains a.lit)
              | none => validAtts
          } := by
        unfold BlobProtocol.disclose
        dsimp only
        dsimp only [validAtts, validLits] at hdecLeaves hunflat
        have hcons' :
            isConsistentB
              ((BlobProtocol.verifiedAttestations suite resolveStmt atts).map
                SignedAttestation.lit) = true := hcons
        have hsatBeq' :
            (policy.eval3
              (envOf ((BlobProtocol.verifiedAttestations suite resolveStmt atts).map
                SignedAttestation.lit)) == .true) = true := hsatBeq
        rw [hwfB, hcons', hsatBeq']
        simp only [eq_self, guard_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        have hunflatAll :
            policy.toNNF.unflattenShares
              (encLeaves.map fun leaf ↦
                match BlobProtocol.findWitnessFor
                    (BlobProtocol.verifiedAttestations suite resolveStmt atts) leaf.lit with
                | none => none
                | some π => some (BonehFranklin.linDecrypt suite.bp suite.hashGTToF π leaf.ct)) =
            some (tree.mask (fun l ↦
              ((BlobProtocol.verifiedAttestations suite resolveStmt atts).map
                SignedAttestation.lit).contains l)) :=
          (congrArg policy.toNNF.unflattenShares hdecLeaves).trans hunflat
        refine Eq.trans (congrFun (congrArg Option.bind hunflatAll) _) ?_
        dsimp only [Option.bind]
        refine Eq.trans (congrFun (congrArg Option.bind hrec) _) ?_
        dsimp only [Option.bind]
        refine Eq.trans
          (congrFun (congrArg Option.bind (hsym (suite.kdf k₀) (secret, opening))) _) ?_
        dsimp only [Option.bind, validAtts, validLits]
        simp only [eq_self, decide_true, guard_true, Option.pure_def]
        rfl
      refine ⟨_, hdisclose, rfl, ?_⟩
      unfold BlobProtocol.verifyDisclosure
      cases hmw : policy.toNNF.minimalWitness (fun l ↦ validLits.contains l) with
      | none =>
          have hallWits : (validAtts.all fun a ↦
              match resolveStmt a.lit with
              | none => false
              | some stmt => suite.bp.verifyLinearWitness stmt a.witness) = true := by
            rw [List.all_eq_true]
            intro a ha
            obtain ⟨stmt, hst, hv⟩ := mem_verifiedAttestations_spec suite resolveStmt ha
            simp [hst, hv]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨hwfB, hallWits⟩, hcons⟩, hsatBeq⟩, trivial⟩
      | some minLits =>
          set witAtts := validAtts.filter (fun a ↦ minLits.contains a.lit)
          have hallWits : (witAtts.all fun a ↦
              match resolveStmt a.lit with
              | none => false
              | some stmt => suite.bp.verifyLinearWitness stmt a.witness) = true := by
            rw [List.all_eq_true]
            intro a ha
            obtain ⟨stmt, hst, hv⟩ :=
              mem_verifiedAttestations_spec suite resolveStmt (List.mem_of_mem_filter ha)
            simp [hst, hv]
          have hwitCons : isConsistentB (witAtts.map SignedAttestation.lit) = true :=
            isConsistentB_filter_atts validAtts _ hcons
          have ⟨hminSub, hminSat⟩ :=
            MonotonePolicy.minimalWitness_sound (fun l ↦ validLits.contains l) policy.toNNF hmw
          have hsubWit : ∀ l : SignedLit, minLits.contains l = true →
              (witAtts.map SignedAttestation.lit).contains l = true := by
            intro l hl
            have hlInValid : validLits.contains l = true :=
              hminSub l (List.contains_iff_mem.mp hl)
            rw [List.contains_iff_mem, List.mem_map] at hlInValid ⊢
            obtain ⟨a, haValid, rfl⟩ := hlInValid
            exact ⟨a, List.mem_filter.mpr ⟨haValid, hl⟩, rfl⟩
          have hwitNnfSat : policy.toNNF.satisfied (witAtts.map SignedAttestation.lit) = true :=
            MonotonePolicy.satisfiedB_mono hsubWit policy.toNNF hminSat
          have hwitEval : policy.eval3 (envOf (witAtts.map SignedAttestation.lit)) = .true :=
            (satisfied_toNNF_iff (consistent_of_isConsistentB hwitCons) hw).mp hwitNnfSat
          have hwitEvalBeq :
              (policy.eval3 (envOf (witAtts.map SignedAttestation.lit)) == .true) = true :=
            beq_iff_eq.mpr hwitEval
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨hwfB, hallWits⟩, hwitCons⟩, hwitEvalBeq⟩, trivial⟩

omit [DecidableEq F] [SampleableType F] [SampleableType Opening] in
/-- **Public Verification Soundness (`⇒` Integrity Direction)**:
Any `proof` accepted by `BlobProtocol.verifyDisclosure` guarantees:
1. `blob.policy` is well-formed;
2. Every witness in `proof.attestations` passes `verifyLinearWitness` under `resolveStmt`;
3. The attested literals `lits` are consistent and satisfy `blob.policy.eval3 (envOf lits) = .true`;
4. `proof.opening` opens `blob.commitment` to `proof.secret`. -/
theorem verifyDisclosure_sound
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (resolveStmt : SignedLit → Option (LinearPairingStmt G₂ GT))
    {blob : ServerBlob Comm G₂ F PayloadCt}
    {proof : DisclosureProof Secret Opening G₁}
    (hver : BlobProtocol.verifyDisclosure suite resolveStmt blob proof = true) :
    let lits := proof.attestations.map SignedAttestation.lit
    blob.policy.WellFormed ∧
    (∀ a ∈ proof.attestations, ∃ stmt, resolveStmt a.lit = some stmt ∧
      suite.bp.verifyLinearWitness stmt a.witness = true) ∧
    Consistent lits ∧
    blob.policy.eval3 (envOf lits) = .true ∧
    suite.commitDet proof.secret proof.opening = blob.commitment := by
  unfold BlobProtocol.verifyDisclosure at hver
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hver
  obtain ⟨⟨⟨⟨hwf, hwits⟩, hconsB⟩, heval⟩, hcomm⟩ := hver
  refine ⟨hwf, ?_, consistent_of_isConsistentB hconsB, heval, hcomm⟩
  rw [List.all_eq_true] at hwits
  intro a ha
  have hs := hwits a ha
  cases hst : resolveStmt a.lit with
  | none => simp [hst] at hs
  | some stmt => exact ⟨stmt, rfl, by simpa [hst] using hs⟩

end CompletenessAndSoundness

/-! ## 2. Commitment Binding (`≤ keyedCRAdvantage`) and BLS Unforgeability (`= cdhExperiment`) -/

section BindingAndUnforgeability

/-- Adversary attempting to produce a commitment and two verified `DisclosureProof`s for distinct
secrets `s₁ ≠ s₂` against a hash-based commitment `H.toCommitment`. -/
def DoubleDisclosureAdversary (K Secret Opening Comm G₁ : Type) : Type :=
  K → ProbComp (Comm × DisclosureProof Secret Opening G₁ × DisclosureProof Secret Opening G₁)

/-- Experiment testing whether `adv` produces two valid openings of a single `blob.commitment`
to distinct secrets `proof₁.secret ≠ p₂.secret` under keyed hash family `H`. -/
def doubleDisclosureExperiment {K Secret Opening Comm G₁ : Type}
    [DecidableEq Secret] [DecidableEq Comm]
    (H : CollisionResistance.KeyedHashFamily K (Secret × Opening) Comm)
    (adv : DoubleDisclosureAdversary K Secret Opening Comm G₁) : ProbComp Bool := do
  let k ← H.keygen
  let (comm, p₁, p₂) ← adv k
  return (decide (p₁.secret ≠ p₂.secret) &&
    decide (H.hash k (p₁.secret, p₁.opening) = comm) &&
    decide (H.hash k (p₂.secret, p₂.opening) = comm))

/-- Canonical reduction from `DoubleDisclosureAdversary` to `CommitmentScheme.BindingAdversary`. -/
def doubleDisclosureToBinding {K Secret Opening Comm G₁ : Type}
    (adv : DoubleDisclosureAdversary K Secret Opening Comm G₁) :
    CommitmentScheme.BindingAdversary K Secret Comm Opening :=
  fun k ↦ do
    let (comm, p₁, p₂) ← adv k
    return (comm, p₁.secret, p₁.opening, p₂.secret, p₂.opening)

/-- **Commitment Binding Bound**: The probability that any adversary produces conflicting accepted
disclosures (`p₁.secret ≠ p₂.secret`) for the same blob commitment under `H.toCommitment` is
bounded by `CollisionResistance.keyedCRAdvantage H`. -/
theorem doubleDisclosure_le_keyedCRAdvantage {K Secret Opening Comm G₁ : Type}
    [SampleableType Opening] [DecidableEq Secret] [DecidableEq Opening] [DecidableEq Comm]
    (H : CollisionResistance.KeyedHashFamily K (Secret × Opening) Comm)
    (adv : DoubleDisclosureAdversary K Secret Opening Comm G₁) :
    𝒟[doubleDisclosureExperiment H adv] {true} ≤
      CollisionResistance.keyedCRAdvantage H
        (CollisionResistance.bindingAdversary_toKeyedCRAdversary
          (doubleDisclosureToBinding adv)) := by
  have heq : doubleDisclosureExperiment H adv =
      (CollisionResistance.KeyedHashFamily.toCommitment H).bindingExperiment
        (doubleDisclosureToBinding adv) := by
    unfold doubleDisclosureExperiment CommitmentScheme.bindingExperiment
      CollisionResistance.KeyedHashFamily.toCommitment doubleDisclosureToBinding
    congr 1; funext k
    simp only [bind_assoc, pure_bind]
  rw [heq]
  exact CollisionResistance.bindingAdvantage_toCommitment_le_keyedCRAdvantage H
    (doubleDisclosureToBinding adv)

/-- **BLS Single-Target Unforgeability = CDH**: On a symmetric bilinear group `(G, G, GT)` whose
pairing with generator `g` is injective (`pair P g = pair Q g → P = Q`), an adversary given
`H₁(lit*) = a • g` and `pk = sk • g` outputs a valid BLS signature `σ` (covering Signers, Time,
and forging around the Regime C `zkVerifierId` bridge) with probability *equal* to
`DiffieHellman.cdhExperiment g adv`. -/
theorem blsSingleForgery_eq_cdh {F G GT : Type} [Field F] [SampleableType F]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    [AddCommGroup GT] [Module F GT] [DecidableEq GT]
    (bp : BilinearPairing F G G GT)
    (hnondeg : ∀ P Q : G, bp.pair P bp.g₂ = bp.pair Q bp.g₂ → P = Q)
    (hg : bp.g₁ = bp.g₂)
    (adv : G → G → G → ProbComp G) :
    (do
      let a ← $ᵗ F
      let sk ← $ᵗ F
      let hLit := a • bp.g₂
      let pk := sk • bp.g₂
      let σ ← adv bp.g₂ hLit pk
      return decide (bp.pair σ bp.g₂ = bp.pair hLit pk)) =
    DiffieHellman.cdhExperiment (F := F) bp.g₂ adv := by
  unfold DiffieHellman.cdhExperiment
  congr 1; funext a
  congr 1; funext sk
  dsimp only
  congr 1; funext σ
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro hp
    have hrhs : bp.pair (a • bp.g₂) (sk • bp.g₂) = bp.pair ((a * sk) • bp.g₂) bp.g₂ := by
      rw [← hg, bp.pair_smul, bp.pair_smul_left, hg]
    exact hnondeg σ ((a * sk) • bp.g₂) (hp.trans hrhs)
  · intro hσ
    subst hσ
    rw [← hg, bp.pair_smul, bp.pair_smul_left, hg]

end BindingAndUnforgeability

/-! ## 3. Linear WE ROM Masking & Selective-Policy IND-CPA Secrecy in `VCVio` -/

section SecrecyReductions

/-- **Linear Pairing WE ROM Leaf Masking Lemma**: When `H₂` has not been queried at
`r • stmt.target`, its output `mask ← $ᵗ F` is uniform, so the leaf ciphertext
`(stmt.bases.map (r • ·), share + mask)` is identically distributed (`=ᵈ`) to
`(stmt.bases.map (r • ·), u)` for `u ← $ᵗ F` — completely independent of `share`. -/
theorem linLeaf_rom_mask_evalDistEq {F G₂ GT : Type}
    [Field F] [SampleableType F]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup GT] [Module F GT]
    (stmt : LinearPairingStmt G₂ GT) (r share : F) :
    (do
      let mask ← ($ᵗ F : ProbComp F)
      pure ({ ephemerals := stmt.bases.map (r • ·), maskedShare := share + mask } :
        LinearLeafCiphertext G₂ F)) =ᵈ
    (do
      let u ← ($ᵗ F : ProbComp F)
      pure ({ ephemerals := stmt.bases.map (r • ·), maskedShare := u } :
        LinearLeafCiphertext G₂ F)) := by
  have hbij : Function.Bijective (fun m : F ↦ share + m) :=
    ⟨fun _ _ h ↦ add_left_cancel h, fun u ↦ ⟨u - share, add_sub_cancel share u⟩⟩
  have hmap := SampleableType.map_uniformSample_evalDistEq_of_bijective hbij
  have hb := EvalDistEq.bind_left hmap
    (fun u : F ↦ pure ({ ephemerals := stmt.bases.map (r • ·), maskedShare := u } :
      LinearLeafCiphertext G₂ F))
  simpa [← bind_pure_comp, bind_assoc] using hb

/-- Simulate the Linear WE leaf ciphertexts from a masked `ShareTree (Option F)`:
- on authorized leaves (`some share`), encrypts `share` honestly using `linEncryptM`;
- on unauthorized leaves (`none`, after ROM masking), samples uniform `u ← $ᵗ F`. -/
def simLeafCiphertexts {F G₁ G₂ GT : Type} [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup GT] [Module F GT]
    (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F)
    (stmtOf : SignedLit → LinearPairingStmt G₂ GT) :
    List (SignedLit × Option F) → ProbComp (List (EncryptedLeaf G₂ F))
  | [] => pure []
  | (lit, some s) :: rest => do
      let ct ← BonehFranklin.linEncryptM ($ᵗ F) bp hashGTToF (stmtOf lit) s
      let tail ← simLeafCiphertexts bp hashGTToF stmtOf rest
      pure ({ lit := lit, ct := ct } :: tail)
  | (lit, none) :: rest => do
      let r ← $ᵗ F
      let u ← $ᵗ F
      let tail ← simLeafCiphertexts bp hashGTToF stmtOf rest
      let ct : LinearLeafCiphertext G₂ F :=
        { ephemerals := (stmtOf lit).bases.map (r • ·), maskedShare := u }
      pure ({ lit := lit, ct := ct } :: tail)

/-- **Idealized Leaf View Independence**: Whenever `Consistent authLits` holds and
`policy.eval3 (envOf authLits) ≠ .true`, the simulated leaf ciphertext vector generated from
`shareProb policy.toNNF k₀` has *identical distribution* (`=ᵈ`) for any two `k₀, k₁ : F`. -/
theorem idealLeaves_evalDistEq_of_unsatisfied {F G₁ G₂ GT : Type}
    [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup GT] [Module F GT]
    (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F)
    (stmtOf : SignedLit → LinearPairingStmt G₂ GT)
    {policy : Policy} (hw : policy.WellFormed)
    (hF : SecretSharing.ValidFieldFor F policy.toNNF)
    {authLits : List SignedLit} (hcons : Consistent authLits)
    (hunsat : policy.eval3 (envOf authLits) ≠ .true)
    (k₀ k₁ : F) :
    (do
      let tree ← SecretSharing.shareProb policy.toNNF k₀
      simLeafCiphertexts bp hashGTToF stmtOf
        ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)) =ᵈ
    (do
      let tree ← SecretSharing.shareProb policy.toNNF k₁
      simLeafCiphertexts bp hashGTToF stmtOf
        ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)) := by
  have hnnfWf : policy.toNNF.WellFormed := Policy.wellFormed_toNNF hw
  have hnnfUnsat : policy.toNNF.satisfiedB (fun l ↦ authLits.contains l) = false := by
    cases hs : policy.toNNF.satisfiedB (fun l ↦ authLits.contains l) with
    | false => rfl
    | true =>
        exfalso
        exact hunsat ((satisfied_toNNF_iff hcons hw).mp hs)
  have hpriv := SecretSharing.shareProb_mask_unauthorized_evalDistEq
    (fun l ↦ authLits.contains l) hF policy.toNNF hnnfWf (Nat.le_refl _) hnnfUnsat k₀ k₁
  have hb := EvalDistEq.bind_left hpriv
    (fun mtree ↦ simLeafCiphertexts bp hashGTToF stmtOf mtree.flattenLeaves)
  simpa [← bind_pure_comp, bind_assoc] using hb

/-! ### Selective-Policy IND-CPA Hybrid Reduction to `SymmEncAlg` + `CommitmentScheme` -/

/-- Selective-policy IND-CPA adversary against the idealized-leaf `VeriDisclose` blob Deposit:
given commitment parameters `pp`, chooses secrets `(s₁, s₀)` and distinguishes the deposited
`(comm, leafCts, payloadCt)` for `b = true` (`s₁`) vs `b = false` (`s₀`). -/
structure SelectiveBlobAdversary (PP Secret Comm G₂ F PayloadCt : Type) where
  /-- State carried from challenge selection to guessing phase. -/
  State : Type
  /-- Choose `(s₁, s₀, state)` given public commitment parameters `pp`. -/
  chooseSecrets : PP → ProbComp (Secret × Secret × State)
  /-- Guess hidden bit `b` from `(comm, leafCts, payloadCt)`. -/
  distinguish : State → (Comm × List (EncryptedLeaf G₂ F) × PayloadCt) → ProbComp Bool

/-- Branch `b` of the idealized-leaf selective-policy IND-CPA game. -/
def selectiveIdealBranch {PP F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt : Type}
    [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup GT] [Module F GT]
    (cs : CommitmentScheme PP Secret Comm Opening)
    (sym : SymmEncAlg ProbComp (Secret × Opening) SymKey PayloadCt)
    (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F)
    (stmtOf : SignedLit → LinearPairingStmt G₂ GT)
    (policy : Policy) (authLits : List SignedLit)
    (adv : SelectiveBlobAdversary PP Secret Comm G₂ F PayloadCt)
    (b : Bool) : ProbComp Bool := do
  let pp ← cs.setup
  let (s₁, s₀, st) ← adv.chooseSecrets pp
  let k ← sym.keygen
  let k₀ ← $ᵗ F
  let (c₁, d₁) ← cs.commit pp s₁
  let (c₀, d₀) ← cs.commit pp s₀
  let tree ← SecretSharing.shareProb policy.toNNF k₀
  let leaves ← simLeafCiphertexts bp hashGTToF stmtOf
    ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)
  let payload ← sym.encrypt k (if b then (s₁, d₁) else (s₀, d₀))
  adv.distinguish st (if b then c₁ else c₀, leaves, payload)

/-- Intermediate hybrid: commitment uses `c₁` (`s₁`), while DEM payload encrypts `(s₀, d₀)`. -/
def selectiveHybridMid {PP F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt : Type}
    [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup GT] [Module F GT]
    (cs : CommitmentScheme PP Secret Comm Opening)
    (sym : SymmEncAlg ProbComp (Secret × Opening) SymKey PayloadCt)
    (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F)
    (stmtOf : SignedLit → LinearPairingStmt G₂ GT)
    (policy : Policy) (authLits : List SignedLit)
    (adv : SelectiveBlobAdversary PP Secret Comm G₂ F PayloadCt) : ProbComp Bool := do
  let pp ← cs.setup
  let (s₁, s₀, st) ← adv.chooseSecrets pp
  let k ← sym.keygen
  let (c₁, _d₁) ← cs.commit pp s₁
  let (_c₀, d₀) ← cs.commit pp s₀
  let tree ← SecretSharing.shareProb policy.toNNF 0
  let leaves ← simLeafCiphertexts bp hashGTToF stmtOf
    ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)
  let payload ← sym.encrypt k (s₀, d₀)
  adv.distinguish st (c₁, leaves, payload)

/-- Reduction from `SelectiveBlobAdversary` to `SymmEncAlg.IND_CPA_OneTime_Adversary`. -/
def toSymINDCPAAdversary {PP F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt : Type}
    [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup GT] [Module F GT]
    (cs : CommitmentScheme PP Secret Comm Opening)
    (sym : SymmEncAlg ProbComp (Secret × Opening) SymKey PayloadCt)
    (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F)
    (stmtOf : SignedLit → LinearPairingStmt G₂ GT)
    (policy : Policy) (authLits : List SignedLit)
    (adv : SelectiveBlobAdversary PP Secret Comm G₂ F PayloadCt) :
    SymmEncAlg.IND_CPA_OneTime_Adversary sym where
  State := adv.State × Comm × List (EncryptedLeaf G₂ F)
  chooseMessages := do
    let pp ← cs.setup
    let (s₁, s₀, st) ← adv.chooseSecrets pp
    let (c₁, d₁) ← cs.commit pp s₁
    let (_c₀, d₀) ← cs.commit pp s₀
    let tree ← SecretSharing.shareProb policy.toNNF 0
    let leaves ← simLeafCiphertexts bp hashGTToF stmtOf
      ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)
    return ((s₁, d₁), (s₀, d₀), (st, c₁, leaves))
  distinguish := fun ⟨st, c₁, leaves⟩ payload ↦
    adv.distinguish st (c₁, leaves, payload)

/-- Reduction from `SelectiveBlobAdversary` to `CommitmentScheme.HidingAdversary`. -/
def toCommitmentHidingAdversary {PP F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt : Type}
    [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup GT] [Module F GT]
    (cs : CommitmentScheme PP Secret Comm Opening)
    (sym : SymmEncAlg ProbComp (Secret × Opening) SymKey PayloadCt)
    (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F)
    (stmtOf : SignedLit → LinearPairingStmt G₂ GT)
    (policy : Policy) (authLits : List SignedLit)
    (adv : SelectiveBlobAdversary PP Secret Comm G₂ F PayloadCt) :
    CommitmentScheme.HidingAdversary PP Secret Comm where
  State := PP × Secret × adv.State
  chooseMessages pp := do
    let (s₁, s₀, st) ← adv.chooseSecrets pp
    return (s₁, s₀, (pp, s₀, st))
  distinguish := fun ⟨pp, s₀, st⟩ commChall ↦ do
    let k ← sym.keygen
    let (_c₀, d₀) ← cs.commit pp s₀
    let tree ← SecretSharing.shareProb policy.toNNF 0
    let leaves ← simLeafCiphertexts bp hashGTToF stmtOf
      ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)
    let payload ← sym.encrypt k (s₀, d₀)
    adv.distinguish st (commChall, leaves, payload)

/-- **Selective-Policy IND-CPA Triangle Bound**:
Under an unsatisfied consistent literal set `authLits` (`policy.eval3 (envOf authLits) ≠ .true`),
replacing `k₀ ← $ᵗ F` with `0` preserves both branches (`=ᵈ`), and by `Measure.boolDist_triangle`,
the distinguishing distance between `selectiveIdealBranch … true` and `selectiveIdealBranch … false`
is bounded by the DEM hop plus the commitment-hiding hop across all four disclosure regimes. -/
theorem selectivePolicy_boolDist_le {PP F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt : Type}
    [Field F] [SampleableType F]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup GT] [Module F GT]
    (cs : CommitmentScheme PP Secret Comm Opening)
    (sym : SymmEncAlg ProbComp (Secret × Opening) SymKey PayloadCt)
    (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F)
    (stmtOf : SignedLit → LinearPairingStmt G₂ GT)
    {policy : Policy} (hw : policy.WellFormed)
    (hF : SecretSharing.ValidFieldFor F policy.toNNF)
    {authLits : List SignedLit} (hcons : Consistent authLits)
    (hunsat : policy.eval3 (envOf authLits) ≠ .true)
    (adv : SelectiveBlobAdversary PP Secret Comm G₂ F PayloadCt) :
    let G (b : Bool) :=
      selectiveIdealBranch cs sym bp hashGTToF stmtOf policy authLits adv b
    let G_mid := selectiveHybridMid cs sym bp hashGTToF stmtOf policy authLits adv
    let G_zero (b : Bool) : ProbComp Bool := do
      let pp ← cs.setup
      let (s₁, s₀, st) ← adv.chooseSecrets pp
      let k ← sym.keygen
      let (c₁, d₁) ← cs.commit pp s₁
      let (c₀, d₀) ← cs.commit pp s₀
      let tree ← SecretSharing.shareProb policy.toNNF 0
      let leaves ← simLeafCiphertexts bp hashGTToF stmtOf
        ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)
      let payload ← sym.encrypt k (if b then (s₁, d₁) else (s₀, d₀))
      adv.distinguish st (if b then c₁ else c₀, leaves, payload)
    (𝒟[G true]).boolDist (𝒟[G false]) ≤
      (𝒟[G_zero true]).boolDist (𝒟[G_mid]) + (𝒟[G_mid]).boolDist (𝒟[G_zero false]) := by
  intro G G_mid G_zero
  have hEqBranch (b : Bool) : G b =ᵈ G_zero b := by
    unfold G G_zero selectiveIdealBranch
    refine EvalDistEq.bind_right cs.setup fun pp ↦ ?_
    refine EvalDistEq.bind_right (adv.chooseSecrets pp) fun ⟨s₁, s₀, st⟩ ↦ ?_
    refine EvalDistEq.bind_right sym.keygen fun k ↦ ?_
    have hLeafEq : ∀ k₀ : F,
        (do
          let (c₁, d₁) ← cs.commit pp s₁
          let (c₀, d₀) ← cs.commit pp s₀
          let tree ← SecretSharing.shareProb policy.toNNF k₀
          let leaves ← simLeafCiphertexts bp hashGTToF stmtOf
            ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)
          let payload ← sym.encrypt k (if b then (s₁, d₁) else (s₀, d₀))
          adv.distinguish st (if b then c₁ else c₀, leaves, payload)) =ᵈ
        (do
          let (c₁, d₁) ← cs.commit pp s₁
          let (c₀, d₀) ← cs.commit pp s₀
          let tree ← SecretSharing.shareProb policy.toNNF 0
          let leaves ← simLeafCiphertexts bp hashGTToF stmtOf
            ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)
          let payload ← sym.encrypt k (if b then (s₁, d₁) else (s₀, d₀))
          adv.distinguish st (if b then c₁ else c₀, leaves, payload)) := by
      intro k₀
      refine EvalDistEq.bind_right (cs.commit pp s₁) fun ⟨c₁, d₁⟩ ↦ ?_
      refine EvalDistEq.bind_right (cs.commit pp s₀) fun ⟨c₀, d₀⟩ ↦ ?_
      have hideal := idealLeaves_evalDistEq_of_unsatisfied bp hashGTToF stmtOf
        hw hF hcons hunsat k₀ 0
      have hb := EvalDistEq.bind_left hideal fun leaves ↦ do
        let payload ← sym.encrypt k (if b then (s₁, d₁) else (s₀, d₀))
        adv.distinguish st (if b then c₁ else c₀, leaves, payload)
      simpa [bind_assoc] using hb
    have hdrop : (do
        let k₀ ← ($ᵗ F : ProbComp F)
        let (c₁, d₁) ← cs.commit pp s₁
        let (c₀, d₀) ← cs.commit pp s₀
        let tree ← SecretSharing.shareProb policy.toNNF 0
        let leaves ← simLeafCiphertexts bp hashGTToF stmtOf
          ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)
        let payload ← sym.encrypt k (if b then (s₁, d₁) else (s₀, d₀))
        adv.distinguish st (if b then c₁ else c₀, leaves, payload)) =ᵈ
        (do
        let (c₁, d₁) ← cs.commit pp s₁
        let (c₀, d₀) ← cs.commit pp s₀
        let tree ← SecretSharing.shareProb policy.toNNF 0
        let leaves ← simLeafCiphertexts bp hashGTToF stmtOf
          ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)
        let payload ← sym.encrypt k (if b then (s₁, d₁) else (s₀, d₀))
        adv.distinguish st (if b then c₁ else c₀, leaves, payload)) := by
      refine EvalDistEq.of_evalDist_eq ?_
      exact OracleComp.evalDist_bind_const ($ᵗ F) _
    exact (EvalDistEq.bind_right ($ᵗ F) hLeafEq).trans hdrop
  rw [(hEqBranch true).evalDist_eq, (hEqBranch false).evalDist_eq]
  exact Measure.boolDist_triangle (𝒟[G_zero true]) (𝒟[G_mid]) (𝒟[G_zero false])

end SecrecyReductions

end VeriDisclose.Crypto
