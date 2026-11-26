/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VeriDisclose.UI.Proofs
public import VeriDisclose.Wire.Proofs
public import VeriDisclose.Crypto.Security

/-!
# Master End-to-End Composition Theorems for `VeriDisclose`

Connects all five layers of `VeriDisclose` — interactive Visual Policy Studio (`EditorState`,
`UIAction`, SVG `CircuitLayout`), canonical `WireFrame` codecs, Kleene three-valued epistemic
NNF compilation, hierarchical Lagrange secret sharing, and `VCVio` Multi-Term Linear Pairing
Witness Encryption (covering Signers, Time, Regime C Stateless zkSNARK Bridge, and Regime A
Signer-Free KZG WE) — into unified end-to-end theorems:

1. **Interactive Studio Well-Formedness & SVG Fidelity
   (`studio_session_wellFormed_and_svg_sound`)**:
   Starting from `initialEditorState` and applying *any* sequence of user UI actions `acts`,
   the resulting studio state `s` satisfies `WellFormedEditor s`, its wire-encoded policy
   round-trips losslessly, and the root SVG node card displays `s.canvas.evalVisual env`.
2. **End-to-End Visual Disclosure Iff Theorem (`endToEnd_visual_disclosure_iff`)**:
   - **Completeness (`⇐`)**: Whenever verified linear pairing witnesses/attestations are consistent
     and evaluate `s.canvas` to `.true`, `BlobProtocol.disclose` deterministically recovers
     `secret` with a proof accepted by `BlobProtocol.verifyDisclosure`.
   - **Soundness (`⇒`)**: Conversely, *any* `proof` accepted by `BlobProtocol.verifyDisclosure`
     for `blob` guarantees that its witnesses pass `verifyLinearWitness`, are consistent, open
     `blob.commitment` to `proof.secret`, and evaluate `s.canvas` to `.true`.
   - **Secrecy (`⇒`)**: Whenever consistent witnesses evaluate `s.canvas` to `≠ .true`, the
     idealized leaf share view is perfectly secret-independent (`=ᵈ`) and the selective IND-CPA
     distinguishing distance satisfies `Crypto.selectivePolicy_boolDist_le`.
-/

@[expose] public section

namespace VeriDisclose

open OracleComp MeasureTheory
open VeriDisclose.UI
open VeriDisclose.Wire
open VeriDisclose.Crypto

/-- Folding any sequence of `UIAction`s from a well-formed studio state preserves
`WellFormedEditor`. -/
theorem foldl_update_preserves_wellFormed :
    ∀ (acts : List UIAction) (s : EditorState),
      WellFormedEditor s → WellFormedEditor (acts.foldl EditorState.update s)
  | [], _, hs => hs
  | a :: acts, s, hs =>
      foldl_update_preserves_wellFormed acts (s.update a) (update_preserves_wellFormed s a hs)

/-- **End-to-End Studio Session & Codec Integrity**:
After any sequence of interactive edits `acts : List UIAction` from `initialEditorState`, let
`s := acts.foldl EditorState.update initialEditorState`. Then:
1. `WellFormedEditor s` and `s.canvas.toPolicy.WellFormed` hold;
2. `decodePolicyFrames (encodePolicyFrames s.canvas.toPolicy) = some s.canvas.toPolicy`;
3. For any valuation `env` and active witness cut `cut`, the root SVG gate/leaf card rendered by
   `computeLayout env cut s.canvas` displays
   `s.canvas.evalVisual env = s.canvas.toPolicy.eval3 env`. -/
theorem studio_session_wellFormed_and_svg_sound (acts : List UIAction)
    (env : EventAtom → TriVal) (cut : List EventAtom) :
    let s := acts.foldl EditorState.update initialEditorState
    WellFormedEditor s ∧
    s.canvas.toPolicy.WellFormed ∧
    decodePolicyFrames (encodePolicyFrames s.canvas.toPolicy) = some s.canvas.toPolicy ∧
    ∃ rootPn rest,
      (computeLayout env cut s.canvas).nodes = rootPn :: rest ∧
      rootPn.status = s.canvas.evalVisual env ∧
      s.canvas.evalVisual env = s.canvas.toPolicy.eval3 env := by
  intro s
  have hwfEd : WellFormedEditor s :=
    foldl_update_preserves_wellFormed acts initialEditorState initialEditorState_wellFormed
  have hpolWf : s.canvas.toPolicy.WellFormed :=
    CanvasNode.toPolicy_wellFormed hwfEd.1
  have hcodec := decodePolicyFrames_encodePolicyFrames s.canvas.toPolicy
  have hev := visualEval_eq_policyEval env s.canvas hwfEd.1
  obtain ⟨rootPn, rest, hnodes, _, _, hst⟩ :=
    computeLayout_root_status_eq_policyEval env cut hwfEd.1
  exact ⟨hwfEd, hpolWf, hcodec, rootPn, rest, hnodes, hst.trans hev.symm, hev⟩

section MasterIff

variable {F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt : Type}
  [Field F] [DecidableEq F] [SampleableType F]
  [DecidableEq GT] [DecidableEq Comm] [SampleableType Opening]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

/-- **Master End-to-End Conditional Secret Disclosure Theorem (`⇐` and `⇒`)**:
Unifies the Visual Policy Studio with `BlobProtocol` across any `resolveStmt` (in particular
`hybridStmtResolver` spanning Signers, Time, Regime C Stateless zkSNARK Bridge, and Regime A
Signer-Free KZG Linear WE). -/
theorem endToEnd_visual_disclosure_iff
    (acts : List UIAction)
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (resolveStmt : SignedLit → Option (LinearPairingStmt G₂ GT))
    (hsym : ∀ k x, suite.symDecrypt k (suite.symEncryptDet k x) = some x)
    (hF : SecretSharing.ValidFieldFor F
      (acts.foldl EditorState.update initialEditorState).canvas.toPolicy.toNNF)
    (secret : Secret) :
    let s := acts.foldl EditorState.update initialEditorState
    -- (⇐) Completeness from visual `.true` to verified cryptographic disclosure
    (∀ {blob : ServerBlob Comm G₂ F PayloadCt},
      some blob ∈ support
        (BlobProtocol.depositM ($ᵗ F : ProbComp F) ($ᵗ Opening : ProbComp Opening)
          suite resolveStmt s.canvas.toPolicy secret) →
      ∀ (atts : List (SignedAttestation G₁)),
        let validLits :=
          (BlobProtocol.verifiedAttestations suite resolveStmt atts).map SignedAttestation.lit
        isConsistentB validLits = true →
        s.canvas.evalVisual (envOf validLits) = .true →
        ∃ proof,
          BlobProtocol.disclose suite resolveStmt blob atts = some proof ∧
          proof.secret = secret ∧
          BlobProtocol.verifyDisclosure suite resolveStmt blob proof = true) ∧
    -- (⇒) Soundness from accepted cryptographic proof back to visual `.true` + binding
    (∀ {blob : ServerBlob Comm G₂ F PayloadCt} {proof : DisclosureProof Secret Opening G₁},
      blob.policy = s.canvas.toPolicy →
      BlobProtocol.verifyDisclosure suite resolveStmt blob proof = true →
      let proofLits := proof.attestations.map SignedAttestation.lit
      Consistent proofLits ∧
      (∀ a ∈ proof.attestations, ∃ stmt, resolveStmt a.lit = some stmt ∧
        suite.bp.verifyLinearWitness stmt a.witness = true) ∧
      suite.commitDet proof.secret proof.opening = blob.commitment ∧
      s.canvas.evalVisual (envOf proofLits) = .true) := by
  intro s
  have hwfEd : WellFormedEditor s :=
    foldl_update_preserves_wellFormed acts initialEditorState initialEditorState_wellFormed
  have hpolWf : s.canvas.toPolicy.WellFormed :=
    CanvasNode.toPolicy_wellFormed hwfEd.1
  constructor
  · intro blob hblob atts validLits hcons hvis
    have hpolEval : s.canvas.toPolicy.eval3 (envOf validLits) = .true := by
      rw [← visualEval_eq_policyEval (envOf validLits) s.canvas hwfEd.1]
      exact hvis
    exact disclose_deposit_complete suite resolveStmt hsym hpolWf hF secret
      hblob atts hcons hpolEval
  · intro blob proof hpolEq hver
    obtain ⟨_, hwits, hcons, heval, hcomm⟩ :=
      verifyDisclosure_sound suite resolveStmt hver
    rw [hpolEq] at heval
    have hvis : s.canvas.evalVisual (envOf (proof.attestations.map SignedAttestation.lit)) =
        .true := by
      rw [visualEval_eq_policyEval _ s.canvas hwfEd.1]
      exact heval
    exact ⟨hcons, hwits, hcomm, hvis⟩

omit [DecidableEq F] [DecidableEq GT] [DecidableEq Comm] [SampleableType Opening] in
/-- **End-to-End Visual Confidentiality Theorem (`⇒` Secrecy before Visual Policy Satisfaction)**:
Whenever `s := acts.foldl EditorState.update initialEditorState` and a consistent set of literals
`authLits` does *not* make `s.canvas` evaluate to `.true`, the selective-policy IND-CPA
distinguishing distance satisfies `selectivePolicy_boolDist_le`. -/
theorem endToEnd_visual_confidentiality_bound
    {PP : Type}
    (acts : List UIAction)
    (cs : CommitmentScheme PP Secret Comm Opening)
    (sym : SymmEncAlg ProbComp (Secret × Opening) SymKey PayloadCt)
    (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F)
    (stmtOf : SignedLit → LinearPairingStmt G₂ GT)
    (hF : SecretSharing.ValidFieldFor F
      (acts.foldl EditorState.update initialEditorState).canvas.toPolicy.toNNF)
    {authLits : List SignedLit} (hcons : Consistent authLits)
    (hvisUnsat :
      (acts.foldl EditorState.update initialEditorState).canvas.evalVisual
        (envOf authLits) ≠ .true)
    (adv : SelectiveBlobAdversary PP Secret Comm G₂ F PayloadCt) :
    let pol := (acts.foldl EditorState.update initialEditorState).canvas.toPolicy
    let G (b : Bool) :=
      selectiveIdealBranch cs sym bp hashGTToF stmtOf pol authLits adv b
    let G_mid :=
      selectiveHybridMid cs sym bp hashGTToF stmtOf pol authLits adv
    let G_zero (b : Bool) : ProbComp Bool := do
      let pp ← cs.setup
      let (s₁, s₀, st) ← adv.chooseSecrets pp
      let k ← sym.keygen
      let (c₁, d₁) ← cs.commit pp s₁
      let (c₀, d₀) ← cs.commit pp s₀
      let tree ← SecretSharing.shareProb pol.toNNF 0
      let leaves ← simLeafCiphertexts bp hashGTToF stmtOf
        ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves)
      let payload ← sym.encrypt k (if b then (s₁, d₁) else (s₀, d₀))
      adv.distinguish st (if b then c₁ else c₀, leaves, payload)
    (𝒟[G true]).boolDist (𝒟[G false]) ≤
      (𝒟[G_zero true]).boolDist (𝒟[G_mid]) + (𝒟[G_mid]).boolDist (𝒟[G_zero false]) := by
  set s := acts.foldl EditorState.update initialEditorState
  have hwfEd : WellFormedEditor s :=
    foldl_update_preserves_wellFormed acts initialEditorState initialEditorState_wellFormed
  have hpolWf : s.canvas.toPolicy.WellFormed :=
    CanvasNode.toPolicy_wellFormed hwfEd.1
  have hpolUnsat : s.canvas.toPolicy.eval3 (envOf authLits) ≠ .true := by
    rw [← visualEval_eq_policyEval (envOf authLits) s.canvas hwfEd.1]
    exact hvisUnsat
  exact selectivePolicy_boolDist_le cs sym bp hashGTToF stmtOf
    hpolWf hF hcons hpolUnsat adv

end MasterIff

end VeriDisclose
