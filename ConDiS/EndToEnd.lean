/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ConDiS.UI.Proofs
public import ConDiS.Wire.Proofs
public import ConDiS.Crypto.Security

/-!
# Guarantees for policies constructed in the Studio

Let `s` be the state after a finite sequence of editor actions from the initial state, and
let `p` be its canvas policy.

- **Studio semantics.** The state satisfies the editor invariant, the policy round-trips through
  its frame codec, and the root layout status equals the three-valued evaluation of `p`.
- **Disclosure.** Assuming correct symmetric decryption and a valid sharing field for `p`,
  consistent verified evidence making the canvas true recovers the secret from every possible
  successful deposit. Every accepted proof for a blob carrying `p` gives a matching opening
  and consistent, individually verified evidence making the canvas true.
- **Selective confidentiality.** Fix consistent evidence under which the canvas is false or
  unknown, and a valid sharing field. In the ideal experiment, the distance between the two
  challenge branches is bounded by the sum of the payload and commitment hybrid distances.
-/

@[expose] public section

namespace ConDiS

open OracleComp MeasureTheory
open ConDiS.UI
open ConDiS.Wire
open ConDiS.Crypto

/-- Folding any sequence of `UIAction`s from a well-formed studio state preserves
`WellFormedEditor`. -/
theorem foldl_update_preserves_wellFormed :
    ∀ (acts : List UIAction) (s : EditorState),
      WellFormedEditor s → WellFormedEditor (acts.foldl EditorState.update s)
  | [], _, hs => hs
  | a :: acts, s, hs =>
      foldl_update_preserves_wellFormed acts (s.update a) (update_preserves_wellFormed s a hs)

/-- Every editor action trace from the initial state leaves a well-formed state and canvas
policy. The policy round-trips through its frame codec. For every valuation and witness cut,
the root layout status equals both the canvas evaluation and the policy evaluation. -/
-- ANCHOR: studio_session_wellFormed_and_svg_sound
theorem studio_session_wellFormed_and_svg_sound (acts : List UIAction)
    (env : EventAtom → TriVal) (cut : List EventAtom) :
    let s := acts.foldl EditorState.update initialEditorState
    WellFormedEditor s ∧
    s.canvas.toPolicy.WellFormed ∧
    decodePolicyFrames (encodePolicyFrames s.canvas.toPolicy) = some s.canvas.toPolicy ∧
    ∃ rootPn rest,
      (computeLayout env cut s.canvas).nodes = rootPn :: rest ∧
      rootPn.status = s.canvas.evalVisual env ∧
      s.canvas.evalVisual env = s.canvas.toPolicy.eval3 env
-- ANCHOR_END: studio_session_wellFormed_and_svg_sound
    := by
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

/-- Fix the canvas policy after any sequence of editor actions from the initial state.
Assume correct symmetric decryption and a valid sharing field for the compiled policy.

- For any possible successful deposit, consistent verified evidence making the canvas true
  yields an accepted disclosure of the original secret.
- For any blob carrying this policy, an accepted proof opens its commitment and supplies
  consistent, individually verified witnesses making the canvas true. -/
-- ANCHOR: endToEnd_visual_disclosure_iff
theorem endToEnd_visual_disclosure_iff
    (acts : List UIAction)
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (resolveStmt : SignedLit → Option (LinearPairingStmt G₂ GT))
    (hsym : ∀ k x, suite.symDecrypt k (suite.symEncryptDet k x) = some x)
    (hF : SecretSharing.ValidFieldFor F
      (acts.foldl EditorState.update initialEditorState).canvas.toPolicy.toNNF)
    (secret : Secret) :
    let s := acts.foldl EditorState.update initialEditorState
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
    (∀ {blob : ServerBlob Comm G₂ F PayloadCt} {proof : DisclosureProof Secret Opening G₁},
      blob.policy = s.canvas.toPolicy →
      BlobProtocol.verifyDisclosure suite resolveStmt blob proof = true →
      let proofLits := proof.attestations.map SignedAttestation.lit
      Consistent proofLits ∧
      (∀ a ∈ proof.attestations, ∃ stmt, resolveStmt a.lit = some stmt ∧
        suite.bp.verifyLinearWitness stmt a.witness = true) ∧
      suite.commitDet proof.secret proof.opening = blob.commitment ∧
      s.canvas.evalVisual (envOf proofLits) = .true)
-- ANCHOR_END: endToEnd_visual_disclosure_iff
    := by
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
/-- Fix a reachable canvas and consistent evidence under which it is false or unknown.
Assume a valid sharing field for the compiled policy. For every selective adversary, the
difference in acceptance probability between the two ideal branches is bounded by the sum of
the payload and commitment hybrid distances with root scalar zero. -/
-- ANCHOR: endToEnd_visual_confidentiality_bound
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
      (𝒟[G_zero true]).boolDist (𝒟[G_mid]) + (𝒟[G_mid]).boolDist (𝒟[G_zero false])
-- ANCHOR_END: endToEnd_visual_confidentiality_bound
    := by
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

end ConDiS
