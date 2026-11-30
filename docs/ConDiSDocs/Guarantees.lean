import ConDiSDocs.Common
import ConDiS.EndToEnd

/-! Studio invariants, disclosure correctness, and selective confidentiality. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External
open Informal

#doc (Manual) "Application guarantees" =>

A Studio policy specifies which evidence permits disclosure of a deposited secret. The results
below connect an edited canvas to its policy, state when disclosure succeeds and what public
verification certifies, and bound what a selective adversary can distinguish in the ideal game.

# The Studio and its policy

:::defTitle "def-editor-invariant" "Well-formed editor state"
:::

::::definition "def-editor-invariant" (lean := "ConDiS.UI.WellFormedEditor")
An editor state is well formed when its design and lock canvases are well formed, the selected
path identifies a node in the design canvas, and every saved policy and every policy instance
carries a well-formed policy. In particular, threshold gates have a threshold between one and
their number of children.

```anchor WellFormedEditor (project := ".") (module := ConDiS.UI.Proofs)
def WellFormedEditor (s : EditorState) : Prop :=
  s.canvas.WellFormed ∧
  (s.canvas.nodeAt? s.selectedPath).isSome = true ∧
  s.lockCanvas.WellFormed ∧
  (∀ sp ∈ s.savedPolicies, sp.policy.WellFormed) ∧
  (∀ inst ∈ s.policyInstances, inst.policy.WellFormed)
```
::::

:::defTitle "thm-frame-roundtrips" "Frame decoding recovers the encoded value"
:::

::::theorem "thm-frame-roundtrips" (lean := "ConDiS.Wire.decodePolicyFrames_encodePolicyFrames, ConDiS.Wire.decodeBlobFrames_encodeBlobFrames, ConDiS.Wire.decodeProofFrames_encodeProofFrames")
For every policy, executable server blob, or executable disclosure proof, decoding its encoded
sequence of wire frames returns the original value. The statement concerns the corresponding
frame encoder and decoder for each of the three types.

```anchor decodePolicyFrames_encodePolicyFrames (project := ".") (module := ConDiS.Wire.Proofs)
theorem decodePolicyFrames_encodePolicyFrames (p : Policy) :
    decodePolicyFrames (encodePolicyFrames p) = some p
```

```anchor decodeBlobFrames_encodeBlobFrames (project := ".") (module := ConDiS.Wire.Proofs)
theorem decodeBlobFrames_encodeBlobFrames (b : ExecServerBlob) :
    decodeBlobFrames (encodeBlobFrames b) = some b
```

```anchor decodeProofFrames_encodeProofFrames (project := ".") (module := ConDiS.Wire.Proofs)
theorem decodeProofFrames_encodeProofFrames (pr : ExecDisclosureProof) :
    decodeProofFrames (encodeProofFrames pr) = some pr
```
::::

:::defTitle "thm-studio-session" "The root status agrees with the policy"
:::

::::theorem "thm-studio-session" (lean := "ConDiS.studio_session_wellFormed_and_svg_sound") (uses := "def-editor-invariant, thm-frame-roundtrips")
Start from the initial editor state and apply any finite sequence of editor actions. The final
state satisfies the {bpref "def-editor-invariant"}[editor invariant]. Its design canvas denotes
a well-formed policy that round-trips through the {bpref "thm-frame-roundtrips"}[frame codec].

For every three-valued assignment to events and every selection of events to highlight, the first
node in the computed layout is the root. Its status equals the canvas evaluation and the policy
evaluation under that assignment. The three possible values are true, false, and unknown.

```anchor studio_session_wellFormed_and_svg_sound (project := ".") (module := ConDiS.EndToEnd)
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
```
::::

# Deposit and disclosure

:::defTitle "def-blob-protocol" "Deposit, disclose, and verify"
:::

::::definition "def-blob-protocol" (lean := "ConDiS.BlobProtocol.depositM, ConDiS.BlobProtocol.disclose, ConDiS.BlobProtocol.verifyDisclosure") (uses := "def-policy-evaluation, def-share-tree")
Fix a field for secret sharing, a resolver assigning public pairing statements to signed
literals, a commitment algorithm, and symmetric encryption with a key derived from a field
element. A signed literal specifies an event and its expected Boolean outcome. A set of
literals is consistent when it contains no event with both outcomes.

- *Deposit.* Given a well-formed policy and a secret, sample a commitment opening and a root
  scalar. Share the scalar according to the policy compiled into negation normal form. Encrypt
  each share under the statement for its leaf. Publish the policy, the commitment, the encrypted
  leaves, and the secret and opening encrypted under the key derived from the root scalar.
  Deposit fails for a malformed policy or an unresolved leaf.
- *Disclose.* Check policy well-formedness and discard candidate attestations that fail witness
  verification. Require the remaining literals to be consistent and make the policy true.
  Decrypt the available leaf shares, reconstruct the root scalar, and decrypt the payload.
  Return the secret, opening, and selected attestations if the commitment check succeeds.
- *Verify.* Check policy well-formedness, each attestation against its resolved statement,
  consistency and satisfaction by the included literals, and the commitment opening to the
  disclosed secret.

```anchor depositM (project := ".") (module := ConDiS.Crypto.BlobProtocol)
def depositM {m : Type → Type*} [Monad m]
    (sampleScalar : m F) (sampleOpening : m Opening)
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (resolveStmt : SignedLit → Option (LinearPairingStmt G₂ GT))
    (policy : Policy) (secret : Secret) :
    m (Option (ServerBlob Comm G₂ F PayloadCt)) := do
  if !policy.wellFormedB then
    pure none
  else
    let opening ← sampleOpening
    let k₀ ← sampleScalar
    let comm := suite.commitDet secret opening
    let mp := policy.toNNF
    let tree ← SecretSharing.shareM sampleScalar mp k₀
    let encLeaves? ← encryptLeavesM sampleScalar suite resolveStmt tree.flattenLeaves
    match encLeaves? with
    | none => pure none
    | some encLeaves =>
        let payloadCt := suite.symEncryptDet (suite.kdf k₀) (secret, opening)
        pure (some {
          policy := policy
          commitment := comm
          encryptedLeaves := encLeaves
          payloadCt := payloadCt
        })
```

```anchor disclose (project := ".") (module := ConDiS.Crypto.BlobProtocol)
def disclose
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (resolveStmt : SignedLit → Option (LinearPairingStmt G₂ GT))
    (blob : ServerBlob Comm G₂ F PayloadCt)
    (atts : List (SignedAttestation G₁)) :
    Option (DisclosureProof Secret Opening G₁) := do
  guard blob.policy.wellFormedB
  let validAtts := verifiedAttestations suite resolveStmt atts
  let validLits := validAtts.map SignedAttestation.lit
  guard (isConsistentB validLits)
  guard (blob.policy.eval3 (envOf validLits) == .true)
  let decryptedOpt : List (Option F) :=
    blob.encryptedLeaves.map fun leaf ↦
      match findWitnessFor validAtts leaf.lit with
      | none => none
      | some π => some (BonehFranklin.linDecrypt suite.bp suite.hashGTToF π leaf.ct)
  let mp := blob.policy.toNNF
  let maskedTree ← mp.unflattenShares decryptedOpt
  let k₀ ← SecretSharing.reconstructTree maskedTree
  let (secret, opening) ← suite.symDecrypt (suite.kdf k₀) blob.payloadCt
  guard (decide (suite.commitDet secret opening = blob.commitment))
  let witnessAtts :=
    match mp.minimalWitness (fun l ↦ validLits.contains l) with
    | some minLits =>
        validAtts.filter (fun a ↦ minLits.contains a.lit)
    | none => validAtts
  some {
    secret := secret
    opening := opening
    attestations := witnessAtts
  }
```

```anchor verifyDisclosure (project := ".") (module := ConDiS.Crypto.BlobProtocol)
def verifyDisclosure
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (resolveStmt : SignedLit → Option (LinearPairingStmt G₂ GT))
    (blob : ServerBlob Comm G₂ F PayloadCt)
    (proof : DisclosureProof Secret Opening G₁) : Bool :=
  let allWitnessesValid := proof.attestations.all fun a ↦
    match resolveStmt a.lit with
    | none => false
    | some stmt => suite.bp.verifyLinearWitness stmt a.witness
  let lits := proof.attestations.map SignedAttestation.lit
  blob.policy.wellFormedB &&
    allWitnessesValid &&
    isConsistentB lits &&
    (blob.policy.eval3 (envOf lits) == .true) &&
    decide (suite.commitDet proof.secret proof.opening = blob.commitment)
```
::::

:::defTitle "thm-visual-disclosure" "Disclosure completeness and public verification soundness"
:::

::::theorem "thm-visual-disclosure" (lean := "ConDiS.endToEnd_visual_disclosure_iff") (uses := "def-blob-protocol, thm-studio-session, thm-compilation, thm-reconstruction")
Let the design canvas result from any finite sequence of editor actions from the initial state.
Use its policy in the {bpref "def-blob-protocol"}[disclosure protocol].

- *Completeness.* Assume symmetric decryption recovers every honestly encrypted payload. Assume
  each positive integer up to the largest threshold fan-out of the compiled policy is nonzero
  in the sharing field. For every possible successful deposit of a secret, if the verified
  candidate attestations give consistent literals that make the canvas true, disclosure returns
  the deposited secret and a proof accepted by public verification.
- *Soundness.* For any blob carrying this canvas policy, if public verification accepts a
  proof, each of its witnesses verifies under its resolved statement. Its literals are
  consistent and make the canvas true. Its secret and opening reproduce the blob commitment.

The two implications concern the mathematical protocol parameterized by a cryptographic suite
and a statement resolver. The Studio executes `execDepositWithCoins`, `execDisclose`, and
`execVerifyDisclosure`. Its concrete blob and proof values have the
{bpref "thm-frame-roundtrips"}[frame round-trip guarantee].

```anchor endToEnd_visual_disclosure_iff (project := ".") (module := ConDiS.EndToEnd)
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
```
::::

:::defTitle "thm-commitment-binding" "Conflicting openings of a hash commitment"
:::

::::theorem "thm-commitment-binding" (lean := "ConDiS.Crypto.doubleDisclosure_le_keyedCRAdvantage") (uses := "def-blob-protocol")
Let the commitment be a keyed hash of a secret and an opening. An adversary receives the sampled
hash key and returns a commitment and two candidate disclosures. Its success event requires
distinct secrets and requires both secret-opening pairs to hash to that commitment. The
probability of this event is at most the collision-finding advantage of the adversary that
returns the two pairs. The experiment checks the openings independently of the policy evidence.

```anchor doubleDisclosure_le_keyedCRAdvantage (project := ".") (module := ConDiS.Crypto.Security)
theorem doubleDisclosure_le_keyedCRAdvantage {K Secret Opening Comm G₁ : Type}
    [SampleableType Opening] [DecidableEq Secret] [DecidableEq Opening] [DecidableEq Comm]
    (H : CollisionResistance.KeyedHashFamily K (Secret × Opening) Comm)
    (adv : DoubleDisclosureAdversary K Secret Opening Comm G₁) :
    𝒟[doubleDisclosureExperiment H adv] {true} ≤
      CollisionResistance.keyedCRAdvantage H
        (CollisionResistance.bindingAdversary_toKeyedCRAdversary
          (doubleDisclosureToBinding adv))
```
::::

# Selective confidentiality

:::defTitle "def-selective-game" "The ideal selective experiment"
:::

::::definition "def-selective-game" (lean := "ConDiS.Crypto.selectiveIdealBranch") (uses := "def-blob-protocol, def-share-tree")
Fix a policy $`p`, a list $`E` of signed literals, and public pairing statements for its leaves.
The *simulated leaf view* of a root scalar is obtained by sharing that scalar under the compiled
policy. For literals in $`E`, encrypt the share under the public statement. For every other
leaf, sample the usual ephemeral group elements from one fresh scalar and replace its masked
share by an independent uniform field element.

Let $`G_b` be the following game for a challenge bit $`b`.

1. Sample public commitment parameters. Given those parameters, the adversary chooses two
   secrets $`s_1,s_0` and retains a private state.
2. Generate a symmetric key and independently sample a uniform root scalar. Commit to both
   secrets, obtaining commitments $`c_1,c_0` and respective openings $`d_1,d_0`.
3. Give the adversary $`c_b`, the simulated leaves for the root scalar, and a symmetric
   encryption of $`(s_b,d_b)`. Return its output bit.

In {bpref "def-blob-protocol"}[deposit] the payload key is derived from the root scalar.
In this experiment it is sampled by the symmetric scheme's key-generation algorithm.

```anchor selectiveIdealBranch (project := ".") (module := ConDiS.Crypto.Security)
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
```
::::

:::defTitle "thm-ideal-leaves" "The simulated leaves hide the shared scalar"
:::

::::theorem "thm-ideal-leaves" (lean := "ConDiS.Crypto.idealLeaves_evalDistEq_of_unsatisfied") (uses := "def-selective-game, thm-compilation, thm-share-privacy")
Let $`p` be a well-formed policy with a valid sharing field. Fix consistent evidence $`E` for
which $`p` evaluates to false or unknown. For every pair of root scalars, the complete
{bpref "def-selective-game"}[simulated leaf view] has the same distribution in both cases.
This is equality of the joint distribution of the leaf ciphertexts, including their order.

```anchor idealLeaves_evalDistEq_of_unsatisfied (project := ".") (module := ConDiS.Crypto.Security)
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
        ((tree.mask (fun l ↦ authLits.contains l)).flattenLeaves))
```
::::

:::defTitle "thm-visual-confidentiality" "Selective distinguishing bound for a Studio policy"
:::

::::theorem "thm-visual-confidentiality" (lean := "ConDiS.endToEnd_visual_confidentiality_bound") (uses := "thm-studio-session, def-selective-game, thm-ideal-leaves")
Fix a Studio canvas reached by any finite sequence of editor actions, a valid sharing field
for its compiled policy, and consistent evidence under which the canvas is false or unknown.
For any adversary in the {bpref "def-selective-game"}[ideal selective experiment], write
$`G^0_b` for the branch $`G_b` sharing zero and $`M` for the game sharing zero, showing
commitment $`c_1`, and encrypting payload $`(s_0,d_0)`.

For Boolean games $`X,Y`, let $`d(X,Y)=\lvert\Pr[X=1]-\Pr[Y=1]\rvert`. Then

$$`d(G_1,G_0)\;\le\;d(G^0_1,M)+d(M,G^0_0).`

The first distance changes the encrypted payload and the second changes the commitment. The
bound compares these game distributions for the fixed evidence.

```anchor endToEnd_visual_confidentiality_bound (project := ".") (module := ConDiS.EndToEnd)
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
```
::::
