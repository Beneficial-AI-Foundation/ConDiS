import ConDiSDocs.Common
import ConDiS.EndToEnd
import ConDiS.Crypto.SamplerProofs

/-! Part 1, the app: results that hold for every policy. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External
open Informal

#doc (Manual) "The app" =>

Results that hold for every policy.

:::table +header (align := left)
*
  * Section
  * Result
  * Proved about
*
  * {bpref "thm-editor-session"}[Editor]
  * After any sequence of edits, the policy is well formed, and the root of the diagram shows
    the policy's value.
  * the program's code
*
  * {bpref "thm-visual-disclosure"}[Lock and open]
  * Evidence that meets the policy opens the secret. Every opening that verifies carries such
    evidence.
  * a {tip "model"}[model] of the scheme
*
  * {bpref "thm-visual-confidentiality"}[Secrecy]
  * While the policy is not met: a bound on the {tip "advantage"}[advantage] of any adversary
    in distinguishing which secret is locked.
  * an {tip "game"}[idealised game]
*
  * {bpref "thm-frame-roundtrips"}[Frames]
  * A policy, a blob or a proof is encoded as a list of frames. Decoding that list returns the
    value that was encoded.
  * the program's code
*
  * {bpref "thm-sampler"}[Random scalars]
  * The program turns 32 random bytes into a scalar, or rejects them. If the bytes are
    uniform, every scalar comes out with the same probability.
  * the program's code
:::

# Editor

The statements of this section are about {tip "program-thm"}[program code].

:::defTitle "def-editor-invariant" "Well-formed editor state"
:::

::::definition "def-editor-invariant" (lean := "ConDiS.UI.WellFormedEditor")
An editor state is *well formed* if the design canvas, the *Lock Secret* canvas, every saved
policy and every policy instance are well formed, and the selected path names a node of the
design canvas.

:::leanPillCaption "WellFormedEditor"
```anchor WellFormedEditor (project := ".") (module := ConDiS.UI.Proofs)
def WellFormedEditor (s : EditorState) : Prop :=
  s.canvas.WellFormed ∧
  (s.canvas.nodeAt? s.selectedPath).isSome = true ∧
  s.lockCanvas.WellFormed ∧
  (∀ sp ∈ s.savedPolicies, sp.policy.WellFormed) ∧
  (∀ inst ∈ s.policyInstances, inst.policy.WellFormed)
```
:::
::::

:::defTitle "thm-editor-session" "Editor session: well-formedness and root status"
:::

::::theorem "thm-editor-session" (lean := "ConDiS.studio_session_wellFormed_and_svg_sound") (uses := "def-editor-invariant, thm-frame-roundtrips")
Let $`s` be the editor state after any finite sequence of actions from the initial state, and
$`P` the policy on its design canvas. Then

- $`s` is {bpref "def-editor-invariant"}[well formed], and $`P` is well formed;
- $`\mathsf{Decode}(\mathsf{Encode}(P))=P`;
- for every valuation $`v` of the events and every set of highlighted events, the status of
  the root node of the layout equals the value of the canvas under $`v`, which equals $`P(v)`.

{tip "layout"}[Layout, not pixels.]

:::leanPillCaption "studio_session_wellFormed_and_svg_sound"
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
:::
::::

# Lock and open

:::defTitle "def-blob-protocol" "Deposit, Disclose, Verify"
:::

:::::::definition "def-blob-protocol" (lean := "ConDiS.BlobProtocol.depositM, ConDiS.BlobProtocol.disclose, ConDiS.BlobProtocol.verifyDisclosure") (uses := "def-policy-evaluation, def-share-tree")
Let $`F` be a field and $`R` a map from literals to pairing statements. A *blob*
$`B=(P,c,L,C)` holds a policy, a commitment, encrypted leaf shares and an encrypted payload.
For a list $`A` of attestations:

- $`P^+` is the {bpref "thm-compilation"}[compiled form] of $`P`;
- $`\mathsf{Valid}(A)` is the list of attestations of $`A` that verify under $`R`;
- $`P[A]` holds if the literals of $`A` are consistent and make $`P` true.

In the app: {tip "exec-scheme"}[program code].

::::::gameGrid
:::::gameCell "\\mathsf{Deposit}(P,m)" (kind := "scheme-algorithms")
$`\begin{array}{l}
\mathbf{require}\ \mathsf{WellFormed}(P)\\
r\gets\mathsf{SampleOpening}()\\
k_0\gets\mathsf{SampleScalar}()\\
c\gets\mathsf{Com}(m,r)\\
T\gets\mathsf{Share}(P^+,k_0),\quad L\gets[\,]\\
\mathbf{for}\ (\ell,x)\ \mathbf{in}\ \mathsf{Leaves}(T)\ \mathbf{do}\\
\quad q\gets R(\ell)\\
\quad L.\mathsf{append}(\ell,\mathsf{WEnc}(q,x))\\
C\gets\mathsf{Enc}_{\mathsf{KDF}(k_0)}(m,r)\\
\mathbf{return}\ (P,c,L,C)
\end{array}`

:::leanPillCaption "depositM"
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
:::
:::::
:::::gameCell "\\mathsf{Disclose}(B,A)" (kind := "scheme-algorithms")
$`\begin{array}{l}
V\gets\mathsf{Valid}(A)\\
\mathbf{require}\ \mathsf{WellFormed}(P)\land P[V]\\
X\gets [\,\mathsf{OpenLeaf}(V,\ell,D)\,]_{(\ell,D)\in L}\\
k_0\gets\mathsf{Reconstruct}(P^+,X)\\
(m,r)\gets\mathsf{Dec}_{\mathsf{KDF}(k_0)}(C)\\
\mathbf{require}\ \mathsf{Com}(m,r)=c\\
\mathbf{return}\ (m,r,\mathsf{Select}(P^+,V))
\end{array}`

:::leanPillCaption "disclose"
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
:::
:::::
:::::gameCell "\\mathsf{Verify}(B,(m,r,A))" (kind := "scheme-algorithms")
$`\begin{array}{l}
\mathbf{return}\ \mathsf{WellFormed}(P)\\
\qquad{}\land\mathsf{Valid}(A)=A\land P[A]\\
\qquad{}\land\mathsf{Com}(m,r)=c
\end{array}`

:::leanPillCaption "verifyDisclosure"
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
:::
:::::
::::::

- $`\bot` is returned on a failed requirement, an undefined $`R(\ell)`, or a failed
  reconstruction.
- $`\mathsf{OpenLeaf}(V,\ell,D)` decrypts $`D` with the first attestation of $`V` for $`\ell`.
- $`\mathsf{Select}(P^+,V)` keeps the attestations of a satisfying set of literals of $`P^+`,
  or $`V` if none is extracted.
:::::::

:::defTitle "thm-visual-disclosure" "Completeness and soundness"
:::

::::theorem "thm-visual-disclosure" (lean := "ConDiS.endToEnd_visual_disclosure_iff") (uses := "def-blob-protocol, thm-editor-session, thm-compilation, thm-reconstruction")
Let $`P` be the policy on the canvas after any sequence of edits.

- *Completeness.* Assume $`\mathsf{Dec}_K(\mathsf{Enc}_K(x))=x` for all $`K,x`, and a
  {bpref "def-share-tree"}[valid field] for $`P^+`. If $`B` is a possible output of
  $`\mathsf{Deposit}(P,m)` and $`P[\mathsf{Valid}(A)]` holds, then $`\mathsf{Disclose}(B,A)`
  returns a proof $`(m,r,A')` that $`\mathsf{Verify}` accepts.
- *Soundness.* If $`B` has policy $`P` and $`\mathsf{Verify}(B,(m,r,A))=1`, then
  $`\mathsf{Valid}(A)=A`, $`P[A]` holds, and $`\mathsf{Com}(m,r)=c`.

:::leanPillCaption "endToEnd_visual_disclosure_iff"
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
:::
::::

:::defTitle "thm-commitment-binding" "Two openings of one hash commitment give a collision"
:::

::::theorem "thm-commitment-binding" (lean := "ConDiS.Crypto.doubleDisclosure_le_keyedCRAdvantage") (uses := "def-blob-protocol")
Let $`\mathsf{Com}(m,r)=H_h(m,r)` for a keyed hash $`H` with sampled key $`h`. For every
adversary returning $`c`, $`(m_1,r_1)`, $`(m_2,r_2)`, and the collision adversary $`\mathcal B`
built from it,

$$`\Pr[m_1\ne m_2\ \land\ H_h(m_1,r_1)=c=H_h(m_2,r_2)]
\ \le\ \operatorname{Adv}^{\mathrm{coll}}_H(\mathcal B).`

:::leanPillCaption "doubleDisclosure_le_keyedCRAdvantage"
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
:::
::::

# Secrecy

:::defTitle "def-selective-game" "The idealised game"
:::

:::::::definition "def-selective-game" (lean := "ConDiS.Crypto.selectiveIdealBranch, ConDiS.Crypto.simLeafCiphertexts") (uses := "def-blob-protocol, def-share-tree")
Fix a policy $`P`, a list $`E` of literals for which the adversary holds evidence, and $`R`.
The adversary chooses $`m_1,m_0` and guesses $`b` from $`(c_b,L,C)`. Compared with
$`\mathsf{Deposit}`, {tip "ideal-key"}[the key $`K` is independent of $`t`] and
{tip "ideal-leaf"}[a leaf outside $`E` gets a uniform masked share].

::::::gameGrid
:::::gameCell "G_b^{\\mathcal A}(P,E)" (kind := "scheme-algorithms")
$`\begin{array}{l}
pp\gets\mathsf{Setup}()\\
(m_1,m_0,s)\gets\mathcal A.\mathsf{choose}(pp)\\
K\gets\mathsf{KeyGen}(),\quad t\gets_{\$}F\\
\mathbf{for}\ i\in(1,0)\ \mathbf{do}\\
\quad(c_i,r_i)\gets\mathsf{Commit}(pp,m_i)\\
L\gets\mathsf{Leaves}_{P,E}(t)\\
C\gets\mathsf{Enc}_K(m_b,r_b)\\
\mathbf{return}\ \mathcal A.\mathsf{distinguish}(s,c_b,L,C)
\end{array}`

:::leanPillCaption "selectiveIdealBranch"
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
:::
:::::
:::::gameCell "\\mathsf{Leaves}_{P,E}(t)" (kind := "scheme-algorithms")
$`\begin{array}{l}
T\gets\mathsf{Share}(P^+,t),\quad L\gets[\,]\\
\mathbf{for}\ (\ell,x)\ \mathbf{in}\ \mathsf{Leaves}(T)\ \mathbf{do}\\
\quad\mathbf{if}\ \ell\in E\ \mathbf{then}\\
\qquad D\gets\mathsf{WEnc}(R(\ell),x)\\
\quad\mathbf{else}\\
\qquad a,u\gets_{\$}F\\
\qquad D\gets((aQ)_{Q\in R(\ell).\mathsf{bases}},u)\\
\quad L.\mathsf{append}(\ell,D)\\
\mathbf{return}\ L
\end{array}`

:::leanPillCaption "simLeafCiphertexts"
```anchor simLeafCiphertexts (project := ".") (module := ConDiS.Crypto.Security)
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
```
:::
:::::
::::::
:::::::

:::defTitle "thm-ideal-leaves" "Leaf ciphertexts are independent of the shared scalar"
:::

::::theorem "thm-ideal-leaves" (lean := "ConDiS.Crypto.idealLeaves_evalDistEq_of_unsatisfied") (uses := "def-selective-game, thm-compilation, thm-share-privacy")
Let $`P` be well formed over a {bpref "def-share-tree"}[valid field], and $`E` consistent
with $`P(E)\ne\mathsf{true}`. Then, for all scalars $`t` and $`t'`, the lists of leaf
ciphertexts have the same distribution:

$$`\mathsf{Leaves}_{P,E}(t)\ \overset{d}{=}\ \mathsf{Leaves}_{P,E}(t').`

:::leanPillCaption "idealLeaves_evalDistEq_of_unsatisfied"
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
:::
::::

:::defTitle "thm-visual-confidentiality" "Distinguishing bound"
:::

::::theorem "thm-visual-confidentiality" (lean := "ConDiS.endToEnd_visual_confidentiality_bound") (uses := "thm-editor-session, def-selective-game, thm-ideal-leaves")
Let $`P` be the policy on the canvas after any sequence of edits, over a valid field, and
$`E` consistent with $`P(E)\ne\mathsf{true}`. For every adversary of the
{bpref "def-selective-game"}[idealised game],

$$`d(G_1,G_0)\ \le\ d(G_1^0,M)+d(M,G_0^0),`

where

- $`d(X,Y)=|\Pr[X=1]-\Pr[Y=1]|`;
- $`G_b^0` is $`G_b` with $`t=0`;
- $`M` is $`G_0^0` with the commitment $`c_1`.

{tip "hybrid-terms"}[Neither term is bounded by an advantage.]

:::leanPillCaption "endToEnd_visual_confidentiality_bound"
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
:::
::::

# Frames and random scalars

The statements of this section are about {tip "program-thm"}[program code].

:::defTitle "thm-frame-roundtrips" "Frame round trip"
:::

::::theorem "thm-frame-roundtrips" (lean := "ConDiS.Wire.decodePolicyFrames_encodePolicyFrames, ConDiS.Wire.decodeBlobFrames_encodeBlobFrames, ConDiS.Wire.decodeProofFrames_encodeProofFrames")
For every policy, blob or disclosure proof $`x` of the program, with $`\mathsf{Encode}(x)` its
list of frames,

$$`\mathsf{Decode}(\mathsf{Encode}(x))=x.`

{tip "bytes"}[Frames, not bytes.]

:::leanPillCaption "decodePolicyFrames_encodePolicyFrames"
```anchor decodePolicyFrames_encodePolicyFrames (project := ".") (module := ConDiS.Wire.Proofs)
theorem decodePolicyFrames_encodePolicyFrames (p : Policy) :
    decodePolicyFrames (encodePolicyFrames p) = some p
```
:::

:::leanPillCaption "decodeBlobFrames_encodeBlobFrames"
```anchor decodeBlobFrames_encodeBlobFrames (project := ".") (module := ConDiS.Wire.Proofs)
theorem decodeBlobFrames_encodeBlobFrames (b : ExecServerBlob) :
    decodeBlobFrames (encodeBlobFrames b) = some b
```
:::

:::leanPillCaption "decodeProofFrames_encodeProofFrames"
```anchor decodeProofFrames_encodeProofFrames (project := ".") (module := ConDiS.Wire.Proofs)
theorem decodeProofFrames_encodeProofFrames (pr : ExecDisclosureProof) :
    decodeProofFrames (encodeProofFrames pr) = some pr
```
:::
::::

:::defTitle "thm-sampler" "Uniformity of the scalar filter"
:::

::::theorem "thm-sampler" (lean := "ConDiS.Crypto.prEvent_acceptScalarCandidate_singleton")
On 32 independent uniform bytes, the filter `acceptScalarCandidate` returns each scalar
$`v<q` with probability $`256^{-32}`, where $`q` is the order of the scalar field.

{tip "sampler-loop"}[The sampling loop is outside the theorem.]

:::leanPillCaption "prEvent_acceptScalarCandidate_singleton"
```anchor prEvent_acceptScalarCandidate_singleton (project := ".") (module := ConDiS.Crypto.SamplerProofs)
theorem prEvent_acceptScalarCandidate_singleton (v : Fin ss512Q) :
    Pr{let raw ← OracleComp.replicate 32 ($ᵗ UInt8)}[
      acceptScalarCandidate (ByteArray.mk raw.toArray) = some v.val] =
      ((256 ^ 32 : ℕ) : ℝ≥0∞)⁻¹
```
:::
::::
