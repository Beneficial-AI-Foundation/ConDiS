import ConDiSDocs.Common
import ConDiS.Policy.Proofs
import ConDiS.SecretSharing.Privacy
import ConDiS.Crypto.WitnessEncryption
import ConDiS.Exec.Backend

/-! Three-valued evaluation, compilation, and sharing for the policy combiners. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External
open Informal

#doc (Manual) "Policy combiners" =>

A policy describes which evidence authorizes release. Its compiled form describes how to
distribute one scalar among the leaves so that authorized evidence recovers it.

# Evaluation and compilation

:::defTitle "def-policy-evaluation" "Three-valued policy evaluation"
:::

::::definition "def-policy-evaluation" (lean := "ConDiS.Policy.eval3, ConDiS.Consistent, ConDiS.envOf")
A signed literal is a pair $`(a,b)` of an event and a Boolean outcome. A list $`E` of literals
is consistent if it contains at most one polarity for each event. Its valuation gives an atom
the value true or false when the corresponding literal occurs in $`E`, and unknown otherwise.
A well-formed policy has nonempty conjunctions and disjunctions, and every threshold $`k` on
$`n` children satisfies $`1\le k\le n`. The rules below evaluate the policy on this valuation.

```anchor eval3 (project := ".") (module := ConDiS.Policy.Semantics)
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
```
::::

:::defTitle "thm-policy-refinement" "Settled policy values persist"
:::

::::theorem "thm-policy-refinement" (lean := "ConDiS.Policy.eval3_monotone") (uses := "def-policy-evaluation")
Suppose a second valuation preserves every atom already true or false under a first valuation.
For every policy, if its value under the first valuation is true or false, its value under the
second valuation is the same.

```anchor eval3_monotone (project := ".") (module := ConDiS.Policy.Proofs)
theorem Policy.eval3_monotone :
    ∀ (p : Policy) {env₁ env₂ : EventAtom → TriVal},
      EnvRefines env₁ env₂ → (p.eval3 env₁).leInfo (p.eval3 env₂) = Bool.true
```
::::

:::defTitle "thm-compilation" "Compilation preserves both settled outcomes"
:::

::::theorem "thm-compilation" (lean := "ConDiS.Policy.satisfied_toNNF_dual_iff") (uses := "def-policy-evaluation, def-not")
For a well-formed policy $`P` and consistent signed evidence $`E`, let $`P^+` and $`P^-`
be the positive and negative translations into monotone policies over signed literals. A
translated leaf is authorized exactly when its literal belongs to $`E`. Then

$$`
\begin{aligned}
E\models P^+ &\iff P(E)=\mathsf{true},\\
E\models P^- &\iff P(E)=\mathsf{false}.
\end{aligned}`

If the policy value is unknown, neither translation is satisfied.

```anchor satisfied_toNNF_dual_iff (project := ".") (module := ConDiS.Policy.Proofs)
theorem Policy.satisfied_toNNF_dual_iff :
    ∀ (p : Policy) {E : List SignedLit}, Consistent E → p.wellFormedB = true →
      (p.toNNFPos.satisfied E = true ↔ p.eval3 (envOf E) = .true) ∧
      (p.toNNFNeg.satisfied E = true ↔ p.eval3 (envOf E) = .false)
```
::::

# AND

:::defTitle "def-and" "Conjunction and additive sharing"
:::

::::definition "def-and" (lean := "ConDiS.SecretSharing.splitAdditiveM, ConDiS.SecretSharing.reconstructSum") (uses := "def-policy-evaluation")
A conjunction is true when all children are true, false when any child is false, and unknown
otherwise. To share $`s` among $`n\ge1` children, draw $`n-1` independent uniform field
elements $`r_1,\ldots,r_{n-1}`. Give these to the first children and give
$`s-\sum_{i=1}^{n-1}r_i` to the last. Reconstruction requires a scalar from every child
and returns their sum.

```anchor splitAdditiveM (project := ".") (module := ConDiS.SecretSharing.Scheme)
def splitAdditiveM {m : Type → Type*} [Monad m] (sample : m F) : Nat → F → m (List F)
  | 0, _ => pure []
  | 1, s => pure [s]
  | n + 2, s => do
      let r ← sample
      let rest ← splitAdditiveM sample (n + 1) (s - r)
      pure (r :: rest)
```
::::

:::defTitle "thm-and-privacy" "Hiding one additive share"
:::

::::theorem "thm-and-privacy" (lean := "ConDiS.SecretSharing.splitAdditiveM_zeroAt_evalDistEq") (uses := "def-and")
For any two secrets in a uniformly sampled field, fix a child index $`0\le j<n`. After the
share at index $`j` is replaced by zero, the distributions of the entire vectors of $`n`
additive shares are equal.

```anchor splitAdditiveM_zeroAt_evalDistEq (project := ".") (module := ConDiS.SecretSharing.Privacy)
theorem splitAdditiveM_zeroAt_evalDistEq {F : Type} [Field F] [SampleableType F] :
    ∀ (n j : Nat), j < n → ∀ s₀ s₁ : F,
      (zeroAt j <$> splitAdditiveM ($ᵗ F : ProbComp F) n s₀) =ᵈ
        (zeroAt j <$> splitAdditiveM ($ᵗ F : ProbComp F) n s₁)
```
::::

# OR

:::defTitle "def-or" "Disjunction and replication"
:::

::::definition "def-or" (lean := "ConDiS.SecretSharing.shareListReplicateM, ConDiS.SecretSharing.reconstructAny") (uses := "def-policy-evaluation")
A disjunction is true when any child is true, false when every child is false, and unknown
otherwise. Give the same scalar $`s` to each child and share it recursively under that child's
policy. Reconstruction scans the children in order and returns the first available scalar.
The {bpref "thm-reconstruction"}[reconstruction theorem] shows that every successful choice
recovers $`s` for a tree produced by the sharing algorithm.

```anchor shareListReplicateM (project := ".") (module := ConDiS.SecretSharing.Scheme)
def shareListReplicateM {m : Type → Type*} [Monad m] (sample : m F) :
    List MonotonePolicy → F → m (List (ShareTree F))
  | [], _ => pure []
  | p :: ps, s => do
      let t ← shareM sample p s
      let ts ← shareListReplicateM sample ps s
      pure (t :: ts)
```
::::

# Threshold

:::defTitle "def-threshold" "Threshold and Shamir sharing"
:::

::::definition "def-threshold" (lean := "ConDiS.SecretSharing.shamirEvaluations, ConDiS.SecretSharing.lagrangeAtZero") (uses := "def-policy-evaluation")
A threshold of $`k` among $`n` children is true when at least $`k` are true, false when at
least $`n-k+1` are false, and unknown otherwise. To share a scalar $`s`, sample independent
uniform field coefficients $`a_1,\ldots,a_{k-1}` and form

$$`P(X)=s+\sum_{j=1}^{k-1}a_j X^j.`

Give child $`i` the evaluation $`P(i)` for $`1\le i\le n`. Reconstruction takes the first
$`k` available children in their original order and interpolates their evaluations at
zero. Fewer than $`k` available children yield a failed reconstruction.

```anchor shamirEvaluations (project := ".") (module := ConDiS.SecretSharing.Scheme)
def shamirEvaluations (s : F) (coeffs : List F) (n : Nat) : List F :=
  shamirEvaluationsAux s coeffs 0 n
```
::::

:::defTitle "thm-interpolation" "Recovery from distinct evaluation points"
:::

::::theorem "thm-interpolation" (lean := "ConDiS.SecretSharing.lagrangeAtZero_eq_secret") (uses := "def-threshold")
Let $`k\ge1`. For a polynomial over a field with constant coefficient $`s` and $`k-1` higher
coefficients, Lagrange interpolation at zero on any $`k` evaluations at distinct points
returns $`s`.

```anchor lagrangeAtZero_eq_secret (project := ".") (module := ConDiS.SecretSharing.Correctness)
theorem lagrangeAtZero_eq_secret {s : F} {coeffs : List F} {k : Nat} {pts : List (F × F)}
    (hk1 : 1 ≤ k) (hcoeffs : coeffs.length = k - 1) (hlen : pts.length = k)
    (hnodup : (pts.map Prod.fst).Nodup)
    (heval : ∀ p ∈ pts, p.2 = evalCoeffs (s :: coeffs) p.1) :
    lagrangeAtZero pts = s
```
::::

# NOT

:::defTitle "def-not" "Negation and negative evidence"
:::

::::definition "def-not" (lean := "ConDiS.TriVal.not, ConDiS.Policy.toNNFPos, ConDiS.Policy.toNNFNeg") (uses := "def-policy-evaluation")
Negation exchanges true and false and preserves unknown. A negated atom requires an explicit
negative literal. Compiling a negation exchanges the positive and negative translations of
its child. The negative translation exchanges AND and OR and replaces a threshold of $`k`
among $`n` children by a threshold of $`n-k+1` on their negative translations.

```anchor toNNFPos (project := ".") (module := ConDiS.Policy.Semantics)
def toNNFPos : Policy → MonotonePolicy
  | .atom a => .lit { atom := a, expected := Bool.true }
  | .not p => toNNFNeg p
  | .after d p => (toNNFPos p).shiftAfter d
  | .and ps => .all (toNNFPosList ps)
  | .or ps => .any (toNNFPosList ps)
  | .threshold k ps => .thresh k (toNNFPosList ps)
```

```anchor toNNFNeg (project := ".") (module := ConDiS.Policy.Semantics)
def toNNFNeg : Policy → MonotonePolicy
  | .atom a => .lit { atom := a, expected := Bool.false }
  | .not p => toNNFPos p
  | .after d p => (toNNFNeg p).shiftAfter d
  | .and ps => .any (toNNFNegList ps)
  | .or ps => .all (toNNFNegList ps)
  | .threshold k ps => .thresh (ps.length - k + 1) (toNNFNegList ps)
```
::::

# AFTER

:::defTitle "def-after" "A delay on each signed literal"
:::

::::definition "def-after" (lean := "ConDiS.MonotonePolicy.shiftAfter, ConDiS.Crypto.statelessAfterBridge") (uses := "def-policy-evaluation, def-time")
For a delay $`d`, AFTER evaluates a policy on shifted atoms. Compilation replaces each literal
$`(a,b)` by $`(\mathsf{after}(a,d),b)`, preserving the gates and the polarity $`b`. A shifted
literal can be attested using a timestamp log receipt for $`(a,b)` at round $`r_0` and
a signed beacon round $`r_1\ge r_0+d`. Each leaf has its own receipt round.

```anchor shiftAfter (project := ".") (module := ConDiS.Policy.Syntax)
def shiftAfter (deltaHours : Nat) : MonotonePolicy → MonotonePolicy
  | .lit l => .lit { l with atom := .after l.atom deltaHours }
  | .all ps => .all (shiftAfterList deltaHours ps)
  | .any ps => .any (shiftAfterList deltaHours ps)
  | .thresh k ps => .thresh k (shiftAfterList deltaHours ps)
```

```anchor statelessAfterBridge (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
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
```
::::

:::defTitle "impl-after" "Receipt and beacon verification in the Studio"
:::

::::definition "impl-after" (lean := "ConDiS.Exec.execStatelessAfterBridge") (uses := "def-after")
The Studio checks the receipt's literal and log signature, checks the beacon's positive
signature for the supplied round, and compares that round with the receipt time plus the
delay in seconds. On success the relative-time authority signs the shifted literal.

```anchor execStatelessAfterBridge (project := ".") (module := ConDiS.Exec.Backend)
def execStatelessAfterBridge (oracles : List ExecOracleKey)
    (anchorLit : SignedLit) (deltaHours : Nat)
    (recp : ExecInclusionReceipt) (r1 : Nat) (beaconAtt : ExecAttestation) :
    Option ExecAttestation := do
  guard (recp.lit == anchorLit)
  let logEntity ← oracles.find? (fun o ↦ o.id == logAuthorityId)
  guard (execVerifyInclusionReceipt logEntity.pubKey recp)
  let beaconEntity ← oracles.find? (fun o ↦ o.id == timeBeaconId)
  let expectedBeaconLit : SignedLit := { atom := .time r1, expected := true }
  guard (beaconAtt.lit == expectedBeaconLit)
  let σB ← beaconAtt.witness.head?
  guard (beaconAtt.witness.length == 1 && execBlsVerify beaconEntity.pubKey expectedBeaconLit σB)
  guard (recp.round + deltaHours ≤ r1)
  let relEntity ← oracles.find? (fun o ↦ o.id == relTimeId)
  let lit : SignedLit := { atom := .after anchorLit.atom deltaHours, expected := anchorLit.expected }
  some { lit := lit, witness := [execBlsSign (relEntity.simSecretKey?.getD 1) lit] }
```
::::

:::defTitle "thm-after" "Evidence for a delayed literal"
:::

::::theorem "thm-after" (lean := "ConDiS.Crypto.statelessAfterBridge_spec, ConDiS.MonotonePolicy.satisfiedB_shiftAfter") (uses := "def-after")
Fix a signed literal, a delay $`d`, and log, beacon, and relative-time signing keys in the
bilinear pairing model. For honest log and beacon signatures at rounds $`r_0,r_1` with
$`r_0+d\le r_1`, the bridge returns an attestation that verifies and decrypts the
shifted leaf to its original share for every share and encryption coin. For arbitrary submitted
signatures, any successful return implies that both signature checks passed, the time bound
holds, and the returned literal has the specified shift and polarity.

For any monotone policy and authorization predicate, satisfaction of the shifted policy equals
satisfaction of the original policy with authorization tested on the shifted literals.

```anchor statelessAfterBridge_spec (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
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
```

```anchor satisfiedB_shiftAfter (project := ".") (module := ConDiS.Policy.Proofs)
theorem MonotonePolicy.satisfiedB_shiftAfter (d : Nat) (auth : SignedLit → Bool) :
    ∀ mp : MonotonePolicy,
      (mp.shiftAfter d).satisfiedB auth =
        mp.satisfiedB (fun l ↦ auth { l with atom := .after l.atom d })
```
::::

# Reconstruction and share privacy

:::defTitle "def-share-tree" "The masked share tree"
:::

::::definition "def-share-tree" (lean := "ConDiS.SecretSharing.shareProb, ConDiS.ShareTree.mask, ConDiS.SecretSharing.reconstructTree, ConDiS.SecretSharing.ValidFieldFor") (uses := "def-and, def-or, def-threshold")
The randomized sharing algorithm applies the gate rules recursively from a root secret $`s` to
the literal leaves. Write $`T_s` for the resulting random tree. For a predicate $`A` on signed
literals, the masked tree $`M_A(T_s)` retains the shape, all leaf labels, and exactly those
leaf shares whose literals satisfy $`A`. Each other leaf records a missing share.

A field is valid for this policy if each integer from one through its maximum threshold width
is nonzero in the field. This ensures that child evaluation points at each threshold are
nonzero and pairwise distinct.

```anchor shareProb (project := ".") (module := ConDiS.SecretSharing.Scheme)
def shareProb [SampleableType F] (mp : MonotonePolicy) (secret : F) : ProbComp (ShareTree F) :=
  shareM ($ᵗ F) mp secret
```

```anchor mask (project := ".") (module := ConDiS.Policy.ShareTree)
def mask {α : Type} (auth : SignedLit → Bool) : ShareTree α → ShareTree (Option α)
  | .leaf lit v => .leaf lit (if auth lit then some v else none)
  | .all cs => .all (maskList auth cs)
  | .any cs => .any (maskList auth cs)
  | .thresh k cs => .thresh k (maskList auth cs)
```

```anchor reconstructTree (project := ".") (module := ConDiS.SecretSharing.Scheme)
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
```

```anchor ValidFieldFor (project := ".") (module := ConDiS.SecretSharing.Correctness)
def ValidFieldFor (F : Type) [Field F] (mp : MonotonePolicy) : Prop :=
  ∀ m : Nat, 1 ≤ m → m ≤ mp.maxThreshWidth → (m : F) ≠ 0
```
::::

:::defTitle "impl-share-tree" "Sharing and reconstruction in the Studio"
:::

::::definition "impl-share-tree" (lean := "ConDiS.Exec.execShareTree, ConDiS.Exec.execReconstructTree") (uses := "def-share-tree")
The Studio represents shares by integers modulo the subgroup order $`q`. It consumes validated
scalars from the supplied coin tape for additive masks and for Shamir coefficients. Missing or
out-of-range coins cause sharing to fail. Reconstruction uses addition modulo $`q`, selection
of an available branch, and interpolation modulo $`q`.

```anchor execShareTree (project := ".") (module := ConDiS.Exec.Backend)
def execShareTree : MonotonePolicy → Nat → CoinTape (ShareTree Nat)
  | .lit l, s => pure (.leaf l (s % ss512Q))
  | .all ps, s => do
      let parts ← splitAdditiveModQ ps.length s
      let cs ← execShareZip ps parts
      pure (.all cs)
  | .any ps, s => do
      let cs ← execShareRep ps (s % ss512Q)
      pure (.any cs)
  | .thresh k ps, s => do
      let coeffs ← popScalarList (k - 1)
      let evals := (List.range ps.length).map fun idx ↦
        evalPolyModQ ((s % ss512Q) :: coeffs) (idx + 1)
      let cs ← execShareZip ps evals
      pure (.thresh k cs)
```

```anchor execReconstructTree (project := ".") (module := ConDiS.Exec.Backend)
def execReconstructTree : ShareTree (Option Nat) → Option Nat
  | .leaf _ v? => v?
  | .all cs => if cs.isEmpty then none else execReconstructSum cs
  | .any cs => execReconstructAny cs
  | .thresh k cs =>
      if k == 0 then none
      else
        let pts := execCollectIndexed 0 cs
        if pts.length < k then none
        else some (lagrangeAtZeroModQ (pts.take k))
```
::::

:::defTitle "thm-reconstruction" "Correctness of hierarchical reconstruction"
:::

::::theorem "thm-reconstruction" (lean := "ConDiS.SecretSharing.reconstructTree_mask_spec, ConDiS.SecretSharing.reconstruct_share_eq_some") (uses := "def-share-tree")
Fix a well-formed monotone policy over a uniformly sampled field valid for its threshold
widths, a root secret $`s`, and a predicate $`A` on signed literals. For every possible share
tree $`t` of $`s`, if reconstruction of $`M_A(t)` returns a scalar, that scalar equals $`s`.
If $`A` satisfies the policy, reconstruction of $`M_A(t)` returns $`s`.

```anchor reconstructTree_mask_spec (project := ".") (module := ConDiS.SecretSharing.Correctness)
theorem reconstructTree_mask_spec (auth : SignedLit → Bool) {W : Nat}
    (hW : ∀ m : Nat, 1 ≤ m → m ≤ W → (m : F) ≠ 0) :
    ∀ (mp : MonotonePolicy) (s : F) (t : ShareTree F),
      mp.wellFormedB = true →
      mp.maxThreshWidth ≤ W →
      t ∈ support (shareProb mp s) →
      (∀ v, reconstructTree (t.mask auth) = some v → v = s) ∧
      (mp.satisfiedB auth = true → reconstructTree (t.mask auth) = some s)
```

```anchor reconstruct_share_eq_some (project := ".") (module := ConDiS.SecretSharing.Correctness)
theorem reconstruct_share_eq_some {mp : MonotonePolicy} {auth : SignedLit → Bool}
    (hw : mp.WellFormed) (hF : ValidFieldFor F mp) (hsat : mp.satisfiedB auth = true)
    (s : F) {t : ShareTree F} (ht : t ∈ support (shareProb mp s)) :
    reconstructTree (t.mask auth) = some s
```
::::

:::defTitle "thm-share-privacy" "Perfect privacy of the masked share tree"
:::

::::theorem "thm-share-privacy" (lean := "ConDiS.SecretSharing.evalDist_share_unauthorized_eq") (uses := "def-share-tree")
Fix a well-formed monotone policy over a uniformly sampled field valid for its threshold widths.
Fix a predicate $`A` on signed literals that does not satisfy the policy. For all root secrets
$`s_0,s_1`, the masked trees have identical distributions, jointly over all visible leaves.

$$`\mathcal L(M_A(T_{s_0}))=\mathcal L(M_A(T_{s_1})).`

```anchor evalDist_share_unauthorized_eq (project := ".") (module := ConDiS.SecretSharing.Privacy)
theorem evalDist_share_unauthorized_eq {mp : MonotonePolicy} {auth : SignedLit → Bool}
    (hw : mp.WellFormed) (hF : ValidFieldFor F mp) (hunsat : mp.satisfiedB auth = false)
    (s₀ s₁ : F) :
    letI : MeasurableSpace (ShareTree (Option F)) := ⊤
    𝒟[ShareTree.mask auth <$> shareProb mp s₀] =
      𝒟[ShareTree.mask auth <$> shareProb mp s₁]
```
::::
