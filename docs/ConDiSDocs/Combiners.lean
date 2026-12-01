import ConDiSDocs.Common
import ConDiSDocs.ReferenceList
import ConDiS.Policy.Proofs
import ConDiS.SecretSharing.Privacy
import ConDiS.Crypto.WitnessEncryption
import ConDiS.Exec.Backend

/-! The gates: three-valued evaluation, compilation, and secret sharing. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External
open Informal

#doc (Manual) "Gates" =>

A gate combines the values of its children and shares a secret among them. The app has four
gates (and, or, k of n, time gate) and negation.

{pageReferences}

# Evaluation and compilation

:::defTitle "def-policy-evaluation" "Three-valued evaluation"
:::

::::definition "def-policy-evaluation" (lean := "ConDiS.Policy.eval3, ConDiS.Consistent, ConDiS.envOf")
- A *literal* $`(a,b)` is an event $`a` with an outcome $`b`.
- A list $`E` of literals is *consistent* if no event has both outcomes in $`E`.
- Under $`E`, an event has the value of its outcome in $`E`, and the value unknown if it has
  none.
- A policy is *well formed* if every and-gate and or-gate has a child, and every k-of-n gate
  has $`1\le k\le n`.

:::leanPillCaption "eval3"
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
:::
::::

:::defTitle "thm-policy-refinement" "Settled values persist"
:::

::::theorem "thm-policy-refinement" (lean := "ConDiS.Policy.eval3_monotone") (uses := "def-policy-evaluation")
Let a valuation $`v'` agree with $`v` on every event that $`v` makes true or false. Then
$`P(v')=P(v)` for every policy $`P` that $`v` makes true or false.

:::leanPillCaption "eval3_monotone"
```anchor eval3_monotone (project := ".") (module := ConDiS.Policy.Proofs)
theorem Policy.eval3_monotone :
    ∀ (p : Policy) {env₁ env₂ : EventAtom → TriVal},
      EnvRefines env₁ env₂ → (p.eval3 env₁).leInfo (p.eval3 env₂) = Bool.true
```
:::
::::

:::defTitle "thm-compilation" "A policy and its compiled form agree"
:::

::::theorem "thm-compilation" (lean := "ConDiS.Policy.satisfied_toNNF_dual_iff") (uses := "def-policy-evaluation, def-not")
Let $`P` be well formed, with negation-free {bpref "def-not"}[translations] $`P^+` and
$`P^-`, and let $`E` be consistent. Write $`E\models Q` when the literals of $`E` satisfy
$`Q`. Then:

$$`\begin{aligned}
E\models P^+ &\iff P(E)=\mathsf{true},\\
E\models P^- &\iff P(E)=\mathsf{false}.
\end{aligned}`

:::leanPillCaption "satisfied_toNNF_dual_iff"
```anchor satisfied_toNNF_dual_iff (project := ".") (module := ConDiS.Policy.Proofs)
theorem Policy.satisfied_toNNF_dual_iff :
    ∀ (p : Policy) {E : List SignedLit}, Consistent E → p.wellFormedB = true →
      (p.toNNFPos.satisfied E = true ↔ p.eval3 (envOf E) = .true) ∧
      (p.toNNFNeg.satisfied E = true ↔ p.eval3 (envOf E) = .false)
```
:::
::::

{pageReferences}

# And

:::defTitle "def-and" "And: additive sharing"
:::

::::definition "def-and" (lean := "ConDiS.SecretSharing.splitAdditiveM, ConDiS.SecretSharing.reconstructSum") (uses := "def-policy-evaluation")
- *Value:* true if all children are true, false if one is false, unknown otherwise.
- *Shares* of $`s\in F` among $`n\ge1` children, for $`r_1,\ldots,r_{n-1}` uniform in $`F`:

$$`(s_1,\ldots,s_n)=\left(r_1,\ldots,r_{n-1},\,s-\sum_{i=1}^{n-1}r_i\right).`

- *Reconstruction:* the sum of the $`n` child values.

:::leanPillCaption "splitAdditiveM"
```anchor splitAdditiveM (project := ".") (module := ConDiS.SecretSharing.Scheme)
def splitAdditiveM {m : Type → Type*} [Monad m] (sample : m F) : Nat → F → m (List F)
  | 0, _ => pure []
  | 1, s => pure [s]
  | n + 2, s => do
      let r ← sample
      let rest ← splitAdditiveM sample (n + 1) (s - r)
      pure (r :: rest)
```
:::
::::

:::defTitle "thm-and-privacy" "One missing share hides the secret"
:::

::::theorem "thm-and-privacy" (lean := "ConDiS.SecretSharing.splitAdditiveM_zeroAt_evalDistEq") (uses := "def-and")
For every $`0\le j<n` and all $`s_0,s_1\in F`, the {bpref "def-and"}[shares] of $`s_0` and of
$`s_1`, with share $`j` replaced by $`0`, have the same distribution.

:::leanPillCaption "splitAdditiveM_zeroAt_evalDistEq"
```anchor splitAdditiveM_zeroAt_evalDistEq (project := ".") (module := ConDiS.SecretSharing.Privacy)
theorem splitAdditiveM_zeroAt_evalDistEq {F : Type} [Field F] [SampleableType F] :
    ∀ (n j : Nat), j < n → ∀ s₀ s₁ : F,
      (zeroAt j <$> splitAdditiveM ($ᵗ F : ProbComp F) n s₀) =ᵈ
        (zeroAt j <$> splitAdditiveM ($ᵗ F : ProbComp F) n s₁)
```
:::
::::

{pageReferences}

# Or

:::defTitle "def-or" "Or: replication"
:::

::::definition "def-or" (lean := "ConDiS.SecretSharing.shareListReplicateM, ConDiS.SecretSharing.reconstructAny") (uses := "def-policy-evaluation")
- *Value:* true if one child is true, false if all are false, unknown otherwise.
- *Shares:* every child receives $`s`.
- *Reconstruction:* the value of the first child that reconstructs.

:::leanPillCaption "shareListReplicateM"
```anchor shareListReplicateM (project := ".") (module := ConDiS.SecretSharing.Scheme)
def shareListReplicateM {m : Type → Type*} [Monad m] (sample : m F) :
    List MonotonePolicy → F → m (List (ShareTree F))
  | [], _ => pure []
  | p :: ps, s => do
      let t ← shareM sample p s
      let ts ← shareListReplicateM sample ps s
      pure (t :: ts)
```
:::
::::

{pageReferences}

# k of n

:::defTitle "def-threshold" "k of n: Shamir sharing"
:::

::::definition "def-threshold" (lean := "ConDiS.SecretSharing.shamirEvaluations, ConDiS.SecretSharing.lagrangeAtZero") (uses := "def-policy-evaluation")
The threshold scheme of {Informal.citet Sha79}[].

- *Value:* true if at least $`k` children are true, false if at least $`n-k+1` are false,
  unknown otherwise.
- *Shares* of $`s\in F`, for $`a_1,\ldots,a_{k-1}` uniform in $`F`: child $`i` receives

$$`s_i=P(i),\qquad P(X)=s+\sum_{j=1}^{k-1}a_j X^j,\qquad 1\le i\le n.`

- *Reconstruction:* interpolation at $`0` from the first $`k` children that reconstruct, at
  their own indices; $`\bot` if fewer than $`k` do.

:::leanPillCaption "shamirEvaluations"
```anchor shamirEvaluations (project := ".") (module := ConDiS.SecretSharing.Scheme)
def shamirEvaluations (s : F) (coeffs : List F) (n : Nat) : List F :=
  shamirEvaluationsAux s coeffs 0 n
```
:::
::::

:::defTitle "thm-interpolation" "Interpolation at zero"
:::

::::theorem "thm-interpolation" (lean := "ConDiS.SecretSharing.lagrangeAtZero_eq_secret") (uses := "def-threshold")
For every polynomial $`P` over a field with $`\deg P<k` and $`k\ge1`, interpolation at $`0`
from $`k` evaluations at distinct points returns $`P(0)`.

:::leanPillCaption "lagrangeAtZero_eq_secret"
```anchor lagrangeAtZero_eq_secret (project := ".") (module := ConDiS.SecretSharing.Correctness)
theorem lagrangeAtZero_eq_secret {s : F} {coeffs : List F} {k : Nat} {pts : List (F × F)}
    (hk1 : 1 ≤ k) (hcoeffs : coeffs.length = k - 1) (hlen : pts.length = k)
    (hnodup : (pts.map Prod.fst).Nodup)
    (heval : ∀ p ∈ pts, p.2 = evalCoeffs (s :: coeffs) p.1) :
    lagrangeAtZero pts = s
```
:::
::::

{pageReferences}

# Not

:::defTitle "def-not" "Not: the opposite outcome"
:::

::::definition "def-not" (lean := "ConDiS.TriVal.not, ConDiS.Policy.toNNFPos, ConDiS.Policy.toNNFNeg") (uses := "def-policy-evaluation")
- *Value:* true and false are exchanged; unknown stays unknown.
- *Compilation:* $`P^+` asks for the positive literal of an event and $`P^-` for the negative
  one. Negation exchanges $`P^+` with $`P^-`, and with or, and

$$`\neg\big(k\text{ of }(P_1,\ldots,P_n)\big)
\ \equiv\ (n-k+1)\text{ of }(\neg P_1,\ldots,\neg P_n).`

:::leanPillCaption "toNNFPos"
```anchor toNNFPos (project := ".") (module := ConDiS.Policy.Semantics)
def toNNFPos : Policy → MonotonePolicy
  | .atom a => .lit { atom := a, expected := Bool.true }
  | .not p => toNNFNeg p
  | .after d p => (toNNFPos p).shiftAfter d
  | .and ps => .all (toNNFPosList ps)
  | .or ps => .any (toNNFPosList ps)
  | .threshold k ps => .thresh k (toNNFPosList ps)
```
:::

:::leanPillCaption "toNNFNeg"
```anchor toNNFNeg (project := ".") (module := ConDiS.Policy.Semantics)
def toNNFNeg : Policy → MonotonePolicy
  | .atom a => .lit { atom := a, expected := Bool.false }
  | .not p => toNNFPos p
  | .after d p => (toNNFNeg p).shiftAfter d
  | .and ps => .any (toNNFNegList ps)
  | .or ps => .all (toNNFNegList ps)
  | .threshold k ps => .thresh (ps.length - k + 1) (toNNFNegList ps)
```
:::
::::

{pageReferences}

# Time gate

:::defTitle "def-after" "Time gate"
:::

::::definition "def-after" (lean := "ConDiS.MonotonePolicy.shiftAfter, ConDiS.Crypto.statelessAfterBridge") (uses := "def-policy-evaluation, def-time")
For a waiting time $`d`, the gate (AFTER in the diagram) replaces each literal $`(a,b)` under
it by $`(\mathsf{after}(a,d),b)`.

- *Public:* the keys of the log authority, of the {tip "time-source"}[time source] and of the
  gate's checker.
- *Witness:* the checker's {bpref "def-signature"}[signature] on $`(\mathsf{after}(a,d),b)`,
  issued exactly when it is shown a receipt of the log authority for $`(a,b)` at a time
  $`r_0` and a signature of the time source on a time $`r_1\ge r_0+d`.

:::leanPillCaption "shiftAfter"
```anchor shiftAfter (project := ".") (module := ConDiS.Policy.Syntax)
def shiftAfter (deltaHours : Nat) : MonotonePolicy → MonotonePolicy
  | .lit l => .lit { l with atom := .after l.atom deltaHours }
  | .all ps => .all (shiftAfterList deltaHours ps)
  | .any ps => .any (shiftAfterList deltaHours ps)
  | .thresh k ps => .thresh k (shiftAfterList deltaHours ps)
```
:::

:::leanPillCaption "statelessAfterBridge"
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
:::
::::

:::defTitle "impl-after" "In the program: the checker of the time gate"
:::

::::definition "impl-after" (lean := "ConDiS.Exec.execStatelessAfterBridge") (uses := "def-after")
{tip "program"}[Program code.] The receipt and the signature are verified for the exact
literal and times. The three keys are {tip "demo-key"}[demo keys], and
{tip "delta-hours"}[times are in seconds].

:::leanPillCaption "execStatelessAfterBridge"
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
:::
::::

:::defTitle "thm-after" "The checker signs exactly when the wait has passed"
:::

::::theorem "thm-after" (lean := "ConDiS.Crypto.statelessAfterBridge_spec, ConDiS.MonotonePolicy.satisfiedB_shiftAfter") (uses := "def-after")
Fix a literal $`(a,b)`, a waiting time $`d`, times $`r_0,r_1`, and the three keys.

* If $`r_0+d\le r_1`, the {bpref "def-after"}[checker], given the log authority's receipt at
  $`r_0` and the time source's signature on $`r_1`, returns an attestation that verifies and
  decrypts every share encrypted for $`(\mathsf{after}(a,d),b)`.
* Every attestation it returns, on any input, names $`(\mathsf{after}(a,d),b)` and implies
  that the receipt and the signature verify and that $`r_0+d\le r_1`.

:::leanPillCaption "statelessAfterBridge_spec"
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
:::

For every negation-free policy $`Q` and predicate $`A` on literals, with
$`A_d(a,b)=A(\mathsf{after}(a,d),b)`, the delayed $`Q` is satisfied by $`A` if and only if
$`Q` is satisfied by $`A_d`.

:::leanPillCaption "satisfiedB_shiftAfter"
```anchor satisfiedB_shiftAfter (project := ".") (module := ConDiS.Policy.Proofs)
theorem MonotonePolicy.satisfiedB_shiftAfter (d : Nat) (auth : SignedLit → Bool) :
    ∀ mp : MonotonePolicy,
      (mp.shiftAfter d).satisfiedB auth =
        mp.satisfiedB (fun l ↦ auth { l with atom := .after l.atom d })
```
:::
::::

{pageReferences}

# Reconstruction and share privacy

:::defTitle "def-share-tree" "Share tree"
:::

::::definition "def-share-tree" (lean := "ConDiS.SecretSharing.shareProb, ConDiS.ShareTree.mask, ConDiS.SecretSharing.reconstructTree, ConDiS.SecretSharing.ValidFieldFor") (uses := "def-and, def-or, def-threshold")
Secret sharing for monotone functions, of which a negation-free policy is one, is the
subject of {Informal.citet BL88}[].

- $`T_s` is the random tree of shares of $`s\in F` under a negation-free policy, with one
  share per leaf.
- $`M_A(T_s)` keeps the shares of the leaves whose literal satisfies the predicate $`A`, and
  removes the others.

:::leanPillCaption "shareProb"
```anchor shareProb (project := ".") (module := ConDiS.SecretSharing.Scheme)
def shareProb [SampleableType F] (mp : MonotonePolicy) (secret : F) : ProbComp (ShareTree F) :=
  shareM ($ᵗ F) mp secret
```
:::

:::leanPillCaption "mask"
```anchor mask (project := ".") (module := ConDiS.Policy.ShareTree)
def mask {α : Type} (auth : SignedLit → Bool) : ShareTree α → ShareTree (Option α)
  | .leaf lit v => .leaf lit (if auth lit then some v else none)
  | .all cs => .all (maskList auth cs)
  | .any cs => .any (maskList auth cs)
  | .thresh k cs => .thresh k (maskList auth cs)
```
:::

:::leanPillCaption "reconstructTree"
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
:::

- $`F` is *valid* for the policy if $`1,\ldots,w` are nonzero in $`F`, where $`w` is the
  largest number of children of a k-of-n gate.

:::leanPillCaption "ValidFieldFor"
```anchor ValidFieldFor (project := ".") (module := ConDiS.SecretSharing.Correctness)
def ValidFieldFor (F : Type) [Field F] (mp : MonotonePolicy) : Prop :=
  ∀ m : Nat, 1 ≤ m → m ≤ mp.maxThreshWidth → (m : F) ≠ 0
```
:::
::::

:::defTitle "impl-share-tree" "In the program: sharing and reconstruction"
:::

::::definition "impl-share-tree" (lean := "ConDiS.Exec.execShareTree, ConDiS.Exec.execReconstructTree") (uses := "def-share-tree")
{tip "program"}[Program code.] The same rules modulo the subgroup order $`q`, with the random
scalars taken from a list drawn in advance.

:::leanPillCaption "execShareTree"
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
:::

:::leanPillCaption "execReconstructTree"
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
:::
::::

:::defTitle "thm-reconstruction" "Reconstruction"
:::

::::theorem "thm-reconstruction" (lean := "ConDiS.SecretSharing.reconstructTree_mask_spec, ConDiS.SecretSharing.reconstruct_share_eq_some") (uses := "def-share-tree")
Let $`Q` be a well-formed negation-free policy over a {bpref "def-share-tree"}[valid field].
For every possible tree $`t` of shares of $`s` and every predicate $`A` on literals,
reconstruction from $`M_A(t)` returns $`s` or $`\bot`, and returns $`s` if $`A` satisfies
$`Q`.

:::leanPillCaption "reconstructTree_mask_spec"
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
:::

:::leanPillCaption "reconstruct_share_eq_some"
```anchor reconstruct_share_eq_some (project := ".") (module := ConDiS.SecretSharing.Correctness)
theorem reconstruct_share_eq_some {mp : MonotonePolicy} {auth : SignedLit → Bool}
    (hw : mp.WellFormed) (hF : ValidFieldFor F mp) (hsat : mp.satisfiedB auth = true)
    (s : F) {t : ShareTree F} (ht : t ∈ support (shareProb mp s)) :
    reconstructTree (t.mask auth) = some s
```
:::
::::

:::defTitle "thm-share-privacy" "Share privacy"
:::

::::theorem "thm-share-privacy" (lean := "ConDiS.SecretSharing.evalDist_share_unauthorized_eq") (uses := "def-share-tree")
Let $`Q` be a well-formed negation-free policy over a {bpref "def-share-tree"}[valid field],
and $`A` a predicate on literals that does not satisfy $`Q`. Then, for all secrets $`s_0`
and $`s_1`, the masked trees have the same distribution:

$$`M_A(T_{s_0})\ \overset{d}{=}\ M_A(T_{s_1}).`

:::leanPillCaption "evalDist_share_unauthorized_eq"
```anchor evalDist_share_unauthorized_eq (project := ".") (module := ConDiS.SecretSharing.Privacy)
theorem evalDist_share_unauthorized_eq {mp : MonotonePolicy} {auth : SignedLit → Bool}
    (hw : mp.WellFormed) (hF : ValidFieldFor F mp) (hunsat : mp.satisfiedB auth = false)
    (s₀ s₁ : F) :
    letI : MeasurableSpace (ShareTree (Option F)) := ⊤
    𝒟[ShareTree.mask auth <$> shareProb mp s₀] =
      𝒟[ShareTree.mask auth <$> shareProb mp s₁]
```
:::
::::

{pageReferences}
