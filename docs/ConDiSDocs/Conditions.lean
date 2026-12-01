import ConDiSDocs.Common
import ConDiSDocs.ReferenceList
import ConDiS.Crypto.Security
import ConDiS.UI.Update

/-! The five conditions: their pairing statements, the program's code, and the theorems. -/

open Verso.Genre Verso.Genre.Manual Verso.Code.External Informal

#doc (Manual) "Conditions" =>

Each condition has a public statement and a witness. A witness is a list of points of $`G_1`
that satisfies a pairing equation, and it decrypts the share encrypted at its leaf.

Encryption to a statement, with decryption by a witness, is witness encryption
{Informal.citep GGSW13}[]. The starting point of ConDiS is {Informal.citet GHKKP25}[], who
build witness encryption for relations induced by linearly verifiable arguments.

{pageReferences}

# Signature

:::defTitle "def-signature" "Signature condition (BLS)"
:::

::::definition "def-signature" (lean := "ConDiS.BilinearPairing.blsSign, ConDiS.BilinearPairing.blsVerify, ConDiS.BilinearPairing.blsLinearStmt")
The signature scheme of {Informal.citet BLS01}[], with signatures in $`G_1` and keys in
$`G_2`.

Let $`e:G_1\times G_2\to G_T` be a bilinear pairing over a field $`F`, with points
$`g_1,g_2`, and $`H_1` a hash from literals to $`G_1`.

- *Public:* a literal $`\ell=(\mathit{authority},\mathit{tag},b)`, with its
  {tip "sig-tag"}[tag], and the authority's key $`X=xg_2`.
- *Witness:* the signature $`\sigma=xH_1(\ell)`.
- *Check:* $`e(\sigma,g_2)=e(H_1(\ell),X)`.

:::leanPillCaption "blsVerify"
```anchor blsVerify (project := ".") (module := ConDiS.Crypto.BilinearGroup)
def blsVerify {Lit : Type} [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : Lit → G₁) (pk : G₂) (lit : Lit) (σ : G₁) : Bool :=
  decide (bp.pair σ bp.g₂ = bp.pair (hashToG₁ lit) pk)
```
:::

:::leanPillCaption "blsLinearStmt"
```anchor blsLinearStmt (project := ".") (module := ConDiS.Crypto.BonehFranklin)
def blsLinearStmt {Lit : Type} (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : Lit → G₁) (pk : G₂) (lit : Lit) : LinearPairingStmt G₂ GT :=
  { bases := [bp.g₂], target := bp.pair (hashToG₁ lit) pk }
```
:::
::::

:::defTitle "impl-signature" "In the program: checking a signature"
:::

::::definition "impl-signature" (lean := "ConDiS.Exec.execBlsSign, ConDiS.Exec.execBlsVerify") (uses := "def-signature")
{tip "program"}[Program code.] The check above under the Tate pairing of $`y^2=x^3+x`, with
$`X` on the curve and $`\sigma` a nonzero point of the subgroup of order $`q`. Keys are
{tip "demo-key"}[demo keys].

:::leanPillCaption "execBlsVerify"
```anchor execBlsVerify (project := ".") (module := ConDiS.Exec.Backend)
def execBlsVerify (pk : CurvePoint) (lit : SignedLit) (sig : CurvePoint) : Bool :=
  sig != .inf && sig.inSubgroupB && pk.onCurveB &&
    tatePairing sig ss512Gen == tatePairing (hashToG1 lit) pk
```
:::
::::

:::defTitle "thm-signature" "Honest signatures verify"
:::

::::theorem "thm-signature" (lean := "ConDiS.BilinearPairing.blsVerify_blsSign") (uses := "def-signature")
For every literal $`\ell` and signing key $`x`, the signature $`xH_1(\ell)` passes the check
under the key $`xg_2`.

:::leanPillCaption "blsVerify_blsSign"
```anchor blsVerify_blsSign (project := ".") (module := ConDiS.Crypto.BilinearGroup)
theorem blsVerify_blsSign {Lit : Type} [DecidableEq GT]
    (bp : BilinearPairing F G₁ G₂ GT) (hashToG₁ : Lit → G₁) (sk : F) (lit : Lit) :
    bp.blsVerify hashToG₁ (bp.blsPubKey sk) lit (blsSign hashToG₁ sk lit) = true
```
:::
::::

:::defTitle "thm-signed-leaf" "A verifying signature decrypts the leaf"
:::

::::theorem "thm-signed-leaf" (lean := "ConDiS.BonehFranklin.bfDecrypt_of_blsVerify") (uses := "def-signature")
Let $`\sigma` pass the check for $`(X,\ell)`, and let $`H_2:G_T\to F`. For every share $`s`
and coin $`r`, the ciphertext $`(U,V)=(rg_2,\ s+H_2(r\,e(H_1(\ell),X)))` satisfies

$$`V-H_2(e(\sigma,U))=s.`

This is decryption in the BasicIdent scheme of {Informal.citet BF01}[], stated here for an
asymmetric pairing and with the mask added in $`F`: $`\ell` is the identity, $`X` the master
public key and $`\sigma` the private key.

:::leanPillCaption "bfDecrypt_of_blsVerify"
```anchor bfDecrypt_of_blsVerify (project := ".") (module := ConDiS.Crypto.BonehFranklin)
theorem bfDecrypt_of_blsVerify [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : SignedLit → G₁) (hashGTToF : GT → F)
    (pk : G₂) (lit : SignedLit) (σ : G₁) (share r : F)
    (hver : bp.blsVerify hashToG₁ pk lit σ = true) :
    bfDecrypt bp hashGTToF σ (bfEncryptDet bp hashToG₁ hashGTToF pk lit share r) = share
```
:::
::::

:::defTitle "thm-signature-cdh" "Forging on one given message is CDH"
:::

::::theorem "thm-signature-cdh" (lean := "ConDiS.Crypto.blsSingleForgery_eq_cdh") (uses := "def-signature")
Assume $`G_1=G_2`, $`g_1=g_2=g`, and $`P\mapsto e(P,g)` injective. For uniform $`a,x\in F`
and an adversary answering $`\sigma` on $`(g,ag,xg)`, the experiments with these two
acceptance tests are equal as computations:

$$`e(\sigma,g)=e(ag,xg),\qquad \sigma=(ax)g.`

{tip "cdh-limits"}[One target, no signing queries.]

:::leanPillCaption "blsSingleForgery_eq_cdh"
```anchor blsSingleForgery_eq_cdh (project := ".") (module := ConDiS.Crypto.Security)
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
    DiffieHellman.cdhExperiment (F := F) bp.g₂ adv
```
:::
::::

{pageReferences}

# Time

:::defTitle "def-time" "Time condition"
:::

::::definition "def-time" (lean := "ConDiS.EventAtom.resolveNow") (uses := "def-signature")
- *Public:* the positive literal for the time $`t_0+d` in Unix seconds, where $`t_0` is the
  locking time and $`d` the waiting time; the key of the {tip "time-source"}[time source].
- *Witness:* the time source's {bpref "def-signature"}[signature] on that literal.

Encrypting to a future signature of a time source follows {Informal.citet GMR23}[], whose
time source is a threshold BLS network that signs round numbers.

:::leanPillCaption "resolveNow"
```anchor EventAtom_resolveNow (project := ".") (module := ConDiS.Policy.Syntax)
def resolveNow (nowRound : Nat) : EventAtom → EventAtom
  | .time delta => .time (nowRound + delta)
  | .after anchor d => .after (anchor.resolveNow nowRound) d
  | other => other
```
:::
::::

:::defTitle "impl-time" "In the program: the time source"
:::

::::definition "impl-time" (lean := "ConDiS.Exec.execBeaconSignRound, ConDiS.UI.EditorState.emitBeaconArchiveUpTo") (uses := "def-time")
{tip "program"}[Program code.] With a {tip "demo-key"}[demo key], the program signs the time
$`t_{\rm now}` of its clock and each requested time $`0<t\le t_{\rm now}` not yet signed.

:::leanPillCaption "execBeaconSignRound"
```anchor execBeaconSignRound (project := ".") (module := ConDiS.Exec.Backend)
def execBeaconSignRound (oracles : List ExecOracleKey) (r : Nat) : Option ExecAttestation := do
  let beacon ← oracles.find? (fun o ↦ o.id == timeBeaconId)
  let lit : SignedLit := { atom := .time r, expected := true }
  some { lit := lit, witness := [execBlsSign (beacon.simSecretKey?.getD 1) lit] }
```
:::
::::

{pageReferences}

# Commitment

:::defTitle "def-kzg" "Commitment condition (KZG)"
:::

:::::::definition "def-kzg" (lean := "ConDiS.Crypto.kzgPosStmt, ConDiS.Crypto.kzgNegStmt")
The commitment and its equality opening are those of {Informal.citet KZG10}[], with
commitments in $`G_2` and openings in $`G_1`.

Let $`C=f(\tau)g_2` commit to $`f\in F[X]`, and let $`S=\tau g_2` be the public point of the
{tip "setup"}[setup]. The literal of a claim on $`f(z)` has one of two statements.

::::::gameGrid
:::::gameCell "\\textsf{Equality}" (kind := "compact")
For $`f(z)=y`, the witness is one point $`W` satisfying

$$`e(W,S-zg_2)=e(g_1,C-yg_2).`

:::leanPillCaption "kzgPosStmt"
```anchor kzgPosStmt (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
def kzgPosStmt (bp : BilinearPairing F G₁ G₂ GT) (srs₂ C₂ : G₂) (z y : F) :
    LinearPairingStmt G₂ GT :=
  { bases := [srs₂ - z • bp.g₂]
    target := bp.pair bp.g₁ (C₂ - y • bp.g₂) }
```
:::
:::::
:::::gameCell "\\textsf{Disequality}" (kind := "compact")
For $`f(z)\ne y`, the witnesses $`W_1,W_2` satisfy

$$`\begin{aligned}
&e(W_1,C-yg_2)+e(W_2,S-zg_2)\\
&\qquad = e(g_1,g_2).
\end{aligned}`

:::leanPillCaption "kzgNegStmt"
```anchor kzgNegStmt (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
def kzgNegStmt (bp : BilinearPairing F G₁ G₂ GT) (srs₂ C₂ : G₂) (z y : F) :
    LinearPairingStmt G₂ GT :=
  { bases := [C₂ - y • bp.g₂, srs₂ - z • bp.g₂]
    target := bp.pair bp.g₁ bp.g₂ }
```
:::
:::::
::::::
:::::::

:::defTitle "impl-kzg" "In the program: computing an opening"
:::

::::definition "impl-kzg" (lean := "ConDiS.Exec.execProveKzgOpening") (uses := "def-kzg")
{tip "program"}[Program code.] Let $`q(X)=(f(X)-f(z))/(X-z)` and $`Q=q(\tau)g_1`, computed
from the public powers $`\tau^ig_1`. For a claimed value $`y` at $`z`, the opening is

$$`\begin{cases}
(\mathsf{true},[Q]) & f(z)=y, \\
(\mathsf{false},[c g_1,-cQ]),\quad c=(f(z)-y)^{-1} & f(z)\ne y.
\end{cases}`

:::leanPillCaption "execProveKzgOpening"
```anchor execProveKzgOpening (project := ".") (module := ConDiS.Exec.Backend)
def execProveKzgOpening (srs : ExecKzgPublicParams) (entry : ExecKzgEntry)
    (z y : Nat) : SignedLit × List CurvePoint :=
  let yActual := evalPolyModQ entry.proverCoeffs (z % ss512Q)
  let qCoeffs := polyQuotientAtModQ entry.proverCoeffs (z % ss512Q)
  let qPt := evalPolyInCurve srs.srsG1Powers qCoeffs
  if yActual == y % ss512Q then
    ({ atom := .kzg entry.id z y, expected := true }, [qPt])
  else
    let delta := modSub yActual (y % ss512Q) ss512Q
    let c := modInvPrime delta ss512Q
    let negC := modSub 0 c ss512Q
    ({ atom := .kzg entry.id z y, expected := false },
      [CurvePoint.smulQ c ss512Gen, CurvePoint.smulQ negC qPt])
```
:::
::::

:::defTitle "thm-kzg-open" "Honest openings verify and decrypt"
:::

::::theorem "thm-kzg-open" (lean := "ConDiS.Crypto.kzgPos_complete, ConDiS.Crypto.kzgNeg_complete") (uses := "def-kzg")
Let $`q(X)=(f(X)-f(z))/(X-z)` and $`c=(f(z)-y)^{-1}`. The witness $`W=q(\tau)g_1` when
$`f(z)=y`, and the witness $`(W_1,W_2)=(cg_1,-c\,q(\tau)g_1)` when $`f(z)\ne y`, verify their
statement and decrypt every share encrypted under it.

:::leanPillCaption "kzgPos_complete"
```anchor kzgPos_complete (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
theorem kzgPos_complete [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F) (f : F[X]) (z y τ share r : F)
    (heval : f.eval z = y) :
    let stmt := kzgPosStmt bp (τ • bp.g₂) ((f.eval τ) • bp.g₂) z y
    let π := kzgPosWitness bp f z τ
    bp.verifyLinearWitness stmt π = true ∧
      BonehFranklin.linDecrypt bp hashGTToF π
        (BonehFranklin.linEncryptDet bp hashGTToF stmt share r) = share
```
:::

:::leanPillCaption "kzgNeg_complete"
```anchor kzgNeg_complete (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
theorem kzgNeg_complete [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F) (f : F[X]) (z y τ share r : F)
    (hne : f.eval z ≠ y) :
    let stmt := kzgNegStmt bp (τ • bp.g₂) ((f.eval τ) • bp.g₂) z y
    let π := kzgNegWitness bp f z y τ
    bp.verifyLinearWitness stmt π = true ∧
      BonehFranklin.linDecrypt bp hashGTToF π
        (BonehFranklin.linEncryptDet bp hashGTToF stmt share r) = share
```
:::
::::

:::defTitle "thm-kzg-extraction" "A false opening gives a strong Diffie-Hellman solution"
:::

::::theorem "thm-kzg-extraction" (lean := "ConDiS.Crypto.kzgPos_false_witness_solves_qSDH") (uses := "def-kzg")
Assume $`P\mapsto e(P,g_2)` injective, $`\tau\ne z` and $`f(z)\ne y`. Let
$`q(X)=(f(X)-f(z))/(X-z)` and $`Q=q(\tau)g_1`. If $`W` verifies as an opening of $`f(z)=y`,
then the following identity holds:

$$`(f(z)-y)^{-1}(W-Q)=(\tau-z)^{-1}g_1.`

{tip "sdh"}[An identity; no game is defined.] The strong Diffie–Hellman problem is due to
{Informal.citet BB04}[].

:::leanPillCaption "kzgPos_false_witness_solves_qSDH"
```anchor kzgPos_false_witness_solves_qSDH (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
theorem kzgPos_false_witness_solves_qSDH [DecidableEq GT]
    (bp : BilinearPairing F G₁ G₂ GT)
    (hnondeg : ∀ P Q : G₁, bp.pair P bp.g₂ = bp.pair Q bp.g₂ → P = Q)
    (f : F[X]) (z y τ : F) (w : G₁)
    (hne : f.eval z ≠ y) (hτ : τ ≠ z)
    (hver : bp.verifyLinearWitness
      (kzgPosStmt bp (τ • bp.g₂) ((f.eval τ) • bp.g₂) z y) [w] = true) :
    (f.eval z - y)⁻¹ • (w - ((f /ₘ (X - C z)).eval τ) • bp.g₁) = (τ - z)⁻¹ • bp.g₁
```
:::
::::

{pageReferences}

# Private Proof

:::defTitle "def-private-proof" "Private Proof condition"
:::

::::definition "def-private-proof" (lean := "ConDiS.Crypto.statelessSnarkBridge") (uses := "def-signature")
- *Public:* a literal $`\ell` with coefficients $`a_2,a_1,a_0`, a value $`y` and an outcome
  $`b`; the checker's key.
- *Witness:* the checker's {bpref "def-signature"}[signature] on $`\ell`, issued exactly when
  a predicate $`V(\ell,\pi)` accepts the submitted proof $`\pi`.

$`V` is a parameter of the definition. {tip "lean-names"}[Lean names.]

:::leanPillCaption "statelessSnarkBridge"
```anchor statelessSnarkBridge (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
def statelessSnarkBridge (hashToG₁ : SignedLit → G₁) (skZk : F)
    (snarkVerify : Nat → Nat → Nat → Nat → Bool → SnarkProof → Bool)
    (a2 a1 a0 y : Nat) (expected : Bool) (π : SnarkProof) :
    Option (SignedAttestation G₁) :=
  let lit : SignedLit := { atom := .snark a2 a1 a0 y, expected := expected }
  if snarkVerify a2 a1 a0 y expected π then
    some (SignedAttestation.ofBls lit (BilinearPairing.blsSign hashToG₁ skZk lit))
  else
    none
```
:::
::::

:::defTitle "impl-private-proof" "In the program: the proof and its check"
:::

::::definition "impl-private-proof" (lean := "ConDiS.Exec.execVerifyR1csNizk, ConDiS.Exec.execStatelessSnarkBridgePos") (uses := "def-private-proof")
{tip "program"}[Program code.] A sigma protocol over a Pedersen commitment
{Informal.citep Ped91}[], made non-interactive by the Fiat–Shamir transform
{Informal.citep FS86}[].

- *Statement:* $`Y=(a_2w^2+a_1w+a_0)G`, for a public point $`Y` and a hidden $`w`.
- *Proof:* $`\pi=(C_w,A_1,A_2,z_w,z_r,z_\alpha)` with $`C_w=wG+r_wH`.
- *Check:* $`a_2,a_1,a_0,z_w,z_r,z_\alpha<q`; $`(a_2,a_1)\ne(0,0)`; $`Y,C_w,A_1,A_2` in the
  subgroup of order $`q`; and, for the challenge $`e`, a hash of the statement and of
  $`C_w,A_1,A_2`,

$$`z_wG+z_rH=A_1+eC_w,\qquad z_w(a_2C_w)+z_\alpha H=A_2+e(Y-a_0G-a_1C_w).`

The checker signs with a {tip "demo-key"}[demo key], and
{tip "priv-neg"}[only the positive literal].

:::leanPillCaption "execStatelessSnarkBridgePos"
```anchor execStatelessSnarkBridgePos (project := ".") (module := ConDiS.Exec.Backend)
def execStatelessSnarkBridgePos (oracles : List ExecOracleKey)
    (a2 a1 a0 y : Nat) (π : ExecR1csZkProof) : Option ExecAttestation := do
  guard (execVerifyR1csNizk a2 a1 a0 y π)
  let zkEntity ← oracles.find? (fun o ↦ o.id == zkVerifierId)
  let lit : SignedLit := { atom := .snark a2 a1 a0 y, expected := true }
  some { lit := lit, witness := [execBlsSign (zkEntity.simSecretKey?.getD 1) lit] }
```
:::
::::

:::defTitle "thm-private-proof" "The checker signs exactly the accepted proofs"
:::

::::theorem "thm-private-proof" (lean := "ConDiS.Crypto.statelessSnarkBridge_complete, ConDiS.Crypto.statelessSnarkBridge_sound") (uses := "def-private-proof")
The {bpref "def-private-proof"}[checker] returns an attestation if and only if $`V(\ell,\pi)`
accepts. The attestation names $`\ell`, verifies under the checker's key, and decrypts every
share encrypted for $`\ell` under that key.

:::leanPillCaption "statelessSnarkBridge_complete"
```anchor statelessSnarkBridge_complete (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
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
```
:::

:::leanPillCaption "statelessSnarkBridge_sound"
```anchor statelessSnarkBridge_sound (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
theorem statelessSnarkBridge_sound (hashToG₁ : SignedLit → G₁) (skZk : F)
    (snarkVerify : Nat → Nat → Nat → Nat → Bool → SnarkProof → Bool)
    {a2 a1 a0 y : Nat} {expected : Bool} {π : SnarkProof}
    {att : SignedAttestation G₁}
    (h : statelessSnarkBridge hashToG₁ skZk snarkVerify a2 a1 a0 y expected π = some att) :
    snarkVerify a2 a1 a0 y expected π = true ∧
      att.lit = { atom := .snark a2 a1 a0 y, expected := expected }
```
:::
::::

{pageReferences}

# Public Proof

:::defTitle "def-public-proof" "Public Proof condition"
:::

::::definition "def-public-proof" (lean := "ConDiS.Crypto.statelessPubWitnessBridge") (uses := "def-signature")
- *Public:* a kind of puzzle $`k` and a target $`t`; the checker's key.
- *Witness:* the checker's {bpref "def-signature"}[signature] on the positive literal of
  $`(k,t)`, issued exactly when a predicate $`P(k,t,w)` holds for the published answer $`w`.

$`P` is a parameter of the definition.

:::leanPillCaption "statelessPubWitnessBridge"
```anchor statelessPubWitnessBridge (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
def statelessPubWitnessBridge {Witness : Type} (hashToG₁ : SignedLit → G₁) (skPub : F)
    (evalPred : PubPredKind → Nat → Witness → Bool)
    (kind : PubPredKind) (target : Nat) (w : Witness) :
    Option (SignedAttestation G₁) :=
  let lit : SignedLit := { atom := .pubWitness kind target, expected := true }
  if evalPred kind target w then
    some (SignedAttestation.ofBls lit (BilinearPairing.blsSign hashToG₁ skPub lit))
  else
    none
```
:::
::::

:::defTitle "impl-public-proof" "In the program: the puzzles"
:::

::::definition "impl-public-proof" (lean := "ConDiS.Exec.evalPubWitnessPred, ConDiS.Exec.execStatelessPubWitnessPos, ConDiS.Exec.execStatelessPubWitnessNeg") (uses := "def-public-proof")
{tip "program"}[Program code.] $`P(k,t,w)` for the five kinds of puzzle:

- factor: $`1<w<t` and $`w` divides $`t`;
- hash tag: $`1\le w\le 2000` and the {tip "hash-tag"}[tag] of $`w` is $`t \bmod 1000`;
- discrete logarithm: $`1\le w\le 2000` and $`5^w\equiv t\not\equiv 0 \pmod{65537}`;
- nonce: $`1\le w\le 4096`, $`t\ne 0`, and a SHA-256 hash of $`(t,w)` starts with nine zero
  bits;
- code: a SHA-256 hash of the code is $`t`.

The checker signs with a {tip "demo-key"}[demo key];
{tip "pub-neg"}[the negative literal needs an exhaustive search].

:::leanPillCaption "execStatelessPubWitnessPos"
```anchor execStatelessPubWitnessPos (project := ".") (module := ConDiS.Exec.Backend)
def execStatelessPubWitnessPos (oracles : List ExecOracleKey)
    (kind : PubPredKind) (target w : Nat) : Option ExecAttestation := do
  guard (evalPubWitnessPred kind target w)
  let pubEntity ← oracles.find? (fun o ↦ o.id == pubWitnessId)
  let lit : SignedLit := { atom := .pubWitness kind target, expected := true }
  some { lit := lit, witness := [execBlsSign (pubEntity.simSecretKey?.getD 1) lit] }
```
:::
::::

:::defTitle "thm-public-proof" "The checker signs exactly the accepted answers"
:::

::::theorem "thm-public-proof" (lean := "ConDiS.Crypto.statelessPubWitnessBridge_spec") (uses := "def-public-proof")
The {bpref "def-public-proof"}[checker] returns an attestation if and only if $`P(k,t,w)`
holds. The attestation names the positive literal of $`(k,t)`, verifies under the checker's
key, and decrypts every share encrypted for that literal under that key.

:::leanPillCaption "statelessPubWitnessBridge_spec"
```anchor statelessPubWitnessBridge_spec (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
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
```
:::
::::

{pageReferences}
