import ConDiSDocs.Common
import ConDiS.Crypto.Security
import ConDiS.UI.Update

/-! Witnesses, Studio operations, and verification theorems for the five leaf conditions. -/

open Verso.Genre Verso.Genre.Manual Verso.Code.External Informal

#doc (Manual) "Policy conditions" =>

A leaf requires evidence for a particular outcome of a condition. A signed literal pairs the
condition with its expected Boolean outcome. A signature, a proof-verifier attestation, or a
polynomial opening can supply the pairing witness that unlocks the share at that leaf.

# Signature

:::defTitle "def-signature" "Signature on a literal"
:::

::::definition "def-signature" (lean := "ConDiS.BilinearPairing.blsSign, ConDiS.BilinearPairing.blsVerify, ConDiS.BilinearPairing.blsLinearStmt")
Let $`e:G_1\times G_2\to G_T` be a bilinear pairing over a field $`F`, with distinguished
points $`g_1,g_2`, and let $`H_1` map signed literals into $`G_1`. A signature literal
$`\ell` names the authority, the message tag, and the expected outcome. For a secret scalar
$`x\in F`, the verification key is $`X=xg_2` and the signature is $`\sigma=xH_1(\ell)`.
The witness $`[\sigma]` verifies precisely when $`e(\sigma,g_2)=e(H_1(\ell),X)`.

```anchor blsVerify (project := ".") (module := ConDiS.Crypto.BilinearGroup)
def blsVerify {Lit : Type} [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : Lit → G₁) (pk : G₂) (lit : Lit) (σ : G₁) : Bool :=
  decide (bp.pair σ bp.g₂ = bp.pair (hashToG₁ lit) pk)
```
```anchor blsLinearStmt (project := ".") (module := ConDiS.Crypto.BonehFranklin)
def blsLinearStmt {Lit : Type} (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : Lit → G₁) (pk : G₂) (lit : Lit) : LinearPairingStmt G₂ GT :=
  { bases := [bp.g₂], target := bp.pair (hashToG₁ lit) pk }
```
::::

:::defTitle "impl-signature" "Signature verification in the Studio"
:::

::::definition "impl-signature" (lean := "ConDiS.Exec.execBlsSign, ConDiS.Exec.execBlsVerify") (uses := "def-signature")
The Studio hashes the encoded signed literal to a curve point and multiplies by the signing
scalar. Verification checks that the signature is a nonidentity subgroup point, that the public
key is on the curve, and that the Tate pairing equation holds.

```anchor execBlsVerify (project := ".") (module := ConDiS.Exec.Backend)
def execBlsVerify (pk : CurvePoint) (lit : SignedLit) (sig : CurvePoint) : Bool :=
  sig != .inf && sig.inSubgroupB && pk.onCurveB &&
    tatePairing sig ss512Gen == tatePairing (hashToG1 lit) pk
```
::::

:::defTitle "thm-signature" "Honest signatures verify"
:::

::::theorem "thm-signature" (lean := "ConDiS.BilinearPairing.blsVerify_blsSign") (uses := "def-signature")
For every literal $`\ell` and scalar $`x`, verification under $`xg_2` accepts
$`xH_1(\ell)`.

```anchor blsVerify_blsSign (project := ".") (module := ConDiS.Crypto.BilinearGroup)
theorem blsVerify_blsSign {Lit : Type} [DecidableEq GT]
    (bp : BilinearPairing F G₁ G₂ GT) (hashToG₁ : Lit → G₁) (sk : F) (lit : Lit) :
    bp.blsVerify hashToG₁ (bp.blsPubKey sk) lit (blsSign hashToG₁ sk lit) = true
```
::::

:::defTitle "thm-signed-leaf" "An accepted signature recovers its leaf share"
:::

::::theorem "thm-signed-leaf" (lean := "ConDiS.BonehFranklin.bfDecrypt_of_blsVerify") (uses := "def-signature")
Fix a public key $`X`, literal $`\ell`, and signature $`\sigma` accepted for that key and
literal. For every scalar share $`s`, encryption coin $`r`, and function $`H_2:G_T\to F`,
decryption of the Boneh–Franklin leaf ciphertext recovers $`s`. In additive notation, its two
components are $`U=rg_2` and $`V=s+H_2(r\,e(H_1(\ell),X))`, and decryption returns
$`V-H_2(e(\sigma,U))`.

```anchor bfDecrypt_of_blsVerify (project := ".") (module := ConDiS.Crypto.BonehFranklin)
theorem bfDecrypt_of_blsVerify [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : SignedLit → G₁) (hashGTToF : GT → F)
    (pk : G₂) (lit : SignedLit) (σ : G₁) (share r : F)
    (hver : bp.blsVerify hashToG₁ pk lit σ = true) :
    bfDecrypt bp hashGTToF σ (bfEncryptDet bp hashToG₁ hashGTToF pk lit share r) = share
```
::::

:::defTitle "thm-signature-cdh" "Single-target signature verification and computational Diffie–Hellman"
:::

::::theorem "thm-signature-cdh" (lean := "ConDiS.Crypto.blsSingleForgery_eq_cdh") (uses := "def-signature")
Suppose both source groups are the same group, their distinguished points agree at $`g`, and
$`P\mapsto e(P,g)` is injective. Sample independent uniform scalars $`a,x` and give an
adversary $`(g,ag,xg)`. Let $`\sigma` be its output. The experiment accepting when
$`e(\sigma,g)=e(ag,xg)` is equal, as a Boolean probabilistic computation, to the computational
Diffie–Hellman experiment accepting when $`\sigma=(ax)g`. The point $`ag` represents the
single target's hash and $`xg` the verification key.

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
::::

# Time

:::defTitle "def-time" "Beacon evidence for a release time"
:::

::::definition "def-time" (lean := "ConDiS.EventAtom.resolveNow") (uses := "def-signature")
When a template requests a delay $`d`, locking it at Unix time $`t_0` fixes the release time
$`t=t_0+d` in seconds. The time condition uses the beacon's public key and the positive literal
for this exact $`t`. The beacon emits a BLS signature on that literal. A positive beacon
signature verifies by {bpref "thm-signature"}[BLS correctness] and recovers its Boneh–Franklin
leaf share by {bpref "thm-signed-leaf"}[signature-based decryption].
::::

:::defTitle "impl-time" "Issuing the beacon attestation"
:::

::::definition "impl-time" (lean := "ConDiS.Exec.execBeaconSignRound, ConDiS.UI.EditorState.emitBeaconArchiveUpTo") (uses := "def-time")
The Studio's beacon archive can publish its current positive timestamp and serve requested
positive timestamps up to its current time. For each newly published round, the emitter looks up
the beacon authority and signs the positive time literal for that round.

```anchor execBeaconSignRound (project := ".") (module := ConDiS.Exec.Backend)
def execBeaconSignRound (oracles : List ExecOracleKey) (r : Nat) : Option ExecAttestation := do
  let beacon ← oracles.find? (fun o ↦ o.id == timeBeaconId)
  let lit : SignedLit := { atom := .time r, expected := true }
  some { lit := lit, witness := [execBlsSign (beacon.simSecretKey?.getD 1) lit] }
```
::::

# Commitment

:::defTitle "def-kzg" "Polynomial evaluation and disequality"
:::

::::definition "def-kzg" (lean := "ConDiS.Crypto.kzgPosStmt, ConDiS.Crypto.kzgNegStmt")
Let $`f\in F[X]` be a polynomial and $`\tau` the setup scalar. The public parameters include
$`S=\tau g_2` and the commitment is $`C=f(\tau)g_2`. For a query point $`z` and claimed value
$`y`, the polarity selects a pairing statement.

* Equality $`f(z)=y` requires a single point $`W` satisfying
  $`e(W,S-zg_2)=e(g_1,C-yg_2)`.
* Disequality $`f(z)\ne y` requires two points $`W_1,W_2` satisfying
  $`e(W_1,C-yg_2)+e(W_2,S-zg_2)=e(g_1,g_2)`.

```anchor kzgPosStmt (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
def kzgPosStmt (bp : BilinearPairing F G₁ G₂ GT) (srs₂ C₂ : G₂) (z y : F) :
    LinearPairingStmt G₂ GT :=
  { bases := [srs₂ - z • bp.g₂]
    target := bp.pair bp.g₁ (C₂ - y • bp.g₂) }
```
```anchor kzgNegStmt (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
def kzgNegStmt (bp : BilinearPairing F G₁ G₂ GT) (srs₂ C₂ : G₂) (z y : F) :
    LinearPairingStmt G₂ GT :=
  { bases := [C₂ - y • bp.g₂, srs₂ - z • bp.g₂]
    target := bp.pair bp.g₁ bp.g₂ }
```
::::

:::defTitle "impl-kzg" "Computing an opening in the Studio"
:::

::::definition "impl-kzg" (lean := "ConDiS.Exec.execProveKzgOpening") (uses := "def-kzg")
From the registered coefficients the prover computes $`f(z)` and the quotient polynomial
$`q(X)=(f(X)-f(z))/(X-z)`. Evaluating $`q` in the public setup powers yields $`Q=q(\tau)g_1`.
When the claimed value agrees with $`f(z)` modulo the scalar order, the prover returns the
positive literal and $`[Q]`. Otherwise it returns the negative literal and
$`[c g_1,-cQ]` for $`c=(f(z)-y)^{-1}`.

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
::::

:::defTitle "thm-kzg-open" "Honest openings verify and recover the share"
:::

::::theorem "thm-kzg-open" (lean := "ConDiS.Crypto.kzgPos_complete, ConDiS.Crypto.kzgNeg_complete") (uses := "def-kzg")
For every polynomial, setup scalar, evaluation point, claimed value, field share, and encryption
coin, the honest witness for the true polarity verifies its pairing statement and decrypts
the corresponding encryption to the original share. The equality witness is the quotient point.
The disequality witness consists of the two Bézout points defined above.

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
::::

:::defTitle "thm-kzg-extraction" "Extraction from a false equality opening"
:::

::::theorem "thm-kzg-extraction" (lean := "ConDiS.Crypto.kzgPos_false_witness_solves_qSDH") (uses := "def-kzg")
Assume that $`P\mapsto e(P,g_2)` is injective, $`\tau\ne z`, and $`f(z)\ne y`. For every
accepted equality witness $`[W]` for the claim $`f(z)=y`, the quotient point $`Q=q(\tau)g_1`
satisfies
$$`
(f(z)-y)^{-1}(W-Q)=(\tau-z)^{-1}g_1.
`
Here $`q(X)=(f(X)-f(z))/(X-z)`.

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
::::

# Private Proof

:::defTitle "def-private-proof" "Attestation for an accepted private proof"
:::

::::definition "def-private-proof" (lean := "ConDiS.Crypto.statelessSnarkBridge") (uses := "def-signature")
Fix a proof verifier for statements specified by polynomial coefficients, a public value,
and an expected polarity. Given the statement and a proof, the bridge runs the verifier.
On acceptance it signs the literal for that statement and polarity under its own key.
On rejection it returns no attestation.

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
::::

:::defTitle "impl-private-proof" "Checking a private proof in the Studio"
:::

::::definition "impl-private-proof" (lean := "ConDiS.Exec.execVerifyR1csNizk, ConDiS.Exec.execStatelessSnarkBridgePos") (uses := "def-private-proof")
The positive private-proof condition uses a public point $`Y` and coefficients
$`a_2,a_1,a_0` for a witness $`w` such that $`Y=(a_2w^2+a_1w+a_0)G`.
The concrete verifier checks the scalar ranges, the nonconstant polynomial, the encoded point,
subgroup membership, and two equations using a Fiat–Shamir challenge. The positive bridge
signs the statement after that verifier accepts.

```anchor execStatelessSnarkBridgePos (project := ".") (module := ConDiS.Exec.Backend)
def execStatelessSnarkBridgePos (oracles : List ExecOracleKey)
    (a2 a1 a0 y : Nat) (π : ExecR1csZkProof) : Option ExecAttestation := do
  guard (execVerifyR1csNizk a2 a1 a0 y π)
  let zkEntity ← oracles.find? (fun o ↦ o.id == zkVerifierId)
  let lit : SignedLit := { atom := .snark a2 a1 a0 y, expected := true }
  some { lit := lit, witness := [execBlsSign (zkEntity.simSecretKey?.getD 1) lit] }
```
::::

:::defTitle "thm-private-proof" "Acceptance at the private-proof bridge"
:::

::::theorem "thm-private-proof" (lean := "ConDiS.Crypto.statelessSnarkBridge_complete, ConDiS.Crypto.statelessSnarkBridge_sound") (uses := "def-private-proof")
For every supplied predicate on proofs, if it accepts a proof for a given statement and polarity,
the bridge emits a verifying attestation that decrypts every leaf share encrypted for that
literal under the bridge key. Conversely, if the bridge emits an attestation, the predicate
accepted that proof, and the attestation names the submitted statement and polarity.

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
```anchor statelessSnarkBridge_sound (project := ".") (module := ConDiS.Crypto.WitnessEncryption)
theorem statelessSnarkBridge_sound (hashToG₁ : SignedLit → G₁) (skZk : F)
    (snarkVerify : Nat → Nat → Nat → Nat → Bool → SnarkProof → Bool)
    {a2 a1 a0 y : Nat} {expected : Bool} {π : SnarkProof}
    {att : SignedAttestation G₁}
    (h : statelessSnarkBridge hashToG₁ skZk snarkVerify a2 a1 a0 y expected π = some att) :
    snarkVerify a2 a1 a0 y expected π = true ∧
      att.lit = { atom := .snark a2 a1 a0 y, expected := expected }
```
::::

# Public Proof

:::defTitle "def-public-proof" "Attestation for a revealed witness"
:::

::::definition "def-public-proof" (lean := "ConDiS.Crypto.statelessPubWitnessBridge") (uses := "def-signature")
A public-witness condition fixes a predicate kind and target. Given a revealed witness, the
bridge evaluates the supplied predicate for that kind and target. On acceptance it signs the
positive literal. On rejection it returns no attestation.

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
::::

:::defTitle "impl-public-proof" "Checking a public witness in the Studio"
:::

::::definition "impl-public-proof" (lean := "ConDiS.Exec.evalPubWitnessPred, ConDiS.Exec.execStatelessPubWitnessPos, ConDiS.Exec.execStatelessPubWitnessNeg") (uses := "def-public-proof")
The executable evaluator accepts a nontrivial factor, a bounded hash residue preimage, a bounded
discrete logarithm, a bounded proof-of-work nonce, or a claim code matching a full SHA-256 lock,
according to the predicate kind. A separate negative branch signs a negative literal when its
bounded search covers the predicate domain and finds no witness. The claim-code predicate has
no such exhaustive search.

```anchor execStatelessPubWitnessPos (project := ".") (module := ConDiS.Exec.Backend)
def execStatelessPubWitnessPos (oracles : List ExecOracleKey)
    (kind : PubPredKind) (target w : Nat) : Option ExecAttestation := do
  guard (evalPubWitnessPred kind target w)
  let pubEntity ← oracles.find? (fun o ↦ o.id == pubWitnessId)
  let lit : SignedLit := { atom := .pubWitness kind target, expected := true }
  some { lit := lit, witness := [execBlsSign (pubEntity.simSecretKey?.getD 1) lit] }
```
::::

:::defTitle "thm-public-proof" "Acceptance at the public-witness bridge"
:::

::::theorem "thm-public-proof" (lean := "ConDiS.Crypto.statelessPubWitnessBridge_spec") (uses := "def-public-proof")
For every predicate and revealed witness, acceptance yields a verifying attestation that decrypts
each field share encrypted for the positive literal under the bridge key. Conversely, whenever
the bridge returns an attestation, it names that positive literal and the predicate accepted the
submitted witness.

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
::::
