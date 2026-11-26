/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VeriDisclose.SecretSharing.Scheme
public import VeriDisclose.Crypto.BonehFranklin

/-!
# Conditional Secret Disclosure Blob Protocol (Unified IBE + Linear Witness Encryption)

Composes policy NNF compilation, finite-field tree secret sharing, Multi-Term Linear Pairing
Witness Encryption (specializing to Boneh–Franklin IBE for `.sig`, `.time`, and `.snark`, and
to signer-free KZG Linear WE for `.kzg`), commitment, and symmetric payload encryption into:

- `depositM`: commits to `secret`, shares root scalar `k₀` across `policy.toNNF`, encrypts each
  leaf share under its public `LinearPairingStmt` (`resolveStmt lit`), encrypts `(secret, opening)`
  under `kdf(k₀)`, and outputs a public `ServerBlob`.
- `disclose`: given a `ServerBlob` and public leaf witnesses/attestations, checks
  `verifyLinearWitness`, literal consistency, and `Policy.eval3 == .true`, decrypts satisfied leaf
  ciphertexts via `linDecrypt`, reconstructs `k₀`, opens `(secret, opening)`, verifies the
  commitment, and emits a minimal publicly verifiable `DisclosureProof`.
- `verifyDisclosure`: publicly checks a `DisclosureProof` against `ServerBlob` and `resolveStmt`.
-/

@[expose] public section

namespace VeriDisclose

/-- An encrypted leaf entry stored inside a `ServerBlob`. -/
structure EncryptedLeaf (G₂ F : Type) where
  /-- Signed event literal whose linear pairing witness unlocks this leaf share. -/
  lit : SignedLit
  /-- Multi-term Linear Pairing Witness Encryption ciphertext encrypting the scalar share. -/
  ct : LinearLeafCiphertext G₂ F
  deriving DecidableEq, Repr, Inhabited

/-- Public blob stored on the untrusted storage server. -/
structure ServerBlob (Comm G₂ F PayloadCt : Type) where
  /-- User-defined disclosure policy. -/
  policy : Policy
  /-- Binding commitment `Com(secret; opening)` to the deposited secret. -/
  commitment : Comm
  /-- Encrypted leaf shares ordered along `policy.toNNF.leafLiterals`. -/
  encryptedLeaves : List (EncryptedLeaf G₂ F)
  /-- Authenticated/symmetric ciphertext encrypting `(secret, opening)` under `kdf(k₀)`. -/
  payloadCt : PayloadCt
  deriving DecidableEq, Repr, Inhabited

/-- Leaf witness / attestation bundling a `SignedLit` with its `G₁` proof vector `witness`
(`[σ]` for BLS signatures, time beacons, Regime C SNARK bridges, and positive KZG openings;
`[π₁, π₂]` for Bézout KZG disequality openings). -/
structure SignedAttestation (G₁ : Type) where
  /-- Satisfied literal `(atom, expected)`. -/
  lit : SignedLit
  /-- Linear pairing witness vector `π ∈ G₁ᵐ`. -/
  witness : List G₁
  deriving DecidableEq, Repr, Inhabited

namespace SignedAttestation

/-- Construct a 1-element `SignedAttestation` from a BLS signature `σ ∈ G₁`. -/
def ofBls {G₁ : Type} (lit : SignedLit) (σ : G₁) : SignedAttestation G₁ :=
  { lit := lit, witness := [σ] }

end SignedAttestation

/-- Publicly verifiable certificate proving lawful disclosure of `secret` from a `ServerBlob`. -/
structure DisclosureProof (Secret Opening G₁ : Type) where
  /-- Disclosed secret payload. -/
  secret : Secret
  /-- Commitment opening randomness proving `secret` matches `blob.commitment`. -/
  opening : Opening
  /-- Verified leaf witnesses/attestations witnessing satisfaction of `blob.policy`. -/
  attestations : List (SignedAttestation G₁)
  deriving DecidableEq, Repr, Inhabited

/-- Bundle of deterministic cryptographic primitives parameterizing `depositM`, `disclose`,
and `verifyDisclosure`. -/
structure DisclosureSuite (F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt : Type)
    [Field F]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup GT] [Module F GT] where
  /-- Underlying asymmetric bilinear group. -/
  bp : BilinearPairing F G₁ G₂ GT
  /-- Random-oracle / hash-to-curve map `H₁ : SignedLit → G₁`. -/
  hashToG₁ : SignedLit → G₁
  /-- Random-oracle / hash-to-field map `H₂ : GT → F`. -/
  hashGTToF : GT → F
  /-- Key derivation map `H_kdf : F → SymKey` from root field scalar to symmetric key. -/
  kdf : F → SymKey
  /-- Deterministic commitment computation `Com(secret; opening) → Comm`. -/
  commitDet : Secret → Opening → Comm
  /-- Deterministic payload encryption `Enc(K, (secret, opening)) → PayloadCt`. -/
  symEncryptDet : SymKey → (Secret × Opening) → PayloadCt
  /-- Deterministic payload decryption `Dec(K, ct) → Option (Secret × Opening)`. -/
  symDecrypt : SymKey → PayloadCt → Option (Secret × Opening)

namespace BlobProtocol

section Protocol

variable {F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt : Type}
  [Field F] [DecidableEq F] [DecidableEq GT] [DecidableEq Comm]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

/-- Lift an oracle public-key directory `lookupOraclePk` into a 1-element BLS `resolveStmt`. -/
def blsStmtResolver
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (lookupOraclePk : OracleId → Option G₂) (lit : SignedLit) :
    Option (LinearPairingStmt G₂ GT) :=
  (lookupOraclePk lit.atom.oracleId).map fun pk ↦
    suite.bp.blsLinearStmt suite.hashToG₁ pk lit

/-- Encrypt a flat list of `(SignedLit, F)` leaf shares in monad `m` under `resolveStmt`. -/
def encryptLeavesM {m : Type → Type*} [Monad m] (sampleScalar : m F)
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (resolveStmt : SignedLit → Option (LinearPairingStmt G₂ GT)) :
    List (SignedLit × F) → m (Option (List (EncryptedLeaf G₂ F)))
  | [] => pure (some [])
  | (lit, s) :: rest => do
      match resolveStmt lit with
      | none => pure none
      | some stmt =>
          let ct ← BonehFranklin.linEncryptM sampleScalar suite.bp suite.hashGTToF stmt s
          let tail? ← encryptLeavesM sampleScalar suite resolveStmt rest
          pure (tail?.map (fun tail ↦ { lit := lit, ct := ct } :: tail))

/-- Client-side deposit algorithm: samples commitment opening `opening`, root field secret `k₀`,
secret-shares `k₀` across `policy.toNNF`, witness-encrypts each leaf share under `resolveStmt`,
and encrypts `(secret, opening)` under `suite.kdf k₀`. -/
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

/-- Filter candidate witnesses/attestations down to those passing `verifyLinearWitness`. -/
def verifiedAttestations
    (suite : DisclosureSuite F G₁ G₂ GT Secret Opening Comm SymKey PayloadCt)
    (resolveStmt : SignedLit → Option (LinearPairingStmt G₂ GT))
    (atts : List (SignedAttestation G₁)) : List (SignedAttestation G₁) :=
  atts.filter fun a ↦
    match resolveStmt a.lit with
    | none => false
    | some stmt => suite.bp.verifyLinearWitness stmt a.witness

/-- Look up a verified witness vector `π : List G₁` matching `lit`. -/
def findWitnessFor (atts : List (SignedAttestation G₁)) (lit : SignedLit) : Option (List G₁) :=
  (atts.find? (fun a ↦ a.lit == lit)).map SignedAttestation.witness

/-- Deterministic disclosure algorithm: verifies linear pairing witnesses (BLS signatures, time
beacons, Regime C SNARK attestations, and Regime A KZG openings), enforces literal consistency and
`Policy.eval3 == .true`, decrypts available leaf shares via `linDecrypt`, interpolates `k₀`,
decrypts `(secret, opening)`, checks the commitment, and emits a minimal `DisclosureProof`. -/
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

/-- Public third-party verification of a `DisclosureProof` against `blob` and `resolveStmt`:
checks (1) policy well-formedness, (2) every included witness passes `verifyLinearWitness`,
(3) literals are consistent, (4) `blob.policy.eval3 == .true`, and (5) `opening` validly opens
`blob.commitment` to `proof.secret`. -/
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

end Protocol

end BlobProtocol

end VeriDisclose
