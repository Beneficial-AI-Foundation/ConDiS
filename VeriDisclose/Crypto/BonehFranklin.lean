/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VeriDisclose.Crypto.BilinearGroup

/-!
# Boneh–Franklin IBE and Multi-Term Linear Pairing Witness Encryption

Provides both:
1. **Boneh–Franklin `BasicIdent` Leaf Encryption** (`bfEncryptDet`, `bfDecrypt`) for 1-element
   BLS identity signatures `e(σ, g₂) = e(H₁(lit), pk)`.
2. **Multi-Term Linear Pairing Witness Encryption** (`LinearPairingStmt`, `linEncryptDet`,
   `linDecrypt`, `verifyLinearWitness`), following Garg et al. (ePrint 2025/1364):
   any mathematical statement with public verification bases `[Q₁, …, Qₘ] ∈ G₂ᵐ` and target
   `T ∈ GT` checked via the linear pairing equation `∑ᵢ e(πᵢ, Qᵢ) = T` directly masks a scalar
   share via `Uᵢ = r • Qᵢ` and `V = share + H₂(r • T)`, so *any* witness `π ∈ G₁ᵐ` satisfying
   `∑ᵢ e(πᵢ, Qᵢ) = T` recovers `share` via `∑ᵢ e(πᵢ, Uᵢ) = r • T` — with **zero signers**
   when `(Qᵢ, T)` is derived from a public commitment/SRS (Regime A), and specializing to
   Boneh–Franklin when `bases = [g₂], T = e(H₁(lit), pk)` (Signers, Time, and Regime C).
-/

@[expose] public section

namespace VeriDisclose

/-- Ciphertext for a single Boneh–Franklin IBE encrypted scalar share `(U, V) ∈ G₂ × F`. -/
structure LeafCiphertext (G₂ F : Type) where
  /-- Ephemeral group element `U = r • g₂ ∈ G₂`. -/
  ephemeral : G₂
  /-- Masked scalar share `V = share + H₂(r • pair (H₁ lit) pk) ∈ F`. -/
  maskedShare : F
  deriving DecidableEq, Repr, Inhabited

/-- Public verification instance for Multi-Term Linear Pairing Witness Encryption:
a witness `π = [π₁, …, πₘ] ∈ G₁ᵐ` is valid iff `π.length = bases.length` and
`∑ᵢ pair πᵢ bases[i] = target`. -/
structure LinearPairingStmt (G₂ GT : Type) where
  /-- Public `G₂` verification basis elements `[Q₁, …, Qₘ]`. -/
  bases : List G₂
  /-- Public target pairing value `T ∈ GT`. -/
  target : GT
  deriving DecidableEq, Repr, Inhabited

/-- Ciphertext for a Linear Pairing Witness-Encrypted scalar share `([U₁, …, Uₘ], V)`. -/
structure LinearLeafCiphertext (G₂ F : Type) where
  /-- Ephemeral basis multiples `Uᵢ = r • Qᵢ ∈ G₂`. -/
  ephemerals : List G₂
  /-- Masked scalar share `V = share + H₂(r • target) ∈ F`. -/
  maskedShare : F
  deriving DecidableEq, Repr, Inhabited

namespace BilinearPairing

section MultiPairing

variable {F G₁ G₂ GT : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

/-- Sum of pairwise bilinear pairings `∑ᵢ bp.pair Ps[i] Qs[i]` in `GT`. -/
def multiPair (bp : BilinearPairing F G₁ G₂ GT) : List G₁ → List G₂ → GT
  | [], _ => 0
  | _, [] => 0
  | P :: Ps, Q :: Qs => bp.pair P Q + bp.multiPair Ps Qs

/-- Linearity of `multiPair` under scalar multiplication of every `G₂` basis by `r : F`. -/
theorem multiPair_map_smul_right (bp : BilinearPairing F G₁ G₂ GT) (r : F) :
    ∀ (Ps : List G₁) (Qs : List G₂),
      bp.multiPair Ps (Qs.map (fun Q ↦ r • Q)) = r • bp.multiPair Ps Qs
  | [], _ => by simp [multiPair]
  | _ :: _, [] => by simp [multiPair]
  | P :: Ps, Q :: Qs => by
      simp only [List.map_cons, multiPair, bp.pair_smul_right,
        multiPair_map_smul_right bp r Ps Qs, smul_add]

/-- Check whether `π : List G₁` satisfies the linear pairing equation `stmt`. -/
def verifyLinearWitness [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (stmt : LinearPairingStmt G₂ GT) (π : List G₁) : Bool :=
  (π.length == stmt.bases.length) && decide (bp.multiPair π stmt.bases = stmt.target)

/-- Canonical 1-element `LinearPairingStmt` corresponding to BLS verification under `pk : G₂`. -/
def blsLinearStmt {Lit : Type} (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : Lit → G₁) (pk : G₂) (lit : Lit) : LinearPairingStmt G₂ GT :=
  { bases := [bp.g₂], target := bp.pair (hashToG₁ lit) pk }

/-- `blsVerify` coincides with `verifyLinearWitness` on `[σ]` and `blsLinearStmt`. -/
theorem verifyLinearWitness_blsLinearStmt [DecidableEq GT] {Lit : Type}
    (bp : BilinearPairing F G₁ G₂ GT) (hashToG₁ : Lit → G₁)
    (pk : G₂) (lit : Lit) (σ : G₁) :
    bp.verifyLinearWitness (bp.blsLinearStmt hashToG₁ pk lit) [σ] =
      bp.blsVerify hashToG₁ pk lit σ := by
  simp [verifyLinearWitness, blsLinearStmt, multiPair, blsVerify]

end MultiPairing

end BilinearPairing

namespace BonehFranklin

section Operations

variable {F G₁ G₂ GT : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]

/-- Deterministic Boneh–Franklin leaf share encryption with explicit randomness `r : F`. -/
def bfEncryptDet (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : SignedLit → G₁) (hashGTToF : GT → F)
    (oraclePk : G₂) (lit : SignedLit) (share : F) (r : F) : LeafCiphertext G₂ F :=
  let gid := bp.pair (hashToG₁ lit) oraclePk
  { ephemeral := r • bp.g₂
    maskedShare := share + hashGTToF (r • gid) }

/-- Monadic Boneh–Franklin leaf share encryption sampling ephemeral coin `r` from `sample`. -/
def bfEncryptM {m : Type → Type*} [Monad m] (sample : m F)
    (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : SignedLit → G₁) (hashGTToF : GT → F)
    (oraclePk : G₂) (lit : SignedLit) (share : F) : m (LeafCiphertext G₂ F) := do
  let r ← sample
  pure (bfEncryptDet bp hashToG₁ hashGTToF oraclePk lit share r)

/-- Deterministic Boneh–Franklin leaf share decryption using BLS oracle signature `σ ∈ G₁`. -/
def bfDecrypt (bp : BilinearPairing F G₁ G₂ GT) (hashGTToF : GT → F)
    (σ : G₁) (ct : LeafCiphertext G₂ F) : F :=
  ct.maskedShare - hashGTToF (bp.pair σ ct.ephemeral)

/-- Bilinear cancellation identity: pairing an honest BLS signature `sk • H₁(lit)` with `r • g₂`
equals `r • pair (H₁ lit) (sk • g₂)`. -/
theorem pair_blsSign_ephemeral (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : SignedLit → G₁) (sk r : F) (lit : SignedLit) :
    bp.pair (BilinearPairing.blsSign hashToG₁ sk lit) (r • bp.g₂) =
      r • bp.pair (hashToG₁ lit) (bp.blsPubKey sk) := by
  unfold BilinearPairing.blsSign BilinearPairing.blsPubKey
  rw [bp.pair_smul, bp.pair_smul_right, smul_smul, mul_comm]

/-- Correctness of Boneh–Franklin leaf encryption: decrypting `bfEncryptDet` with an honest
BLS signature recovers `share` for all `sk`, `r`, `lit`, and `share`. -/
theorem bfDecrypt_bfEncryptDet (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : SignedLit → G₁) (hashGTToF : GT → F)
    (sk r : F) (lit : SignedLit) (share : F) :
    bfDecrypt bp hashGTToF (BilinearPairing.blsSign hashToG₁ sk lit)
      (bfEncryptDet bp hashToG₁ hashGTToF (bp.blsPubKey sk) lit share r) = share := by
  unfold bfDecrypt bfEncryptDet
  dsimp only
  rw [pair_blsSign_ephemeral, add_sub_cancel_right]

/-- Soundness-driven Boneh–Franklin decryption: *any* `σ` passing `blsVerify` decrypts
`bfEncryptDet` to `share`. -/
theorem bfDecrypt_of_blsVerify [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashToG₁ : SignedLit → G₁) (hashGTToF : GT → F)
    (pk : G₂) (lit : SignedLit) (σ : G₁) (share r : F)
    (hver : bp.blsVerify hashToG₁ pk lit σ = true) :
    bfDecrypt bp hashGTToF σ (bfEncryptDet bp hashToG₁ hashGTToF pk lit share r) = share := by
  have hp : bp.pair σ bp.g₂ = bp.pair (hashToG₁ lit) pk := of_decide_eq_true hver
  unfold bfDecrypt bfEncryptDet
  dsimp only
  rw [bp.pair_smul_right, hp, add_sub_cancel_right]

/-! ### Multi-Term Linear Pairing Witness Encryption (`linEncryptDet` / `linDecrypt`) -/

/-- Deterministic Linear Pairing Witness Encryption of scalar `share : F` under public statement
`stmt` with ephemeral randomness `r : F`. -/
def linEncryptDet (_bp : BilinearPairing F G₁ G₂ GT) (hashGTToF : GT → F)
    (stmt : LinearPairingStmt G₂ GT) (share : F) (r : F) : LinearLeafCiphertext G₂ F :=
  { ephemerals := stmt.bases.map (fun Q ↦ r • Q)
    maskedShare := share + hashGTToF (r • stmt.target) }

/-- Monadic Linear Pairing Witness Encryption sampling ephemeral scalar `r` from `sample`. -/
def linEncryptM {m : Type → Type*} [Monad m] (sample : m F)
    (bp : BilinearPairing F G₁ G₂ GT) (hashGTToF : GT → F)
    (stmt : LinearPairingStmt G₂ GT) (share : F) : m (LinearLeafCiphertext G₂ F) := do
  let r ← sample
  pure (linEncryptDet bp hashGTToF stmt share r)

/-- Deterministic Linear Pairing Witness Decryption using witness vector `π : List G₁`. -/
def linDecrypt (bp : BilinearPairing F G₁ G₂ GT) (hashGTToF : GT → F)
    (π : List G₁) (ct : LinearLeafCiphertext G₂ F) : F :=
  ct.maskedShare - hashGTToF (bp.multiPair π ct.ephemerals)

/-- **Master Linear Pairing Witness Encryption Correctness**:
*Any* witness vector `π : List G₁` satisfying `bp.verifyLinearWitness stmt π = true`
deterministically decrypts `linEncryptDet bp hashGTToF stmt share r` to `share` — whether `stmt`
comes from a BLS public key (Signers, Time, Regime C SNARK bridge) or a signer-free KZG / linear
argument statement (Regime A). -/
theorem linDecrypt_of_verify [DecidableEq GT] (bp : BilinearPairing F G₁ G₂ GT)
    (hashGTToF : GT → F) (stmt : LinearPairingStmt G₂ GT) (π : List G₁)
    (share r : F) (hver : bp.verifyLinearWitness stmt π = true) :
    linDecrypt bp hashGTToF π (linEncryptDet bp hashGTToF stmt share r) = share := by
  simp only [BilinearPairing.verifyLinearWitness, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hver
  unfold linDecrypt linEncryptDet
  dsimp only
  rw [bp.multiPair_map_smul_right, hver.2, add_sub_cancel_right]

end Operations

end BonehFranklin

end VeriDisclose
