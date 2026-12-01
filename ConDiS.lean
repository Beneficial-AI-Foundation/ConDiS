/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ConDiS.Policy.Syntax
public import ConDiS.Policy.Semantics
public import ConDiS.Policy.ShareTree
public import ConDiS.Policy.Proofs
public import ConDiS.SecretSharing.Scheme
public import ConDiS.SecretSharing.Correctness
public import ConDiS.SecretSharing.Privacy
public import ConDiS.Crypto.BilinearGroup
public import ConDiS.Crypto.BonehFranklin
public import ConDiS.Crypto.BlobProtocol
public import ConDiS.Crypto.WitnessEncryption
public import ConDiS.Crypto.Security
public import ConDiS.Crypto.SamplerProofs
public import ConDiS.Exec.Sha256
public import ConDiS.Exec.Backend
public import ConDiS.Wire.Codec
public import ConDiS.Wire.Proofs
public import ConDiS.UI.Model
public import ConDiS.UI.Update
public import ConDiS.UI.Style
public import ConDiS.UI.RenderSVG
public import ConDiS.UI.Proofs
public import ConDiS.Server.HttpMain
public import ConDiS.EndToEnd

/-!
# ConDiS

ConDiS stands for conditional disclosure of secrets. `BlobProtocol` shares a scalar along a
policy, encrypts each leaf share under the pairing statement of its literal, and encrypts the
secret under a key derived from the scalar. In this model, evidence that satisfies the policy
recovers the secret.

Theorems about code the program runs: policy logic (`ConDiS.Policy.Proofs`), the editor and
its layout (`ConDiS.UI.Proofs`), and the scalar filter of `ConDiS.Exec.Backend`
(`ConDiS.Crypto.SamplerProofs`). The frame codec has round-trip theorems (`ConDiS.Wire.Proofs`);
the program calls only its blob encoder, to report a size. Theorems about a mathematical model
(an abstract pairing, with the hashes, the commitment and the cipher as parameters): secret
sharing (`ConDiS.SecretSharing`), deposit and disclosure, and a bound in an idealised secrecy
game (`ConDiS.Crypto.Security`). `ConDiS.EndToEnd` states the latter for the policy on the
editor's canvas. Apart from the scalar filter, `ConDiS.Exec.Backend`, the cryptography the
program runs, has no theorems, and no theorem relates it to the model.
-/
