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

A depositor seals a secret under a policy of signed events, time conditions, and witness
statements. The disclosure protocol shares a field element according to the policy and encrypts
each leaf share for its witness. Satisfying evidence lets a recipient reconstruct the element
and open the committed secret.

For every sequence of Studio editor actions, the root status computed for the visual policy
agrees with three-valued policy evaluation. The disclosure theorems connect this evaluation to
recovery and public verification for `BlobProtocol`. The confidentiality theorem bounds the
distinguishing distance in the selective game with simulated leaves.

The executable backend supplies the Studio's concrete deposit, disclosure, and verification
operations. The wire-frame codecs round-trip its blobs and disclosure proofs.
-/
