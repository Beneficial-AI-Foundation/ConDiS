/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VeriDisclose.Policy.Syntax
public import VeriDisclose.Policy.Semantics
public import VeriDisclose.Policy.ShareTree
public import VeriDisclose.Policy.Proofs
public import VeriDisclose.SecretSharing.Scheme
public import VeriDisclose.SecretSharing.Correctness
public import VeriDisclose.SecretSharing.Privacy
public import VeriDisclose.Crypto.BilinearGroup
public import VeriDisclose.Crypto.BonehFranklin
public import VeriDisclose.Crypto.BlobProtocol
public import VeriDisclose.Crypto.WitnessEncryption
public import VeriDisclose.Crypto.Security
public import VeriDisclose.Crypto.SamplerProofs
public import VeriDisclose.Exec.Sha256
public import VeriDisclose.Exec.Backend
public import VeriDisclose.Wire.Codec
public import VeriDisclose.Wire.Proofs
public import VeriDisclose.UI.Model
public import VeriDisclose.UI.Update
public import VeriDisclose.UI.Style
public import VeriDisclose.UI.RenderSVG
public import VeriDisclose.UI.Proofs
public import VeriDisclose.Server.HttpMain
public import VeriDisclose.EndToEnd

/-!
# VeriDisclose

End-to-end verified conditional secret disclosure combining BLS oracle Boneh–Franklin IBE,
tree-based linear secret sharing over finite fields, hash-based commitments, `VCVio`
security reductions, and a Lean-verified MVU/SVG visual policy studio over `Std.Http`.
-/
