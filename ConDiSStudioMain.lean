/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import ConDiS.Server.HttpMain

/-- CLI entry point launching the ConDiS Visual Policy Studio (`--port N`, default `8080`). -/
def main (args : List String) : IO Unit := do
  let port : UInt16 :=
    match args with
    | "--port" :: pStr :: _ =>
        match pStr.toNat? with
        | some p => p.toUInt16
        | none => 8080
    | _ => 8080
  ConDiS.Server.runStudioServer port
