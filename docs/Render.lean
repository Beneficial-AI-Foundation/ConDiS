import ConDiSDocs.Contents
import VersoBlueprint.PreviewManifest

open Verso.Genre Manual

/-- Render the ConDiS manual with Blueprint's checked declaration links and dependency previews. -/
def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc ConDiSDocs.Contents) args (extensionImpls := by exact extension_impls%)
    (config := {
      htmlDepth := 3
      extraJs := [include_str "manual.js"]
      extraCss := [include_str "manual.css"]
    })
