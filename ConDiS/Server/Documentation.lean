/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Http

/-! # Serving the rendered manual under the app's `/docs/` route -/

@[expose] public section

namespace ConDiS.Server

open Std Async Http

/-- Folder that holds the rendered manual: the value of the environment variable `CONDIS_DOCS`
if it is set and not empty, otherwise `.lake/build/docs/html-multi` under the working directory,
where `scripts/docs-studio.sh` writes it. The variable lets a copy of the program that was not
built on the spot, such as a downloaded one, serve a manual unpacked next to it. -/
def documentationRoot : IO System.FilePath := do
  match ← IO.getEnv "CONDIS_DOCS" with
  | some dir => if dir.isEmpty then pure ".lake/build/docs/html-multi" else pure dir
  | none => pure ".lake/build/docs/html-multi"

/-- Media type of an asset emitted by the Verso renderer. -/
def docsContentType (path : System.FilePath) : String :=
  match path.extension.getD "" with
  | "html" => "text/html; charset=utf-8"
  | "css" => "text/css; charset=utf-8"
  | "js" | "mjs" => "text/javascript; charset=utf-8"
  | "json" | "map" => "application/json"
  | "svg" => "image/svg+xml"
  | "png" => "image/png"
  | "ico" => "image/x-icon"
  | "woff" => "font/woff"
  | "woff2" => "font/woff2"
  | "ttf" => "font/ttf"
  | _ => "application/octet-stream"

/-- Serve generated pages and assets from the manual's HTML directory. Directory URLs end in
a slash so the browser resolves Verso's relative links from the corresponding chapter. -/
def serveDocumentation (root : System.FilePath) (uri : String) :
    Async (Response Body.Full) := do
  let path := (uri.splitOn "?").headD uri
  let query := (uri.drop path.length).toString
  let missing := Response.notFound.text "Documentation page not found."
  let redirect := fun (url : String) =>
    (Response.ok.status .permanentRedirect |>.header! "Location" (url ++ query)).text ""
  if path == "/docs" then return ← redirect "/docs/"
  let some suffix := path.dropPrefix? "/docs/" | return ← missing
  let segments := suffix.toString.splitOn "/"
  unless segments.all (fun s => s != "." && s != ".." &&
      s.toList.all (fun c => c.isAlphanum || "-._~@".toList.contains c)) do
    return ← missing
  unless ← root.isDir do
    return ← Response.notFound.text <|
      "The manual is not built here. Run scripts/docs-studio.sh --render-only, " ++
      "or set CONDIS_DOCS to the folder that holds it."
  let dir ← IO.FS.realPath root
  let target := segments.foldl (fun p s => if s.isEmpty then p else p / s) dir
  let isDir ← target.isDir
  if isDir && !path.endsWith "/" then return ← redirect (path ++ "/")
  let file := if isDir then target / "index.html" else target
  unless ← file.pathExists do return ← missing
  let resolved ← IO.FS.realPath file
  unless dir.components.isPrefixOf resolved.components do return ← missing
  (Response.ok.header! "Content-Type" (docsContentType resolved)).fromBytes
    (← IO.FS.readBinFile resolved)

end ConDiS.Server
