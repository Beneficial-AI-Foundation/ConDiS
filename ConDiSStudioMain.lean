/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import ConDiS.Server.HttpMain
import ConDiS.Server.Recording

/-- `condis-studio record [--out DIR] [--repo URL] [--build NAME]`: write the recorded demo as
static files (see `ConDiS.Server.recordSite`). `DIR` is `_site` unless given; `URL` is the
repository the demo's page links to (the Beneficial AI Foundation one unless given) and must
start with `https://`; `NAME` names the commit the demo was made from and is left out of the
page when not given. An argument that is not one of these, or a `URL` that does not start with
`https://`, is an error: a message is printed and nothing is recorded. The summary printed at
the end gives the total size of the saved pages in characters. -/
def runRecord (args : List String) : IO UInt32 := do
  let rec options :
      List String → String × String × String → Except String (String × String × String)
    | [], acc => .ok acc
    | "--out" :: dir :: rest, (_, repo, build) => options rest (dir, repo, build)
    | "--repo" :: url :: rest, (out, _, build) => options rest (out, url, build)
    | "--build" :: name :: rest, (out, repo, _) => options rest (out, repo, name)
    | arg :: _, _ =>
        .error s!"{arg}: not an option of `condis-studio record`, or its value is missing"
  match options args ("_site", "https://github.com/Beneficial-AI-Foundation/ConDiS", "") with
  | .error msg =>
      IO.eprintln s!"condis-studio: {msg}"
      IO.eprintln "usage: condis-studio record [--out DIR] [--repo URL] [--build NAME]"
      return 1
  | .ok (out, repo, build) =>
      if !repo.startsWith "https://" then
        IO.eprintln s!"condis-studio: --repo {repo}: the URL must start with https://"
        return 1
      let stats ← ConDiS.Server.recordSite out repo build
      IO.println <| s!"recorded {stats.states} states, {stats.pages} pages " ++
        s!"({stats.pageChars} characters), {stats.edges} requests, in {out}"
      return 0

/-- Entry point of `condis-studio`. `condis-studio record …` writes the recorded demo
(`runRecord`). Any other arguments start the web server on `127.0.0.1`: on port `N` if the
arguments begin with `--port N` and `N` is a number, on port `8080` otherwise. A number above
`65535` is not a port: a message is printed and the server is not started. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | "record" :: rest => runRecord rest
  | _ =>
      let port : Nat :=
        match args with
        | "--port" :: pStr :: _ => pStr.toNat?.getD 8080
        | _ => 8080
      if port > 65535 then
        IO.eprintln s!"condis-studio: --port {port}: a port is at most 65535"
        return 1
      ConDiS.Server.runStudioServer port.toUInt16
      return 0
