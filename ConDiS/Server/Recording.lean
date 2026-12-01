/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Std.Data.HashMap
public import ConDiS.Server.HttpMain

/-!
# A recorded demo, as static files

`recordSite` writes a small copy of the app that needs no server, for a static host. It starts
one world, applies requests to it with `applyClientRequestIO`, the function the server applies
them with, and saves the page that `renderStudioInner` gives after each one. The result is a
graph: every state is a saved page plus a table from requests to the next state. In the browser
a small script (`playbackJs`) answers the page's own requests from that table.

The recording differs from a running server in four ways:

* The clock is not run. Before every request, the server gives the world clock the real seconds
  that passed since it was last brought up to date (`StudioHandler.catchUp`). Here the clock
  moves only by the one recorded clock move, so a saved page that shows the clock shows the time
  the recording started, or that time plus `recordedWait`.
* Some requests are not applied; the state they lead to is taken from what is already recorded:
  a request for the page that is already shown (the state stays); a starter policy chosen from a
  state other than the first (it leads where it led from the first state); a request that would
  start a fresh world (it leads back into the first world, see `recordSite`); and, once the
  secret is locked, a request whose resulting state is already recorded (`RecState.keyAfter`).
  The server drops the notice of the previous action on every such request. Here the page shown
  is the one saved when that state was first recorded, with the notice it had then.
* While nothing is locked, the example secret is kept in the two fields of `Lock Secret`
  (`withExampleSecret`), because typed text is not recorded.
* When the secret is locked, its policy panel on the `Ledger` is opened (`RecState.apply`).

The demo follows one example, the starter policy `examplePolicyId`:

* on `Lock Secret`: opening any starter policy; in the example policy, the choices in
  `exampleChoices`, in any order; and locking one prepared secret (`exampleSecretName`,
  `exampleSecretValue`);
* on the `Ledger`, once that secret is locked: the signatures it waits on, in any order, and
  moving the clock forward once by `recordedWait`.

Anything else (other choices, typing, editing a policy, a second secret) is not in the table.
The page then stays as it is and says so. Each state also carries a line saying what to do next
(`hint`).

All states descend from one world, so a key or a blob looks the same on every page.
-/

@[expose] public section

namespace ConDiS.Server

open Std
open ConDiS.Exec
open ConDiS.UI
open Lean (Json)

/-! ## Requests -/

/-- A request as the page sends it: a JSON object with a `kind`. -/
abbrev Request := List (String × Json)

/-- The `kind` of a request (`""` if it has none). -/
def Request.kind (r : Request) : String :=
  match r.lookup "kind" with
  | some (.str k) => k
  | _ => ""

/-- A string field of a request (`""` if absent). -/
def Request.str (r : Request) (key : String) : String :=
  match r.lookup key with
  | some (.str v) => v
  | _ => ""

/-- A numeric field of a request (`0` if absent or not a natural number). -/
def Request.nat (r : Request) (key : String) : Nat :=
  match r.lookup key with
  | some (.num n) => if n.exponent == 0 then n.mantissa.toNat else 0
  | _ => 0

/-- The request as the JSON text that `applyClientRequestIO` reads. -/
def Request.toJsonText (r : Request) : String :=
  (Json.mkObj r).compress

/-- A request with the given `kind` and fields. -/
def mkRequest (kind : String) (fields : List (String × Json)) : Request :=
  ("kind", .str kind) :: fields

/-- Undo the HTML escaping of the characters that can occur inside an `onclick` attribute. -/
def unescapeAttr (s : String) : String :=
  ((((s.replace "&#39;" "'").replace "&quot;" "\"").replace "&lt;" "<").replace "&gt;" ">").replace
    "&amp;" "&"

/-- The value of a hexadecimal digit; `none` for any other character. -/
def hexDigitValue? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Read one single-quoted JavaScript string, the opening quote already consumed: the text, and
what follows the closing quote. Of JavaScript's escapes, only those that `escapeJsSingle` writes
are read as JavaScript reads them: a backslash, `x` and two hexadecimal digits stand for the
character with that code (`escapeJsSingle` writes `<` and `>` so). Any other backslash stands
for the character after it (so for a quote or a backslash). -/
def takeQuoted : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '\\' :: 'x' :: digits@(h :: l :: rest), acc =>
      match hexDigitValue? h, hexDigitValue? l with
      | some hi, some lo => takeQuoted rest (Char.ofNat (16 * hi + lo) :: acc)
      | _, _ => takeQuoted digits ('x' :: acc)
  | '\\' :: c :: rest, acc => takeQuoted rest (c :: acc)
  | '\'' :: rest, acc => (acc.reverse, rest)
  | c :: rest, acc => takeQuoted rest (c :: acc)

/-- Read the fields of an object literal as the page writes it in `onclick`
(`kind:'x', steps:3600, expected:true`): names, then a single-quoted string, a natural number,
`true` or `false`. `none` if a value has another form. `fuel` bounds the number of fields. -/
def parseFields : Nat → List Char → Request → Option Request
  | 0, _, _ => none
  | fuel + 1, cs, acc =>
      let cs := cs.dropWhile fun c ↦ c == ' ' || c == ','
      if cs.isEmpty then some acc.reverse
      else
        let key := String.ofList (cs.takeWhile (· != ':'))
        let rest := ((cs.dropWhile (· != ':')).drop 1).dropWhile (· == ' ')
        match rest with
        | '\'' :: r =>
            let (text, after) := takeQuoted r []
            parseFields fuel after ((key, .str (String.ofList text)) :: acc)
        | _ =>
            let token := String.ofList (rest.takeWhile fun c ↦ c != ',' && c != ' ')
            let after := rest.dropWhile (· != ',')
            if token == "true" then parseFields fuel after ((key, .bool true) :: acc)
            else if token == "false" then parseFields fuel after ((key, .bool false) :: acc)
            else
              match token.toNat? with
              | some n => parseFields fuel after ((key, Lean.toJson n) :: acc)
              | none => none

/-- The requests written as object literals in the page's `sendAction({…})` calls, in the order
they appear, without repeats. A literal that `parseFields` does not read is left out (for
example `delta:-1`). A request that the page sends in another way is not found: one that the
page script builds from the page's fields (`submitSealSecret()`, a field's `onchange`). -/
def clickRequests (html : String) : List Request :=
  let chunks := (html.splitOn "sendAction({").drop 1
  let found := chunks.filterMap fun chunk ↦
    let literal := unescapeAttr ((chunk.splitOn "})").headD "")
    parseFields 32 literal.toList []
  found.foldl (fun acc r ↦ if acc.contains r then acc else acc ++ [r]) []

/-! ## The example -/

/-- Id of the starter policy that the demo follows: Escrow with Timeout, "two authorities sign,
or a waiting time passes". -/
def examplePolicyId : String := "escrow_timeout"

/-- The waiting time chosen in the example, in seconds (24 hours). Also the one clock move the
demo offers. -/
def recordedWait : Nat := 86400

/-- Paths, in the example policy, of the first signature, the second signature and the time
condition. -/
def exampleFirstSig : NodePath := [0, 0]

@[inherit_doc exampleFirstSig]
def exampleSecondSig : NodePath := [0, 1]

@[inherit_doc exampleFirstSig]
def exampleTime : NodePath := [1]

/-- The choices made in the example policy: authority `pk1` for the first signature, `pk2` for
the second, and `recordedWait` for the time condition. Their shapes are those the page script
sends (`onInstSigAuthChange`, `submitInstTimeOffset`). -/
def exampleChoices : List Request :=
  [mkRequest "instActiveSigAuth" [("path", .str "0.0"), ("oracleId", .str "pk1")],
    mkRequest "instActiveSigAuth" [("path", .str "0.1"), ("oracleId", .str "pk2")],
    mkRequest "instActiveTime" [("path", .str "1"), ("epoch", Lean.toJson recordedWait)]]

/-- Name of the one secret that can be locked in the demo. -/
def exampleSecretName : String := "Launch Code"

/-- Value of the one secret that can be locked in the demo. -/
def exampleSecretValue : String := "open-sesame-4821"

/-- The request that `Lock Secret` sends for the example secret (`submitSealSecret`). -/
def lockRequest : Request :=
  mkRequest "sealSecret"
    [("secretName", .str exampleSecretName), ("secret", .str exampleSecretValue)]

/-- Upper bound on the number of recorded states; `recordSite` stops with an error beyond it. -/
def maxRecordedStates : Nat := 500

/-! ## States -/

/-- A state of the demo: the world, and what happened since the secret was locked. -/
structure RecState where
  /-- The app's state. -/
  st : EditorState
  /-- Once the secret is locked: the key of the state it was locked from. -/
  base : String := ""
  /-- Once the secret is locked: the requests made on the `Ledger` since (signatures), each with
  the number of clock moves made before it. -/
  events : List (String × Nat) := []

instance : Inhabited RecState := ⟨{ st := initialEditorState }⟩

/-- Whether a secret is locked in this state. -/
def RecState.locked (r : RecState) : Bool := !r.st.ledger.isEmpty

/-- Whether every locked secret has opened. -/
def RecState.allOpen (r : RecState) : Bool := r.st.ledger.all (·.unlockedProof?.isSome)

/-- How many times the clock was moved forward by `recordedWait`. The demo moves the clock in no
other way, so this is the time since the world started, divided by `recordedWait`. -/
def RecState.clockMoves (r : RecState) : Nat :=
  (r.st.currentTime - r.st.startTime) / recordedWait

/-- Requests the demo follows from a state whose page is `html`, each with whether it starts a
fresh world.
- Nothing locked, `Lock Secret`: opening a starter policy, changing page and, in the example
  policy, `exampleChoices` and `lockRequest`.
- Nothing locked, `Ledger`: changing page, or a new world.
- Secret locked, `Ledger`: the signatures the page offers; moving the clock by `recordedWait`,
  once; changing page; a new world. Once the secret is open, only the last two.
- Secret locked, `Lock Secret`: changing page, or a starter policy in a fresh world. -/
def offered (r : RecState) (html : String) : List (Request × Bool) :=
  let st := r.st
  let clicks := clickRequests html
  let tabs := (clicks.filter (·.kind == "setTab")).map (·, false)
  let fresh := (clicks.filter (·.kind == "resetWorld")).map (·, true)
  let starters := clicks.filter (·.kind == "selectSavedPolicy")
  if !r.locked then
    if st.activeTab != 1 then tabs ++ fresh
    else
      let inExample :=
        if st.activePolicyId == examplePolicyId then exampleChoices ++ [lockRequest] else []
      (starters ++ inExample).map (·, false) ++ tabs
  else if st.activeTab != 2 then tabs ++ starters.map (·, true)
  else if r.allOpen then tabs ++ fresh
  else
    let events := clicks.filter fun c ↦
      c.kind == "triggerSigNow" ||
        (c.kind == "stepWorld" && c.nat "steps" == recordedWait && r.clockMoves == 0)
    events.map (·, false) ++ tabs ++ fresh

/-- What to do next in this state, in one line. Shown above the page. -/
def hint (r : RecState) : String :=
  let st := r.st
  let chosen := st.selectedFeedPaths.contains
  if r.locked then
    if st.activeTab != 2 then
      if r.allOpen then
        "The secret is open. Go to the Ledger to see its value, or choose a policy template to " ++
          "start again."
      else "Go to the Ledger."
    else if r.allOpen then
      "The secret is open: its value is shown on the Secrets Chain. Press New world to start " ++
        "again."
    else if !r.events.isEmpty then
      "Press Sign for the other authority. Or press +1 day: the waiting time alone also opens " ++
        "the secret."
    else
      "On the Signatures Chain, press Sign for both authorities. Or press +1 day: the waiting " ++
        "time alone also opens the secret."
  else if st.activeTab != 1 then "Go to Lock Secret."
  else if st.activePolicyId != examplePolicyId then
    "Under Policy Templates, choose Escrow with Timeout. The other policies can be opened and " ++
      "read here, but not filled in."
  else if !chosen exampleFirstSig then
    s!"In the first Signature box, choose {plainAuthorityOf st.oracles "pk1"}."
  else if !chosen exampleSecondSig then
    s!"In the second Signature box, choose {plainAuthorityOf st.oracles "pk2"}."
  else if !chosen exampleTime then "In the Time box, type 24 and keep hours."
  else "Press Lock Secret. The example secret is already filled in."

/-- Put the example secret in the two fields of `Lock Secret`, so that the page shows it and
`Lock Secret` sends it. Only while nothing is locked. -/
def withExampleSecret (st : EditorState) : EditorState :=
  if st.ledger.isEmpty then
    { st with secretNameDraft := exampleSecretName, secretDraft := exampleSecretValue }
  else st

/-- Text that sorts a list of texts, so that the order in which things were done does not show. -/
def sortedText (xs : List String) : String :=
  toString (xs.toArray.qsort (· < ·)).toList

/-- The events of a locked state after request `req` is made in it: the same if `req` changes
page, moves the clock, or was made before; otherwise with `req` added. -/
def RecState.eventsAfter (r : RecState) (req : Request) : List (String × Nat) :=
  let label := req.toJsonText
  if req.kind == "setTab" || req.kind == "stepWorld" || r.events.any (·.1 == label) then r.events
  else (label, r.clockMoves) :: r.events

/-- Key of a state in which the secret is locked, from what tells such states apart: where the
secret was locked from, which signatures were made and after how many clock moves, how often the
clock was moved, and the page shown. The order of two signatures is left out. -/
def lockedKey (base : String) (events : List (String × Nat)) (clockMoves tab : Nat) : String :=
  let evs := sortedText (events.map fun (e, n) ↦ s!"{e}@{n}")
  s!"L|{base}|{evs}|{clockMoves}|{tab}"

/-- What tells two states apart, without rendering their pages.

While nothing is locked: the fields of the app's state that the recorded requests can change
and that a page shows. The chosen paths are sorted, so that two orders of the same choices are
one state.

Once the secret is locked: `lockedKey`. Two orders of the same two signatures are therefore one
state, recorded with the order found first. Its page shows the world's last log lines in that
order, which can differ from the order a visitor clicked in. The notice is not in `lockedKey`
either: a locked state keeps the notice of the request that first led to it, and its page shows
that notice whichever recorded request leads there. For example, the `Ledger` page reached by
locking shows the notice of the locking again each time the visitor comes back to it from
`Lock Secret`; the server would show no notice then. -/
def RecState.key (r : RecState) : String :=
  let st := r.st
  if r.locked then lockedKey r.base r.events r.clockMoves st.activeTab
  else
    "|".intercalate
      [toString st.activeTab, st.activePolicyId, toString st.structureMode, reprStr st.canvas,
        sortedText (st.selectedFeedPaths.map fun p ↦ toString p),
        sortedText (st.editedValuePaths.map fun p ↦ toString p), st.notice,
        toString st.noticeIsError]

/-- Key of the state that request `req` leads to from a state in which the secret is locked. It
is known without making the request, so a request that leads to a known state costs nothing. -/
def RecState.keyAfter (r : RecState) (req : Request) : String :=
  let tab := if req.kind == "setTab" then req.nat "tab" else r.st.activeTab
  let moves := r.clockMoves + (if req.kind == "stepWorld" then 1 else 0)
  lockedKey r.base (r.eventsAfter req) moves tab

/-- Apply one request to a state of the demo with `applyClientRequestIO`, without the clock
catch-up that the server does first, and keep the demo's bookkeeping: the example secret stays
in its fields, and when the secret gets locked its policy panel on the `Ledger` is opened. -/
def RecState.apply (r : RecState) (req : Request) : IO RecState := do
  let next ← applyClientRequestIO r.st req.toJsonText
  if r.locked then
    return { r with st := next, events := r.eventsAfter req }
  else if next.ledger.isEmpty then
    return { st := withExampleSecret next }
  else
    return {
      st := { next with expandedBlobIds := next.ledger.map (·.blob.blobId) }
      base := r.key }

/-- The notice of a request that the server refused: `next` has an error notice and, that notice
apart, has the key of the state `cur` it was made in. `none` otherwise. Such a request is
recorded as a message on `cur`, not as a state of its own.

Once the secret is locked, a refused request is missed unless it is a page change, a clock
move, or a request made before: `RecState.apply` adds any other request to `events` before the
outcome is known, so the two keys differ and the result is `none`, and the refusal would be
recorded as a state of its own. The only such requests the demo makes are signatures (`offered`). The page draws `Sign`
only for a signature that is neither made nor declined, and `exampleGap` checks that two
signatures in a row open the example secret. -/
def refusalNotice (cur next : RecState) : Option String :=
  if next.st.noticeIsError &&
      ({ next with st := { next.st with
          notice := cur.st.notice, noticeIsError := cur.st.noticeIsError } }).key == cur.key then
    some next.st.notice
  else none

/-! ## Files -/

/-- File name of a saved page: a hash of its text and its length. -/
def pageName (html : String) : String :=
  s!"{hash html}-{html.length}"

/-- The script that plays the demo: it answers the page's requests to `/api/ui/action` from the
saved states. A request matches a recorded one when it has the recorded fields with the same
values (compared as text). A clock tick gets the current page back. A request that the server
refused keeps the current page and shows the server's notice. A request that is not recorded
keeps the current page and says so. The demo moves to the next state only once that state's file
and its page are both loaded; the line above the page then shows the new state's hint, and a
message still shown from an earlier step is hidden unless this step has one of its own.

A file is fetched once and kept. A file that cannot be had (the fetch fails, the answer's status
is not ok, or a state file does not parse) is forgotten, so the next request fetches it again.
When that happens on a request other than a clock tick, the page stays as it is (the answer is
the text of the page as the browser holds it) and a message of the demo says so; a clock tick
fails without a message.

Text fields are made read-only, because typed text is not recorded. -/
def playbackJs : String := r##"
(function () {
  var realFetch = window.fetch.bind(window);
  var MISS = 'Not in this demo: it follows one example. Do the step shown at the top of the page, or run ConDiS yourself for everything else.';
  var FRESH = 'The demo holds one locked secret at a time: this started a new world.';
  var LOST = 'A file of the demo could not be loaded, so nothing changed. ' +
    'Try again, or reload the page.';
  var states = {};
  var pages = {};
  var current = 0;
  // A file is fetched once and kept. One that could not be read is forgotten, so that the
  // next request fetches it again.
  function load(kept, key, url, read) {
    if (!kept[key]) {
      kept[key] = realFetch(url).then(function (r) {
        if (!r.ok) throw new Error(url + ' answered ' + r.status);
        return read(r);
      }).catch(function (err) {
        delete kept[key];
        throw err;
      });
    }
    return kept[key];
  }
  function getState(id) {
    return load(states, id, 's/' + id + '.json', function (r) { return r.json(); });
  }
  function getPage(name) {
    return load(pages, name, 'p/' + name + '.html', function (r) { return r.text(); });
  }
  function matches(recorded, sent) {
    for (var k in recorded) {
      if (!(k in sent) || String(recorded[k]) !== String(sent[k])) return false;
    }
    return true;
  }
  var timer = null;
  function say(text) {
    var el = document.getElementById('rec-say');
    if (!el) return;
    el.textContent = text;
    el.style.display = 'block';
    clearTimeout(timer);
    timer = setTimeout(function () { el.style.display = 'none'; }, 9000);
  }
  function hush() {
    var el = document.getElementById('rec-say');
    clearTimeout(timer);
    if (el) el.style.display = 'none';
  }
  function showHint(text) {
    var el = document.getElementById('rec-hint');
    if (el) el.textContent = text;
  }
  function answer(html) {
    return new Response(html, { status: 200, headers: { 'Content-Type': 'text/html' } });
  }
  // The page as the browser holds it now: the answer to a request that changes nothing.
  function stay() {
    var root = document.getElementById('studio-root');
    return answer(root ? root.innerHTML : '');
  }
  window.fetch = function (url, opts) {
    if (String(url).indexOf('/api/ui/action') < 0) return realFetch(url, opts);
    var sent = {};
    try { sent = JSON.parse(opts.body); } catch (e) {}
    return getState(current).then(function (state) {
      if (sent.kind === 'tickClock') return getPage(state.p).then(answer);
      var edge = null;
      for (var i = 0; i < state.e.length; i++) {
        if (matches(state.e[i][0], sent)) { edge = state.e[i]; break; }
      }
      if (!edge) { say(MISS); return getPage(state.p).then(answer); }
      // The next state and its page are loaded first; only then does the demo move on.
      return getState(edge[1]).then(function (next) {
        return getPage(next.p).then(function (html) {
          current = edge[1];
          if (edge[3]) say(edge[3]);
          else if (edge[2]) say(FRESH);
          else hush();
          showHint(next.h);
          return answer(html);
        });
      });
    }).catch(function (err) {
      // A tick fails as it would without a server: the page script shows nothing for it.
      if (sent.kind === 'tickClock') throw err;
      console.error('ConDiS demo:', err);
      say(LOST);
      return stay();
    });
  };
  function freeze() {
    var fields = document.querySelectorAll(
      '#studio-root input[type="text"], #studio-root input:not([type]), #studio-root textarea');
    for (var i = 0; i < fields.length; i++) fields[i].readOnly = true;
  }
  document.addEventListener('DOMContentLoaded', function () {
    var root = document.getElementById('studio-root');
    if (!root) return;
    freeze();
    new MutationObserver(freeze).observe(root, { childList: true, subtree: true });
  });
})();
"##

/-- The page of the demo: the app's page as `renderFullStudioPage` builds it, with a bar that
says what it is and what to do next (`firstHint` to begin with), a place for messages, and
`playbackJs` before the app's own script. `repoUrl` is the repository's page: `Run it yourself`
links to `#run-it-locally` on it, the README heading `Run it locally`. `build` names the commit
the demo was made from (`""` to leave it out). -/
def recordingPage (root : EditorState) (firstHint repoUrl build : String) : String :=
  let from_ := if build.isEmpty then "" else s!", made from commit {escapeHtml build}"
  s!"<!DOCTYPE html>
<html lang=\"en\" data-build=\"{studioAssetsTag}\">
<head>
  <meta charset=\"UTF-8\"/>
  <meta name=\"viewport\" content=\"width=device-width, initial-scale=1.0\"/>
  <title>ConDiS (recorded demo)</title>
  <link rel=\"preconnect\" href=\"https://fonts.googleapis.com\"/>
  <link href=\"https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700;800&family=JetBrains+Mono:wght@400;500;600;700&display=swap\" rel=\"stylesheet\"/>
  <style>{studioCss}</style>
</head>
<body>
  <div role=\"note\" style=\"padding:8px 16px;font-size:13px;line-height:1.5;text-align:center;color:var(--text-2);background:var(--surface-alt);border-bottom:1px solid var(--border);\">A recorded demo of ConDiS{from_}: the app's own pages for one example, saved in advance. <a href=\"{escapeHtml repoUrl}#run-it-locally\" style=\"color:var(--accent);font-weight:600;\">Run it yourself</a><br/><b style=\"color:var(--text);\">Next:</b> <span id=\"rec-hint\" style=\"color:var(--text);font-weight:600;\">{escapeHtml firstHint}</span></div>
  <div id=\"rec-say\" role=\"status\" style=\"display:none;position:fixed;left:50%;bottom:22px;transform:translateX(-50%);max-width:640px;z-index:900;padding:10px 14px;border-radius:10px;font-size:13px;font-weight:500;line-height:1.4;color:#ffffff;background:#1e1b4b;box-shadow:0 6px 18px rgba(15,23,42,0.25);\"></div>
  <div id=\"studio-root\" class=\"studio-shell\">
    {renderStudioInner root}
  </div>
  <script>{playbackJs}</script>
  <script>{studioClientJs}</script>
</body>
</html>"

/-- One recorded request: the request, the state it leads to, whether to tell the visitor that a
new world was started without being asked for, and the notice to show (`""` for none). -/
abbrev RecEdge := Request × Nat × Bool × String

/-- One recorded state as a JSON file: its page (`p`), its hint (`h`), and for each recorded
request (`e`) the request, the state it leads to, `1` if the visitor is to be told that a new
world was started without being asked for (else `0`), and the notice to show. An empty notice
is left out, and then a `0` before it too. -/
def stateFile (page hintText : String) (edges : Array RecEdge) : String :=
  let es := edges.map fun (req, target, fresh, notice) ↦
    let tail : Array Json :=
      if !notice.isEmpty then #[Lean.toJson (if fresh then 1 else 0 : Nat), .str notice]
      else if fresh then #[Lean.toJson (1 : Nat)]
      else #[]
    Json.arr (#[Json.mkObj req, Lean.toJson target] ++ tail)
  (Json.mkObj [("p", .str page), ("h", .str hintText), ("e", .arr es)]).compress

/-- Counts printed when a recording is done. -/
structure RecordingStats where
  /-- Recorded states. -/
  states : Nat := 0
  /-- Saved pages (several states can show the same page). -/
  pages : Nat := 0
  /-- Recorded requests. -/
  edges : Nat := 0
  /-- Total size of the saved pages, in characters. -/
  pageChars : Nat := 0

/-- Where a recorded request leads: a state already numbered, or the result of a request still
being computed (its place among this round's tasks). -/
inductive EdgeTarget where
  | known (id : Nat)
  | later (slot : Nat)

/-- The states that the recorded requests of kind `kind` lead to from state `i`. `edges` lists
each recorded request with the state it is made in. A request recorded with a notice (the
server refused it) is left out. -/
def targetsOf (edges : Array (Nat × RecEdge)) (i : Nat) (kind : String) : List Nat :=
  edges.toList.filterMap fun (from_, req, target, _, notice) ↦
    if from_ == i && req.kind == kind && notice.isEmpty then some target else none

/-- What keeps the example from being completed in the recorded states (`states`, with their
recorded requests `edges`), or `none` if nothing does. The example can be completed when:
- some recorded `sealSecret` request leads to a state in which a secret is locked; and
- from every such state, a state in which every locked secret is open is reached both by two
  recorded `triggerSigNow` requests in a row and by one recorded `stepWorld` request. -/
def exampleGap (states : Array RecState) (edges : Array (Nat × RecEdge)) : Option String :=
  let locked := fun (i : Nat) ↦ (states[i]!).locked
  let opened := fun (i : Nat) ↦ locked i && (states[i]!).allOpen
  let justLocked :=
    (((List.range states.size).flatMap (targetsOf edges · "sealSecret")).filter locked).eraseDups
  if justLocked.isEmpty then some "no recorded request locks the example secret"
  else
    justLocked.findSome? fun i ↦
      let afterTwoSigs :=
        (targetsOf edges i "triggerSigNow").flatMap (targetsOf edges · "triggerSigNow")
      if !afterTwoSigs.any opened then
        some s!"from state {i}, no two signatures in a row open the secret"
      else if !(targetsOf edges i "stepWorld").any opened then
        some s!"from state {i}, no clock move opens the secret"
      else none

/-- Make the demo and write it to `outDir`: `index.html`, one file per state in `s/` and one per
page in `p/`. Before anything is written, every file in `outDir/s` whose extension is `json`
and every file in `outDir/p` whose extension is `html` is removed, whatever wrote it; nothing
else in `outDir` is removed.

States are found breadth first from a fresh world, one round per distance from it. Two states
with the same `RecState.key` are one state, and each state's page is rendered once. A request
that the server refuses is recorded as its notice (`refusalNotice`, which also says when a
refusal is missed). Requests that cost little (choices on `Lock Secret`) are made at once.
Requests that can run cryptography (locking, and every request made once a secret is locked)
are made as tasks, so that a round's requests run on all processors; once a secret is locked, a
request whose resulting key is already known is not made at all (`RecState.keyAfter`).

A request that would start a fresh world leads back to a state already recorded from the first
world: the first state for a new world, and for a starter policy the state that choosing it
gives there.

After the walk the example must be complete (`exampleGap`). If it is not, `recordSite` stops
with an error. `index.html` is written last, so it is not written then (one left by an earlier
recording stays as it was); the state and page files are. -/
def recordSite (outDir : System.FilePath) (repoUrl build : String) : IO RecordingStats := do
  for (dir, ext) in [("s", "json"), ("p", "html")] do
    IO.FS.createDirAll (outDir / dir)
    for entry in ← (outDir / dir).readDir do
      if entry.path.extension == some ext then IO.FS.removeFile entry.path
  let root : RecState := { st := withExampleSecret (← mkInitialStudioStateIO) }
  let mut ids : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert root.key 0
  let mut all : Array RecState := #[root]
  let mut savedPages : Std.HashMap String Unit := {}
  let mut starterState : Std.HashMap String Nat := {}
  let mut stats : RecordingStats := {}
  let mut recorded : Array (Nat × RecEdge) := #[]
  let mut round : Array Nat := #[0]
  while !round.isEmpty do
    let mut drafts : Array (Nat × String × Array (Request × EdgeTarget × Bool × String)) := #[]
    let mut tasks : Array (Task (Except IO.Error RecState)) := #[]
    let mut taskFrom : Array Nat := #[]
    let mut slotOfKey : Std.HashMap String Nat := {}
    let mut nextRound : Array Nat := #[]
    for i in round do
      let cur := all[i]!
      let html := renderStudioInner cur.st
      let page := pageName html
      if !savedPages.contains page then
        IO.FS.writeFile (outDir / "p" / s!"{page}.html") html
        savedPages := savedPages.insert page ()
        stats := { stats with
          pages := stats.pages + 1, pageChars := stats.pageChars + html.length }
      let mut edges : Array (Request × EdgeTarget × Bool × String) := #[]
      for (req, fresh) in offered cur html do
        if fresh then
          let target :=
            if req.kind == "selectSavedPolicy" then
              (starterState.get? (req.str "policyId")).getD 0
            else 0
          edges := edges.push (req, .known target, req.kind != "resetWorld", "")
        else if req.kind == "setTab" && req.nat "tab" == cur.st.activeTab then
          -- The tab that is already shown: the page stays.
          edges := edges.push (req, .known i, false, "")
        else if i != 0 && !cur.locked && req.kind == "selectSavedPolicy" &&
            starterState.contains (req.str "policyId") then
          -- Choosing a starter policy discards the policy being set up, so it leads where it
          -- led from the first state.
          edges := edges.push
            (req, .known ((starterState.get? (req.str "policyId")).getD 0), false, "")
        else if cur.locked then
          let key := cur.keyAfter req
          match ids.get? key, slotOfKey.get? key with
          | some id, _ => edges := edges.push (req, .known id, false, "")
          | none, some slot => edges := edges.push (req, .later slot, false, "")
          | none, none =>
              slotOfKey := slotOfKey.insert key tasks.size
              edges := edges.push (req, .later tasks.size, false, "")
              tasks := tasks.push (← IO.asTask (cur.apply req))
              taskFrom := taskFrom.push i
        else if req.kind == "sealSecret" then
          edges := edges.push (req, .later tasks.size, false, "")
          tasks := tasks.push (← IO.asTask (cur.apply req))
          taskFrom := taskFrom.push i
        else
          let next ← cur.apply req
          match refusalNotice cur next with
          | some notice => edges := edges.push (req, .known i, false, notice)
          | none =>
              let key := next.key
              let target ←
                match ids.get? key with
                | some id => pure id
                | none =>
                    let id := all.size
                    ids := ids.insert key id
                    all := all.push next
                    nextRound := nextRound.push id
                    pure id
              if i == 0 && req.kind == "selectSavedPolicy" then
                starterState := starterState.insert (req.str "policyId") target
              edges := edges.push (req, .known target, false, "")
      drafts := drafts.push (i, page, edges)
    -- The tasks of this round, in the order they were made: for each, the state it leads to
    -- and the notice to show.
    let mut slotIds : Array (Nat × String) := #[]
    for h : slot in [0:tasks.size] do
      let next ← IO.ofExcept (← IO.wait tasks[slot])
      let from_ := taskFrom[slot]!
      match refusalNotice (all[from_]!) next with
      | some notice => slotIds := slotIds.push (from_, notice)
      | none =>
          let key := next.key
          match ids.get? key with
          | some id => slotIds := slotIds.push (id, "")
          | none =>
              let id := all.size
              ids := ids.insert key id
              all := all.push next
              nextRound := nextRound.push id
              slotIds := slotIds.push (id, "")
    if all.size > maxRecordedStates then
      throw <| IO.userError s!"the demo passed {maxRecordedStates} states"
    for (i, page, edges) in drafts do
      let resolved : Array RecEdge := edges.map fun (req, target, fresh, notice) ↦
        match target with
        | .known id => (req, id, fresh, notice)
        | .later slot => (req, (slotIds[slot]!).1, fresh, (slotIds[slot]!).2)
      -- A request with more fields is tried first, so that the most specific one matches.
      let ordered := resolved.qsort fun a b ↦ a.1.length > b.1.length
      IO.FS.writeFile (outDir / "s" / s!"{i}.json") (stateFile page (hint (all[i]!)) ordered)
      stats := { stats with states := stats.states + 1, edges := stats.edges + ordered.size }
      recorded := recorded ++ ordered.map (i, ·)
    round := nextRound
  if let some gap := exampleGap all recorded then
    throw <| IO.userError s!"the recorded demo is not complete: {gap}"
  IO.FS.writeFile (outDir / "index.html") (recordingPage root.st (hint root) repoUrl build)
  return stats

end ConDiS.Server
