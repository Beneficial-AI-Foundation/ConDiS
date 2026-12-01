/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ConDiS.Server.Documentation
public import Std.Sync.Mutex
public import Std.Time
public import ConDiS.UI.RenderSVG

/-!
# `Std.Http` Server and Interactive Studio Driver

Serves:
1. Interactive application (`GET /`, `GET /studio`, `POST /api/ui/action`);
2. The rendered manual (`GET /docs/`, from the folder `documentationRoot`);
3. Public JSON ledger & witness endpoints (`/api/blobs`, `/api/attestations`);
4. Real cryptographic commitment, signature, zero-knowledge proof, public proof, and live UTC
   clock handlers over `EditorState`.
-/

@[expose] public section

namespace ConDiS.Server

open Std Async Http Server
open ConDiS.Exec
open ConDiS.Wire
open ConDiS.UI

/-- Parse a gate slug (`"and"`, `"or"`, `"not"`, `"after"`, `"thresh"`) into a `GateKind`. -/
def parseGateSlug (g : String) (deltaSecs : Nat := 21600) : GateKind :=
  match g with
  | "or" => .orGate
  | "not" => .notGate
  | "after" => .afterGate (max 1 deltaSecs)
  | "thresh" => .thresholdGate 2
  | _ => .andGate

/-- Sample a scalar `sk ∈ {1, …, q - 1}` from the OS CSPRNG: `sampleUniformScalarIO`, repeated
while the result is 0. -/
partial def sampleNonzeroScalarIO : IO Nat := do
  let x ← sampleUniformScalarIO
  if x == 0 then sampleNonzeroScalarIO else return x

/-- Current OS wall-clock UTC timestamp in Unix seconds (`≥ 1`). -/
def nowUnixSecondsIO : IO Nat := do
  let ts ← Std.Time.Timestamp.now
  return max 1 ts.toSecondsSinceUnixEpoch.val.toNat

/-- Current OS wall-clock UTC timestamp in Unix milliseconds. -/
def nowUnixMillisIO : IO Nat := do
  let ts ← Std.Time.Timestamp.now
  return ts.toMillisecondsSinceUnixEpoch.val.toNat

/-- Whole seconds of real time the world clock has not been given yet: the time from `seenMs`
(the wall-clock millisecond the world clock stands at) to `nowMs`, rounded to the nearest second.
Rounding, with the rest carried in `seenMs`, makes a page that asks once a second get one second
each time whatever the phase of its timer, and makes two pages share the same seconds. -/
def secondsOwed (seenMs nowMs : Nat) : Nat :=
  (nowMs - seenMs + 500) / 1000

/-- The longest gap, in seconds, that a catch-up replays one quiet tick at a time. A longer gap
(no page was open or visible, or the computer slept) is made up in one step, which the activity
log reports. A quiet tick takes a few milliseconds; a step signs its beacon round (about 1s). -/
def quietCatchUpSeconds : Nat := 60

/-- Give the world clock of `st` the `owed` real seconds it has not had yet. Nothing happens while
the clock is paused. Up to `quietCatchUpSeconds` they are replayed as quiet one-second ticks
(`tickWorld`: no activity line, the notice stays); a longer gap is one `stepWorldBy`, at most a
year, whose headline goes to the activity log. -/
def catchUpClock (st : EditorState) (owed : Nat) : EditorState :=
  if st.clockPaused || owed == 0 then st
  else if owed ≤ quietCatchUpSeconds then
    (List.range owed).foldl (fun s _ ↦ s.update .tickWorld) st
  else st.update (.stepWorldBy (min owed 31536000) [])

/-- Whether a request body is the page's once-a-second `tickClock`. -/
def isClockTick (body : String) : Bool :=
  match Lean.Json.parse body with
  | .ok j => (j.getObjValAs? String "kind").toOption == some "tickClock"
  | .error _ => false

/-- Initial studio state: the clock at the current UTC second, and KZG parameters and starter
commitments freshly sampled (`sampleRandomKzgWorldIO`). -/
def mkInitialStudioStateIO : IO EditorState := do
  let (kp, ke) ← sampleRandomKzgWorldIO
  let now ← nowUnixSecondsIO
  return initialEditorState.update (.resetWorld kp ke now)

/-- Build the action that seeds 4 demo secrets: one on a commitment value (`Buyout Offer = 250`),
one on a private proof, one on a claim code, and one under a Time gate (6h after
`Security Audit ≠ 0`), each with coins sampled from the OS CSPRNG. -/
def buildSeedDemoActionIO (_st : EditorState) : IO UIAction := do
  let pOffer : Policy := .atom (.kzg "offer" 0 250)
  let pRecov : Policy := .atom defaultZkAtom
  let pSwap : Policy := .atom defaultPwAtom
  let pRelAudit : Policy := .after 21600 (.not (.atom (.kzg "audit" 0 0)))
  let c1 ← sampleDepositCoinsIO pOffer.toNNF
  let c2 ← sampleDepositCoinsIO pRecov.toNNF
  let c3 ← sampleDepositCoinsIO pSwap.toNNF
  let c4 ← sampleDepositCoinsIO pRelAudit.toNNF
  return .seedDemoSecrets [
    ("Asset Transfer Key", "Buyout Offer = 250", pOffer, "buyout-transfer-deed-250", c1),
    ("Emergency Recovery Key", recoveryCredential.title, pRecov, "emergency-recovery-vault-key", c2),
    ("Atomic Swap Key", swapClaimCode.title, pSwap, "htlc-swap-secret-key", c3),
    ("Exploit Embargo Key", "+6h after Security Audit ≠ 0", pRelAudit, "audit-exploit-advisory-key", c4)
  ]

/-- Drop the notice left by the previous action. -/
def clearNotice (st : EditorState) : EditorState :=
  { st with notice := "", noticeIsError := false }

/-- Attach a one-line notice to `st`, shown under the top bar until the next action. -/
def withNotice (st : EditorState) (msg : String) (isError : Bool := true) : EditorState :=
  { st with notice := msg, noticeIsError := isError }

/-- Notice shown when a message names a chain entry or a secret that is not (or no longer) there. -/
def missingEntryNotice : String :=
  "That entry is not on the Ledger any more. Pick another one."

/-- `Private Proof` chain entry named by the JSON field `zkId` (`"__first__"` is the first entry).
Statements are named by entry id so their numbers never pass through the browser. -/
def resolveZk (st : EditorState) (j : Lean.Json) : Option WitnessPolyTemplate :=
  match (j.getObjValAs? String "zkId").toOption with
  | some "__first__" => st.zkConstraints.head?
  | some zid => st.zkConstraints.find? (·.id == zid)
  | none => none

/-- `Public Proof` chain entry named by the JSON field `pwId` (`"__first__"` is the first entry). -/
def resolvePw (st : EditorState) (j : Lean.Json) : Option PublicWitnessTemplate :=
  match (j.getObjValAs? String "pwId").toOption with
  | some "__first__" => st.pubWitnessEntries.head?
  | some pid => st.pubWitnessEntries.find? (·.id == pid)
  | none => none

/-- The commitment value a page sent, as a number. The page sends what was typed as text
(`yText`); `none` means it is not a whole number, and the caller says so instead of silently
comparing with 0. A message with no `yText` falls back to its numeric `y`. -/
def commitmentValueOf (j : Lean.Json) (fallback : Nat) : Option Nat :=
  match (j.getObjValAs? String "yText").toOption with
  | some text => text.trimAscii.toString.toNat?
  | none => some ((j.getObjValAs? Nat "y").toOption.getD fallback)

/-- Notice for a commitment value that is not a whole number. -/
def notWholeNumberNotice : String :=
  "The value to compare with must be a whole number, such as 250."

/-- Notice for the first condition on `st.canvas` whose parameter has not been selected or typed
yet. Locking then would fill in an authority, entry, waiting time, or comparison value nobody
chose. -/
def unsetConditionNotice? (st : EditorState) : Option String :=
  match st.canvas.collectAfterPaths.find? (fun (aPath, _, _) ↦ !st.selectedFeedPaths.contains aPath) with
  | some _ => some "Enter the waiting time for the Time gate before locking."
  | none =>
      st.canvas.collectLeafPaths.findSome? fun (p, a) ↦
        match a with
        | .sig _ _ =>
            if st.selectedFeedPaths.contains p then none
            else some "Choose the authority for Signature before locking."
        | .time _ =>
            if st.selectedFeedPaths.contains p then none
            else some "Enter the waiting time for Time before locking."
        | .kzg pid _ _ =>
            if !st.selectedFeedPaths.contains p then
              some "Choose a commitment on the Commitments Chain before locking."
            else if !st.editedValuePaths.contains p then
              let nm := ((st.kzgEntries.find? (·.id == pid)).map (·.displayName)).getD pid
              some s!"Type the value that {nm} is compared with before locking."
            else none
        | .snark _ _ _ _ =>
            if st.selectedFeedPaths.contains p then none
            else some "Choose a private proof before locking."
        | .pubWitness _ _ =>
            if st.selectedFeedPaths.contains p then none
            else some "Choose a public proof before locking."
        | .after _ _ =>
            if st.selectedFeedPaths.contains p then none
            else some "Enter the waiting time before locking."

/-- Notice for an authority that would be, or is, chosen for two signatures of one group
(`EditorState.takenSigners`): one signature would then count for both. -/
def repeatedSignerNotice (st : EditorState) (oid : OracleId) : String :=
  s!"{plainAuthorityOf st.oracles oid} is already chosen for another signature in this group, " ++
    "so one signature would count twice. Choose a different authority."

/-- Choose the authority `oid` for the signature at `path`, on the statement `tag`. Refused, with a
notice, when another signature of the same group already names that authority. -/
def chooseSigner (st : EditorState) (path : NodePath) (oid : OracleId) (tag : String) :
    EditorState :=
  if (st.takenSigners path tag).contains oid then withNotice st (repeatedSignerNotice st oid)
  else st.update (.updateInstanceLeaf path (.sig oid tag))

/-- Trimmed text of the JSON field `secretText` (`""` when the field is absent). Phrases and claim
codes travel as text, never as numbers. -/
def secretTextOf (j : Lean.Json) : String :=
  ((j.getObjValAs? String "secretText").toOption.getD "").trimAscii.toString

/-- Reveal a public witness for the statement `(pk, tgt)` with the text the user typed (`""` when
nothing was typed). `title` names the statement in notices; `demoCode` is the public demo code of
a starter entry (`""` otherwise).
- Claim code: the typed code (or the demo code) must hash to the lock. The server never searches
  for it.
- Puzzle: a typed answer is checked; with no text the simulated solver searches the bounded domain.

A refused candidate becomes a notice and changes nothing in the shared world. -/
def revealPubWitness (st : EditorState) (title demoCode : String) (pk : PubPredKind) (tgt : Nat)
    (text : String) : EditorState :=
  if pk == .hashLock then
    let code := if text.isEmpty then demoCode else text
    if code.isEmpty then
      withNotice st s!"Type the code for {title}. Only someone who knows it can reveal it."
    else if evalPubWitnessPred pk tgt (claimCodeToNat code) then
      st.update (.emitWorldEventsNow [.pubWitnessPos pk tgt (claimCodeToNat code)])
    else
      withNotice st s!"That code does not open {title}. Nothing was revealed."
  else if text.isEmpty then
    match solvePubWitnessBounded pk tgt with
    | [] => st.update (.emitWorldEventsNow [.pubWitnessNeg pk tgt])
    | w :: _ => st.update (.emitWorldEventsNow [.pubWitnessPos pk tgt w])
  else
    match text.toNat? with
    | none => withNotice st s!"The answer to {title} is a whole number."
    | some w =>
        if evalPubWitnessPred pk tgt w then
          st.update (.emitWorldEventsNow [.pubWitnessPos pk tgt w])
        else
          withNotice st s!"{w} does not solve {title}. Nothing was revealed."

/-- Prove the `Private Proof` statement `(a2, a1, a0, y)` with the code the user typed: it must be
the code the statement was made from. `title` names the statement in notices; `demoCode` is the
public demo code of a starter entry (`""` otherwise), used when nothing was typed. -/
def proveWithPhraseIO (st : EditorState) (title demoCode : String) (a2 a1 a0 y : Nat)
    (phrase : String) : IO EditorState := do
  let code := if phrase.isEmpty then demoCode else phrase
  if code.isEmpty then
    return withNotice st s!"Type the code for {title}. Only its holder can prove."
  else
    match ← execProveR1csIO a2 a1 a0 y (codeToZkScalar a2 a1 a0 code) with
    | some zkProof => return st.update (.emitWorldEventsNow [.snarkPos a2 a1 a0 y zkProof])
    | none => return withNotice st s!"That code does not match {title}. Nothing was proved."

/-- What `pol` waits to see proved wrong although nothing can ever do that (`cannotBeDisproved`): a
claim code or a private code. Such a policy could never open through that branch. `none` when the
policy has no such condition. -/
def impossibleNegation? (pol : Policy) : Option String :=
  pol.toNNF.leafLiterals.findSome? fun l ↦
    if l.expected || !cannotBeDisproved l.atom then none
    else
      match l.atom.baseAtom with
      | .snark _ _ _ _ => some "a private code"
      | _ => some "a claim code"

/-- Decode a client JSON request and execute the corresponding pure `EditorState.update` actions.
The notice of the previous action is dropped first (except on automatic `tickClock` steps); a
refused action sets a new one. A `tickClock` given to this function is worth one second
(`catchUpClock`); the server itself does not pass ticks here: it brings the clock up to the wall
clock before every request (`StudioHandler.catchUp`), so the number of open pages does not change
the clock's speed. -/
def applyClientRequestIO (prevState : EditorState) (body : String) : IO EditorState := do
  match Lean.Json.parse body with
  | .error _ => return clearNotice prevState
  | .ok j =>
      let kind := (j.getObjValAs? String "kind").toOption.getD ""
      if kind == "tickClock" then
        return catchUpClock prevState 1
      let curState := clearNotice prevState
      let pathStr := (j.getObjValAs? String "path").toOption.getD "root"
      let path := parseNodePath pathStr
      match kind with
      | "setTab" =>
          let t := (j.getObjValAs? Nat "tab").toOption.getD 1
          return curState.update (.setTab t)
      | "selectSavedPolicy" =>
          let pid := (j.getObjValAs? String "policyId").toOption.getD ""
          return curState.update (.selectSavedPolicy pid)
      | "createNewPolicy" =>
          let title := (j.getObjValAs? String "title").toOption.getD ""
          return curState.update (.createNewPolicy title)
      | "renameActivePolicy" =>
          let title := (j.getObjValAs? String "title").toOption.getD ""
          -- A built-in template keeps its name.
          return if curState.activePolicyIsFixed then curState
            else curState.update (.renameActivePolicy title)
      | "toggleStructureMode" =>
          -- The Edit / Done button. A built-in template cannot be edited. The name sent with the
          -- request (`title`, when not empty: Done sends the name typed in the template list) is
          -- applied before the mode changes.
          let title := (j.getObjValAs? String "title").toOption.getD ""
          let named :=
            if title.trimAscii.isEmpty then curState
            else curState.update (.renameActivePolicy title)
          return if curState.activePolicyIsFixed then curState
            else named.update .toggleStructureMode
      | "selectPolicyInstance" =>
          let iid := (j.getObjValAs? String "instanceId").toOption.getD ""
          return curState.update (.selectPolicyInstance iid)
      | "createPolicyInstance" =>
          let nm := (j.getObjValAs? String "name").toOption.getD ""
          return curState.update (.createPolicyInstance nm)
      | "renamePolicyInstance" =>
          let nm := (j.getObjValAs? String "name").toOption.getD ""
          return curState.update (.renamePolicyInstance nm)
      | "selectSecretInstance" =>
          let iid := (j.getObjValAs? String "instanceId").toOption.getD ""
          return curState.update (.selectSecretInstance iid)
      | "instActiveSigAuth" =>
          let oid := (j.getObjValAs? String "oracleId").toOption.getD "pk1"
          return chooseSigner curState path oid blobScopeTag
      | "instActiveSig" =>
          let oid := (j.getObjValAs? String "oracleId").toOption.getD "pk1"
          let topic := (j.getObjValAs? String "topic").toOption.getD blobScopeTag
          return chooseSigner curState path oid topic
      | "instActiveTime" =>
          let ep := max 1 ((j.getObjValAs? Nat "epoch").toOption.getD 86400)
          return curState.update (.updateInstanceLeaf path (.time ep))
      | "instActiveAfter" =>
          let d := max 1 ((j.getObjValAs? Nat "delta").toOption.getD 21600)
          return curState.update (.updateInstanceAfter path d)
      | "instLockAfter" =>
          let d := max 1 ((j.getObjValAs? Nat "delta").toOption.getD 21600)
          return curState.update (.instantiateLockAfter path d)
      | "setElapsedDuration" =>
          let d := max 1 ((j.getObjValAs? Nat "delta").toOption.getD 86400)
          return curState.update (.setElapsedDuration d)
      | "setElapsedTriggerType" =>
          let pid := (j.getObjValAs? String "policyId").toOption.getD ""
          return curState.update (.setElapsedTriggerType pid)
      | "setElapsedTriggerInstance" =>
          let iid := (j.getObjValAs? String "instanceId").toOption.getD ""
          return curState.update (.setElapsedTriggerInstance iid)
      | "elapsedTrigSigAuth" =>
          let oid := (j.getObjValAs? String "oracleId").toOption.getD "pk1"
          return curState.update (.setElapsedTriggerAtom (.sig oid blobScopeTag) false)
      | "elapsedTrigSig" =>
          let oid := (j.getObjValAs? String "oracleId").toOption.getD "pk1"
          let topic := (j.getObjValAs? String "topic").toOption.getD blobScopeTag
          return curState.update (.setElapsedTriggerAtom (.sig oid topic) false)
      | "elapsedTrigKzg" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
          if pid.isEmpty then
            return withNotice curState "Choose a commitment on the Commitments Chain first."
          else
            let z := (j.getObjValAs? Nat "z").toOption.getD 0
            let neg := (j.getObjValAs? Bool "negated").toOption.getD false
            match commitmentValueOf j 1 with
            | none => return withNotice curState notWholeNumberNotice
            | some y => return curState.update (.setElapsedTriggerAtom (.kzg pid z y) neg)
      | "elapsedTrigKzgAuto" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
          let z := (j.getObjValAs? Nat "z").toOption.getD 0
          let neg := (j.getObjValAs? Bool "negated").toOption.getD false
          return curState.update (.switchElapsedTriggerFeed (.kzg pid z 0) neg)
      | "switchElapsedTriggerFeed" =>
          let neg := (j.getObjValAs? Bool "negated").toOption.getD false
          match (j.getObjValAs? String "predKind").toOption with
          | some pkSlug =>
              let pk := PubPredKind.ofSlug pkSlug
              return curState.update (.switchElapsedTriggerFeed (.pubWitness pk 0) false)
          | none =>
              let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
              let z := (j.getObjValAs? Nat "z").toOption.getD 0
              return curState.update (.switchElapsedTriggerFeed (.kzg pid z 0) neg)
      | "elapsedTrigSnark" =>
          match resolveZk curState j with
          | none => return withNotice curState missingEntryNotice
          | some t =>
              return curState.update
                (.setElapsedTriggerAtom (.snark t.a2 t.a1 t.a0 t.sampleY) false)
      | "elapsedTrigPubWitness" =>
          match resolvePw curState j with
          | none => return withNotice curState missingEntryNotice
          | some p =>
              return curState.update (.setElapsedTriggerAtom (.pubWitness p.kind p.target) false)
      | "instActiveSnark" =>
          match resolveZk curState j with
          | none => return withNotice curState missingEntryNotice
          | some t =>
              return curState.update (.updateInstanceLeaf path (.snark t.a2 t.a1 t.a0 t.sampleY))
      | "instActivePubWitness" =>
          match resolvePw curState j with
          | none => return withNotice curState missingEntryNotice
          | some p =>
              return curState.update (.updateInstanceLeaf path (.pubWitness p.kind p.target))
      | "setCommitmentMatch" =>
          let markEdited := (j.getObjValAs? Bool "onSecretTab").toOption.getD true
          let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
          if pid.isEmpty then
            return withNotice curState "Choose a commitment on the Commitments Chain first."
          else
            let neg := (j.getObjValAs? Bool "negated").toOption.getD false
            match commitmentValueOf j 0 with
            | none => return withNotice curState notWholeNumberNotice
            | some y => return curState.update (.setCommitmentMatch markEdited pid y neg true)
      | "setCommitmentMatchAuto" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD ""
          let hasFeed := (j.getObjValAs? Bool "hasFeed").toOption.getD (!pid.isEmpty)
          let neg := (j.getObjValAs? Bool "negated").toOption.getD false
          return curState.update (.setCommitmentMatch false pid 0 neg hasFeed)
      | "instActiveKzg" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
          if pid.isEmpty then
            return withNotice curState "Choose a commitment on the Commitments Chain first."
          else
            let z := (j.getObjValAs? Nat "z").toOption.getD 0
            match commitmentValueOf j 0 with
            | none => return withNotice curState notWholeNumberNotice
            | some y => return curState.update (.updateInstanceLeaf path (.kzg pid z y))
      | "instActiveKzgAuto" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
          let z := (j.getObjValAs? Nat "z").toOption.getD 0
          return curState.update (.switchLeafFeed path (.kzg pid z 0) true)
      | "switchTriggerKind" =>
          let tk := (j.getObjValAs? String "trigKind").toOption.getD "sig"
          let atom : EventAtom :=
            if tk == "kzg" then .kzg "trial" 0 0
            else if tk == "snark" then defaultZkAtom
            else if tk == "pub" then defaultPwAtom
            else .sig "pk1" blobScopeTag
          return curState.update (.switchLeafFeed path atom false)
      | "switchLeafFeed" =>
          match (j.getObjValAs? String "predKind").toOption with
          | some pkSlug =>
              let pk := PubPredKind.ofSlug pkSlug
              return curState.update (.switchLeafFeed path (.pubWitness pk 0) false)
          | none =>
              let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
              let z := (j.getObjValAs? Nat "z").toOption.getD 0
              return curState.update (.switchLeafFeed path (.kzg pid z 0) true)
      | "clearLeafChoice" =>
          -- The chain entry a condition uses, clicked a second time: the condition stays and is
          -- unchosen again (its typed value, if any, is cleared too).
          match curState.canvas.nodeAt? path with
          | some (.leaf atom) => return curState.update (.switchLeafFeed path atom false)
          | _ => return curState
      | "usePolicyToLock" =>
          return curState.update .usePolicyToLock
      | "selectNode" =>
          return curState.update (.selectNode path)
      | "closeEditor" =>
          return curState.update .closeEditor
      | "addChildLeaf" =>
          return curState.update (.addChildLeaf path)
      | "addTimeChild" =>
          return curState.update (.addTimeChild path)
      | "addSnarkChild" =>
          return curState.update (.addSnarkChild path)
      | "addPubWitnessChild" =>
          return curState.update (.addPubWitnessChild path)
      | "addKzgChild" =>
          return curState.update (.addKzgChild path)
      | "setGateKind" =>
          let g := (j.getObjValAs? String "gate").toOption.getD "and"
          let d := max 1 ((j.getObjValAs? Nat "delta").toOption.getD 21600)
          return curState.update (.setGateKind path (parseGateSlug g d))
      | "adjustThreshold" =>
          let d := (j.getObjValAs? Int "delta").toOption.getD 0
          return curState.update (.adjustThreshold path d)
      | "wrapNode" =>
          let g := (j.getObjValAs? String "gate").toOption.getD "and"
          let d := max 1 ((j.getObjValAs? Nat "delta").toOption.getD 21600)
          return curState.update (.wrapNode path (parseGateSlug g d))
      | "wrapWithTime" =>
          return curState.update (.wrapWithTime path)
      | "deleteNode" =>
          return curState.update (.deleteNode path)
      | "updateLeafSig" =>
          let oid := (j.getObjValAs? String "oracleId").toOption.getD "pk1"
          let topic := (j.getObjValAs? String "topic").toOption.getD blobScopeTag
          return curState.update (.updateLeaf path (.sig oid topic))
      | "updateLeafTime" =>
          let ep := (j.getObjValAs? Nat "epoch").toOption.getD 86400
          return curState.update (.updateLeaf path (.time ep))
      | "updateLeafSnark" =>
          match resolveZk curState j with
          | none => return withNotice curState missingEntryNotice
          | some t =>
              return curState.update (.updateLeaf path (.snark t.a2 t.a1 t.a0 t.sampleY))
      | "updateLeafPubWitness" =>
          match resolvePw curState j with
          | none => return withNotice curState missingEntryNotice
          | some p =>
              return curState.update (.updateLeaf path (.pubWitness p.kind p.target))
      | "updateLeafKzg" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
          let z := (j.getObjValAs? Nat "z").toOption.getD 0
          let y := (j.getObjValAs? Nat "y").toOption.getD 1
          return curState.update (.updateLeaf path (.kzg pid z y))
      | "instLockPubWitness" =>
          match resolvePw curState j with
          | none => return withNotice curState missingEntryNotice
          | some p =>
              return curState.update (.instantiateLockLeaf path (.pubWitness p.kind p.target))
      | "instLockKzgAuto" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
          let z := (j.getObjValAs? Nat "z").toOption.getD 0
          return curState.update (.instantiateLockLeaf path (.kzg pid z 0))
      | "commitValues" =>
          let nm := (j.getObjValAs? String "name").toOption.getD ""
          let rawVals := (j.getObjValAs? (List Nat) "values").toOption.getD [0]
          let vals := if rawVals.isEmpty then [0] else rawVals.take 6
          let mode := (j.getObjValAs? String "mode").toOption.getD "policy"
          let neg := (j.getObjValAs? Bool "negated").toOption.getD false
          let b ← sampleUniformScalarIO
          let st1 := curState.update (.commitValues nm vals b)
          let newPid := (st1.kzgEntries.getLast?).map (·.id) |>.getD "trial"
          let v0 := vals.headD 0
          if mode == "ledger" then
            return st1
          else if mode == "elapsed" then
            return st1.update (.setElapsedTriggerAtom (.kzg newPid 0 v0) neg)
          else if mode == "secret" then
            return st1.update (.setCommitmentMatch true newPid v0 neg)
          else if mode == "policy_atomic" then
            return st1.update (.setCommitmentMatch true newPid v0 neg)
          else
            return st1.update (.updateInstanceLeaf path (.kzg newPid 0 v0))
      | "openCommitment" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD ""
          let zOpt := (j.getObjValAs? Nat "z").toOption
          return curState.update (.openCommitment pid zOpt)
      | "registerAuthority" =>
          let nm := (j.getObjValAs? String "name").toOption.getD ""
          let mode := (j.getObjValAs? String "mode").toOption.getD "policy"
          let sk ← sampleNonzeroScalarIO
          let st1 := curState.update (.registerAuthority nm sk)
          match (signerOracles st1.oracles).getLast? with
          | none => return st1
          | some auth =>
              let atom : EventAtom := .sig auth.id blobScopeTag
              let st2 :=
                if mode == "elapsed" then st1.update (.setElapsedTriggerAtom atom false)
                else st1.update (.updateInstanceLeaf path atom)
              return withNotice st2
                s!"Registered authority {auth.displayName}." false
      | "registerZkConstraint" =>
          -- A new private code: the code becomes the witness, only the
          -- statement computed from it is kept.
          let title := (j.getObjValAs? String "title").toOption.getD ""
          let phrase := secretTextOf j
          let mode := (j.getObjValAs? String "mode").toOption.getD "ledger"
          if phrase.isEmpty then
            return withNotice curState "Type the private code this entry will stand for."
          else
            -- The holder's number depends on the entry's coefficients, so they are fixed first.
            let (_, a2, a1, a0) := curState.nextZkEntry title 0 0 0
            let st1 :=
              curState.update
                (.registerZkConstraint title a2 a1 a0 (codeToZkScalar a2 a1 a0 phrase))
            match st1.zkConstraints.getLast? with
            | none => return st1
            | some t =>
                let atom : EventAtom := .snark t.a2 t.a1 t.a0 t.sampleY
                let st2 :=
                  if mode == "ledger" then st1
                  else if mode == "elapsed" then st1.update (.setElapsedTriggerAtom atom false)
                  else st1.update (.updateInstanceLeaf path atom)
                return withNotice st2
                  s!"{t.title} is on the Ledger. The code itself was not stored." false
      | "registerPubWitness" =>
          -- A new claim code is a hash lock: only the SHA-256 lock of its code is kept.
          let title := (j.getObjValAs? String "title").toOption.getD ""
          let code := secretTextOf j
          let mode := (j.getObjValAs? String "mode").toOption.getD "ledger"
          if code.isEmpty then
            return withNotice curState "Type the claim code this entry will stand for."
          else
            let st1 :=
              curState.update (.registerPubWitness title .hashLock (claimCodeToNat code))
            match st1.pubWitnessEntries.getLast? with
            | none => return st1
            | some p =>
                let atom : EventAtom := .pubWitness p.kind p.target
                let st2 :=
                  if mode == "ledger" then st1
                  else if mode == "elapsed" then st1.update (.setElapsedTriggerAtom atom false)
                  else st1.update (.updateInstanceLeaf path atom)
                return withNotice st2
                  s!"{p.title} is on the Ledger. The code itself was not stored." false
      | "proveZkConstraint" =>
          match resolveZk curState j with
          | none => return withNotice curState missingEntryNotice
          | some t =>
              proveWithPhraseIO curState t.title t.demoSecret t.a2 t.a1 t.a0 t.sampleY
                (secretTextOf j)
      | "triggerSigNow" =>
          -- Sign (`expected = true`) or decline on the Signatures Chain. A signature is given only
          -- where a secret asks for one, and only once.
          let oid := (j.getObjValAs? String "oracleId").toOption.getD ""
          let tag := (j.getObjValAs? String "tag").toOption.getD ""
          let expected := (j.getObjValAs? Bool "expected").toOption.getD true
          if !(signatureRequests curState).contains (oid, tag) then
            return withNotice curState "No secret on the Ledger asks for that signature."
          else if curState.bulletin.any (fun a ↦ a.lit.atom == .sig oid tag) then
            return withNotice curState "That signature was already given or declined."
          else
            return curState.update (.emitWorldEventsNow [.sigEvent oid tag expected])
      | "triggerPubWitnessNow" =>
          match resolvePw curState j with
          | none => return withNotice curState missingEntryNotice
          | some p =>
              return revealPubWitness curState p.title p.demoSecret p.kind p.target
                (secretTextOf j)
      | "publishCustomRecord" =>
          let nm := (j.getObjValAs? String "name").toOption.getD ""
          let v0 := (j.getObjValAs? Nat "v0").toOption.getD 1
          let v1 := (j.getObjValAs? Nat "v1").toOption.getD 1
          let v2 := (j.getObjValAs? Nat "v2").toOption.getD 0
          let v3 := (j.getObjValAs? Nat "v3").toOption.getD 1
          return curState.update (.publishCustomRecord nm v0 v1 v2 v3)
      | "selectLockPolicy" =>
          let pid := (j.getObjValAs? String "policyId").toOption.getD ""
          return curState.update (.selectLockPolicy pid)
      | "instLockSig" =>
          let oid := (j.getObjValAs? String "oracleId").toOption.getD "pk1"
          let topic := (j.getObjValAs? String "topic").toOption.getD "approve"
          return curState.update (.instantiateLockLeaf path (.sig oid topic))
      | "instLockTime" =>
          let ep := (j.getObjValAs? Nat "epoch").toOption.getD 5
          return curState.update (.instantiateLockLeaf path (.time ep))
      | "instLockSnark" =>
          match resolveZk curState j with
          | none => return withNotice curState missingEntryNotice
          | some t =>
              return curState.update
                (.instantiateLockLeaf path (.snark t.a2 t.a1 t.a0 t.sampleY))
      | "instLockKzg" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
          let z := (j.getObjValAs? Nat "z").toOption.getD 0
          let y := (j.getObjValAs? Nat "y").toOption.getD 1
          return curState.update (.instantiateLockLeaf path (.kzg pid z y))
      | "sealSecret" =>
          let rawName := (j.getObjValAs? String "secretName").toOption.getD ""
          let rawSec := (j.getObjValAs? String "secret").toOption.getD ""
          let activeCanvas :=
            if !curState.lockInstanceId.isEmpty then curState.lockCanvas else curState.canvas
          -- Only the policy being edited can have an unchosen condition; a saved instance is
          -- locked as it was saved.
          let unsetNotice? :=
            if curState.lockInstanceId.isEmpty then unsetConditionNotice? curState else none
          if let some what := impossibleNegation? activeCanvas.toPolicy then
            return withNotice curState
              (s!"This policy waits for {what} to be proved wrong, which can never happen. " ++
                "Remove the NOT around it.")
          else if rawSec.trimAscii.isEmpty then
            return withNotice curState "Type the secret value to lock."
          else if let some oid :=
              (if curState.lockInstanceId.isEmpty then curState.repeatedSigner? else none) then
            return withNotice curState (repeatedSignerNotice curState oid)
          else
            match unsetNotice? with
            | some msg =>
                return withNotice curState msg
            | none =>
                let coins ← sampleDepositCoinsIO activeCanvas.toPolicy.toNNF
                let next :=
                  ((curState.update (.setSecretNameDraft rawName)).update
                    (.setSecretDraft rawSec)).update (.sealSecret coins)
                if next.ledger.length == curState.ledger.length then
                  return withNotice curState
                    "This policy could not be locked. Nothing was added to the Ledger."
                else
                  return withNotice next s!"Locked “{(next.ledger.headD default).secretName}”." false
      | "toggleLedgerPolicy" =>
          let bid := (j.getObjValAs? String "blobId").toOption.getD ""
          return curState.update (.toggleLedgerPolicy bid)
      | "seedDemo" =>
          let act ← buildSeedDemoActionIO curState
          return curState.update act
      | "stepWorld" =>
          -- A step carries no `WorldEvent`: no authority signs or declines, nothing is proved or
          -- revealed. Only the time beacon, the relative-time verifier and the Timestamp Log sign.
          let rawSteps := (j.getObjValAs? Nat "steps").toOption.getD 1
          let deltaSecs := min (max rawSteps 1) 31536000
          return curState.update (.stepWorldBy deltaSecs [])
      | "toggleClockPause" =>
          return curState.update .toggleClockPause
      | "replayWorld" =>
          return curState.update .replayWorld
      | "resetWorld" =>
          let (kp, ke) ← sampleRandomKzgWorldIO
          let now ← nowUnixSecondsIO
          return curState.update (.resetWorld kp ke now)
      | _ => return curState

/-- Shared HTTP handler holding the studio state. Every open browser tab works on this one state,
and each tab asks for the clock every second, so requests from two tabs can be handled at once. -/
structure StudioHandler where
  /-- Mutable reference to the current studio & ledger state. -/
  stateRef : IO.Ref EditorState
  /-- Held while a request reads, updates and stores `stateRef` (see `StudioHandler.change`). -/
  lock : Std.Mutex Unit
  /-- The wall-clock time, in Unix milliseconds, that the world clock stands at: real time after
  it has not been given to the world clock yet (see `StudioHandler.catchUp`). -/
  clockSeenMs : IO.Ref Nat

/-- Apply `f` to the current state and store the result, holding `self.lock` throughout, so that
requests take effect one after another. Without the lock, a request that read the state before
another request stored its result would store its own result over it, and the other request's
change would be lost (a clock tick takes about a second, long enough to undo a click made in
another tab meanwhile). -/
def StudioHandler.change (self : StudioHandler) (f : EditorState → IO EditorState) :
    IO EditorState :=
  self.lock.atomically do
    let next ← f (← self.stateRef.get)
    self.stateRef.set next
    return next

/-- Bring the world clock of `st` up to the wall clock: give it the real seconds that passed since
it was last brought up to date (`secondsOwed`, `catchUpClock`). The clock therefore runs at the
speed of real time however many pages are open, and makes up for time during which no page asked
(a hidden tab, a long action). Time that passes while the clock is paused is dropped. Call it
only while holding `self.lock` (inside `StudioHandler.change`). -/
def StudioHandler.catchUp (self : StudioHandler) (st : EditorState) : IO EditorState := do
  let nowMs ← nowUnixMillisIO
  let seenMs ← self.clockSeenMs.get
  if st.clockPaused then
    self.clockSeenMs.set (max seenMs nowMs)
    return st
  let owed := secondsOwed seenMs nowMs
  self.clockSeenMs.set (seenMs + 1000 * owed)
  return catchUpClock st owed

instance : Handler StudioHandler where
  ResponseBody := Body.Full
  onRequest self req := do
    let rawUri := toString req.line.uri
    let path := (rawUri.splitOn "?").headD "/"
    match req.line.method, path with
    | Method.get, "/" | Method.get, "/studio" =>
        -- A full page load starts without the notice of an earlier action.
        let st ← self.change fun st ↦ do pure (clearNotice (← self.catchUp st))
        Response.ok
          |>.header! "Cache-Control" "no-store"
          |>.html (renderFullStudioPage st)
    | Method.post, "/api/ui/action" =>
        let bodyBytes : ByteArray ← req.body.readAll (maximumSize := some 65536)
        let bodyStr := String.fromUTF8? bodyBytes |>.getD ""
        -- The clock is brought up to date first; a tick asks for nothing more.
        let nextSt ← self.change fun st ↦ do
          let st ← self.catchUp st
          if isClockTick bodyStr then pure st else applyClientRequestIO st bodyStr
        Response.ok
          |>.header! "Cache-Control" "no-store"
          |>.html (renderStudioInner nextSt)
    | Method.get, "/api/blobs" =>
        let st ← self.stateRef.get
        let arr := Lean.Json.arr (st.ledger.toArray.map (fun e ↦ blobToJson e.blob))
        Response.ok |>.json (Lean.Json.compress arr)
    | Method.get, "/api/attestations" =>
        let st ← self.stateRef.get
        let arr := Lean.Json.arr <| st.bulletin.toArray.map fun (a : ExecAttestation) ↦
          Lean.Json.mkObj [
            ("literal", .str a.lit.prettyHuman),
            ("entityId", .str a.lit.atom.oracleId),
            ("expected", .bool a.lit.expected),
            ("witnessPoints", .arr (a.witness.toArray.map (fun pt ↦ .str pt.shortLabel)))
          ]
        Response.ok |>.json (Lean.Json.compress arr)
    | _, _ =>
        if req.line.method == .get && (path == "/docs" || path.startsWith "/docs/") then
          serveDocumentation (← documentationRoot) rawUri
        else
          Response.notFound |>.text s!"Not Found: {path}"

/-- Start the ConDiS `Std.Http` server on `127.0.0.1:port`. -/
def runStudioServer (port : UInt16 := 8080) : IO Unit := Async.block do
  let initSt ← mkInitialStudioStateIO
  let stateRef ← IO.mkRef initSt
  let lock ← Std.Mutex.new ()
  -- The world starts at the wall clock's current second.
  let clockSeenMs ← IO.mkRef (initSt.startTime * 1000)
  let addr : Net.SocketAddress := .v4 ⟨.ofParts 127 0 0 1, port⟩
  let server ← Server.serve addr { stateRef, lock, clockSeenMs : StudioHandler }
  IO.println s!"ConDiS listening at http://127.0.0.1:{port}"
  server.waitShutdown

end ConDiS.Server
