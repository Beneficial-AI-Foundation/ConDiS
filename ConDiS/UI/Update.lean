/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ConDiS.UI.Model

/-!
# State transitions (`EditorState.update`)

`UIAction` lists the actions and `EditorState.update` applies one to the state.
`update_preserves_wellFormed` (`ConDiS/UI/Proofs.lean`) shows that every action preserves
`WellFormedEditor`. No theorem is about what an action does to the Ledger, the bulletin or the
clock.

- `Lock Secret`: `selectSavedPolicy`, `createNewPolicy`, `renameActivePolicy`, the structure edits
  (kept in step with `savedPolicies`), the parameter edits (`updateInstanceLeaf`,
  `updateInstanceAfter`, `setCommitmentMatch`, …) and `sealSecret`.
- `Ledger`: the clock (`stepWorldBy`, `tickWorld`), events (`emitWorldEventsNow`,
  `openCommitment`), `replayWorld`, `resetWorld` and `seedDemoSecrets`. The clock and event
  actions end with `reconcileLedger`, which unlocks the secrets whose policy is met
  (`execDisclose`, then `execVerifyDisclosure`).
-/

@[expose] public section

namespace ConDiS.UI

open ConDiS.Exec

/-- Typed action dispatched to `EditorState.update`. -/
inductive UIAction where
  /-- Switch page: `tab ≤ 1` is `Lock Secret`, anything else is `Ledger`. -/
  | setTab (tab : Nat)
  /-- Select a policy template from `savedPolicies` on `Lock Secret`. -/
  | selectSavedPolicy (policyId : String)
  /-- Add a custom policy template `custom_{n}` (it starts as `defaultNewPolicy`), open it and
  enter edit mode. No instance is made. -/
  | createNewPolicy (title : String)
  /-- Rename the currently active policy template in `Lock Secret`. -/
  | renameActivePolicy (newTitle : String)
  /-- Toggle template gate/class structure editing mode on `Lock Secret`. -/
  | toggleStructureMode
  /-- Open the saved `PolicyInstance` `instanceId` on the canvas; an empty id, or the id already
  open, goes back to the template. No control on the page sends this. -/
  | selectPolicyInstance (instanceId : String)
  /-- Save the canvas as a new `PolicyInstance` of the open template and make it the one to lock.
  No control on the page sends this. -/
  | createPolicyInstance (name : String)
  /-- Store the canvas in the open `PolicyInstance` and, when `newName` is not empty, rename it.
  No control on the page sends this. -/
  | renamePolicyInstance (newName : String)
  /-- Set the condition at `path` on `canvas` to `atom`, mark `path` as chosen in
  `selectedFeedPaths` (and in `editedValuePaths` for a commitment or a public proof), and copy the
  change to the open `PolicyInstance`, if any. -/
  | updateInstanceLeaf (path : NodePath) (atom : EventAtom)
  /-- Set the delay, in seconds, of the `AFTER` gate at `path` on `canvas` and mark it as
  chosen. -/
  | updateInstanceAfter (path : NodePath) (deltaHours : Nat)
  /-- Set the waiting time, in seconds (`≥ 1`; the parameter is named `deltaMinutes`), of the
  `Time` template's canvas and mark it as chosen. The canvas changes only when the open policy is
  `timelock` (or `relative_time`, a template that no longer exists). -/
  | setElapsedDuration (deltaMinutes : Nat)
  /-- Choose the kind of event that starts the waiting period (`""` = none: a time counted from
  locking). Only the composer's event row sends it, and that row is no longer shown. -/
  | setElapsedTriggerType (templateId : String)
  /-- Choose a saved instance as the event that starts the waiting period (`""` = none). Only the
  composer's event row sends it, and that row is no longer shown. -/
  | setElapsedTriggerInstance (instanceId : String)
  /-- Set the event that starts the waiting period to `atom`, under a `NOT` when `negated`. Only
  the composer's event row sends it, and that row is no longer shown. -/
  | setElapsedTriggerAtom (atom : EventAtom) (negated : Bool)
  /-- Make the open `PolicyInstance` the one to lock (`lockInstanceId`, `lockCanvas`). With none
  open, the canvas is first saved as a new instance (for `data_check` none is saved). No control
  on the page sends this. -/
  | usePolicyToLock
  /-- Focus a node on the `Lock Secret` SVG circuit canvas. -/
  | selectNode (path : NodePath)
  /-- Set `editingOpen := false`. Nothing reads that field, and no control on the page sends
  this. -/
  | closeEditor
  /-- Append a new `Signature` leaf to the gate at `path`. -/
  | addChildLeaf (path : NodePath)
  /-- Append a new `Time` leaf to the gate at `path`. -/
  | addTimeChild (path : NodePath)
  /-- Append a new `Private Proof` leaf to the gate at `path`. -/
  | addSnarkChild (path : NodePath)
  /-- Append a new `Public Proof` leaf to the gate at `path`. -/
  | addPubWitnessChild (path : NodePath)
  /-- Append a new `Commitment` leaf to the gate at `path`. -/
  | addKzgChild (path : NodePath)
  /-- Change the kind of the gate at `path` (`AND`, `OR`, `NOT`, `AFTER`, `THRESHOLD`). -/
  | setGateKind (path : NodePath) (kind : GateKind)
  /-- Increment or decrement `k` on a `THRESHOLD k` gate at `path` (clamped to `1..n`). -/
  | adjustThreshold (path : NodePath) (delta : Int)
  /-- Put the node at `path` under a new gate (`NOT`, `AND`, `OR`, `AFTER`, `THRESHOLD`). -/
  | wrapNode (path : NodePath) (kind : GateKind)
  /-- Conjoin the sub-circuit at `path` with a `Time` condition. -/
  | wrapWithTime (path : NodePath)
  /-- Remove the node at `path`, keeping the tree well formed. A unary `NOT` or `AFTER` is
  unwrapped instead: at the root, or when `path` is its child. -/
  | deleteNode (path : NodePath)
  /-- Replace the leaf class/default at `path` in template structure mode. -/
  | updateLeaf (path : NodePath) (atom : EventAtom)
  /-- Make the saved `PolicyInstance` `instanceId` the one to lock and switch to page 2, which is
  now `Ledger`. No control on the page sends this. -/
  | selectSecretInstance (instanceId : String)
  /-- Put the first saved instance of template `policyId`, or else the template itself, on
  `lockCanvas` and switch to page 2, which is now `Ledger`. No control on the page sends this. -/
  | selectLockPolicy (policyId : String)
  /-- Update concrete leaf parameters at `path` on `lockCanvas`. -/
  | instantiateLockLeaf (path : NodePath) (atom : EventAtom)
  /-- Update concrete `AFTER` gate `+deltaHours` at `path` on `lockCanvas`. -/
  | instantiateLockAfter (path : NodePath) (deltaHours : Nat)
  /-- Update the public label/name of the secret being locked on `Lock Secret`. -/
  | setSecretNameDraft (name : String)
  /-- Update the draft secret plaintext on `Lock Secret`. -/
  | setSecretDraft (secret : String)
  /-- Lock `secretDraft` under the policy of `canvas` (of `lockCanvas` when `lockInstanceId` is
  set), with time conditions resolved against `currentTime` (`Policy.resolveNow`), using the
  caller's `coins`. The new entry goes on `ledger` and the page switches to `Ledger`. Nothing
  changes if `execDepositWithCoins` fails. -/
  | sealSecret (coins : DepositCoins)
  /-- Seed multiple sample sealed secrets onto `Ledger`
  (`(secretName, instanceTitle, policy, secret, coins)`). -/
  | seedDemoSecrets (items : List (String × String × Policy × String × DepositCoins))
  /-- Toggle the inline Policy Tree visualization for `blobId` on `Ledger`. -/
  | toggleLedgerPolicy (blobId : String)
  /-- Advance the clock by one second, apply `events`, and unlock the secrets whose policy is now
  met. -/
  | stepWorld (events : List WorldEvent)
  /-- Advance the clock by `deltaSeconds` (`≥ 1`) in one step: sign the time-beacon round
  `t + deltaSeconds` and any earlier round a secret names, apply `events`, and unlock the secrets
  whose policy is now met. The work does not grow with `deltaSeconds`. -/
  | stepWorldBy (deltaSeconds : Nat) (events : List WorldEvent)
  /-- Advance the clock by one second without a clock headline in the log. Beacon signatures and
  receipts for rounds that no secret names are dropped. -/
  | tickWorld
  /-- Pause or resume the automatic `1 s` Ledger clock. -/
  | toggleClockPause
  /-- Reset world clock `t := s.startTime` and clear witnesses while keeping sealed ciphertexts on
  `Ledger` so the user can replay from the world's start timestamp. -/
  | replayWorld
  /-- Start a fresh world at `startUnix` with new KZG dataset parameters and an empty `Ledger`. -/
  | resetWorld (kzgParams : ExecKzgPublicParams) (kzgEntries : List ExecKzgEntry)
      (startUnix : Nat := defaultStartUnixSec)
  /-- Add a commitment `rec{n}` to the four values `[v₀, v₁, v₂, v₃]`, with blinding scalar 0. No
  control on the page sends this. -/
  | publishCustomRecord (name : String) (v0 v1 v2 v3 : Nat)
  /-- Commit an arbitrary non-empty list of values (`1..8` scalars) under a fresh blinding scalar. -/
  | commitValues (name : String) (values : List Nat) (blindingScalar : Nat)
  /-- Commit named variables `(varName, value)` (`1..6` variables) under a fresh blinding scalar. -/
  | commitNamedValues (name : String) (vars : List (String × Nat)) (blindingScalar : Nat)
  /-- Make the open policy one commitment condition: value 0 of commitment `pid`, compared (`=`,
  or `≠` when `negated`) with `y`. `onSecretTab` says whether `y` was typed: only then is `y`
  used and the value marked as chosen. `hasFeed` says whether a commitment was picked. -/
  | setCommitmentMatch (onSecretTab : Bool) (pid : String) (y : Nat) (negated : Bool)
      (hasFeed : Bool := true)
  /-- Open commitment `pid` on the Ledger (all variables if `varIdx? = none`, or just `varIdx?`). -/
  | openCommitment (pid : String) (varIdx? : Option Nat)
  /-- Register a new public-key signing authority `pkᵢ` with BLS secret scalar `secretKey`
  (`pk = sk • G`), so policies can ask for its signature and it can sign or decline on the
  `Signatures Chain`. -/
  | registerAuthority (name : String) (secretKey : Nat)
  /-- Register a new public statement `(a₂·w² + a₁·w + a₀)·G = Y` on the `Private Proofs Chain`
  from the holder's number `secretW` (`secretW` is discarded; only the point `Y` is kept). -/
  | registerZkConstraint (title : String) (a2 a1 a0 secretW : Nat)
  /-- Register a new public mathematical statement `R(target, w)` on the `Public Proofs Chain`
  computed automatically from `secretW` (`secretW` is discarded). -/
  | registerPubWitness (title : String) (kind : PubPredKind) (secretW : Nat)
  /-- Immediately verify and publish world events (e.g. ZK proof, signature, or public witness)
  at `s.currentTime` without advancing the UTC round clock. -/
  | emitWorldEventsNow (events : List WorldEvent)
  /-- Switch a leaf's commitment ID or trigger kind (`markFeed = true` when a commitment entry was
  selected; `false` when switching trigger kind under `AFTER`). -/
  | switchLeafFeed (path : NodePath) (atom : EventAtom) (markFeed : Bool := true)
  /-- Switch the trigger's commitment ID or public-witness kind in `Relative Time` without
  pre-filling a target number. -/
  | switchElapsedTriggerFeed (atom : EventAtom) (negated : Bool)
  deriving DecidableEq, Inhabited

namespace CanvasNode

/-- Default `Signature` leaf inserted when adding a signer input (per-secret blob scope). -/
def defaultLeaf : CanvasNode :=
  .leaf (.sig "pk1" blobScopeTag)

/-- Default `Time` leaf: `Now + 24h`. -/
def defaultTimeLeaf : CanvasNode :=
  .leaf (.time 86400)

/-- Default `Private Proof` leaf: `defaultZkAtom`, the starter entry `Recovery Credential`. -/
def defaultSnarkLeaf : CanvasNode :=
  .leaf defaultZkAtom

/-- Default `Public Proof` leaf (the starter claim code, `defaultPwAtom`). -/
def defaultPubWitnessLeaf : CanvasNode :=
  .leaf defaultPwAtom

/-- Default `Commitment` leaf: value 0 of the starter commitment `trial` (`Clinical Trial`)
equals 1. -/
def defaultKzgLeaf : CanvasNode :=
  .leaf (.kzg "trial" 0 1)

/-- Clamp `k` into the valid threshold range `[1, max 1 len]`. -/
def clampThreshold (k len : Nat) : Nat :=
  min (max k 1) (max len 1)

/-- Local operator: append `newLeaf` to any multi-input gate (`AND`, `OR`, `THRESHOLD`). -/
def appendLeafOp (newLeaf : CanvasNode) : CanvasNode → CanvasNode
  | .gate .andGate cs => .gate .andGate (cs ++ [newLeaf])
  | .gate .orGate cs => .gate .orGate (cs ++ [newLeaf])
  | .gate (.thresholdGate k) cs => .gate (.thresholdGate k) (cs ++ [newLeaf])
  | other => other

/-- Local operator: append `defaultLeaf` to a gate. -/
def addChildOp (n : CanvasNode) : CanvasNode :=
  appendLeafOp defaultLeaf n

/-- Local operator: append `defaultTimeLeaf` to a gate. -/
def addTimeChildOp (n : CanvasNode) : CanvasNode :=
  appendLeafOp defaultTimeLeaf n

/-- Local operator: append `defaultSnarkLeaf` to a gate. -/
def addSnarkChildOp (n : CanvasNode) : CanvasNode :=
  appendLeafOp defaultSnarkLeaf n

/-- Local operator: append `defaultPubWitnessLeaf` to a gate. -/
def addPubWitnessChildOp (n : CanvasNode) : CanvasNode :=
  appendLeafOp defaultPubWitnessLeaf n

/-- Local operator: append `defaultKzgLeaf` to a gate. -/
def addKzgChildOp (n : CanvasNode) : CanvasNode :=
  appendLeafOp defaultKzgLeaf n

/-- Local operator: switch gate kind while preserving arity & threshold bounds. -/
def setGateKindOp (target : GateKind) : CanvasNode → CanvasNode
  | .gate _ cs =>
      match target with
      | .andGate => .gate .andGate cs
      | .orGate => .gate .orGate cs
      | .notGate =>
          match cs with
          | [c] => .gate .notGate [c]
          | _ => .gate .notGate [.gate .andGate cs]
      | .afterGate d =>
          let cleanD := max 1 d
          match cs with
          | [c] => .gate (.afterGate cleanD) [c]
          | _ => .gate (.afterGate cleanD) [.gate .andGate cs]
      | .thresholdGate k =>
          .gate (.thresholdGate (clampThreshold k cs.length)) cs
  | leafNode => leafNode

/-- Local operator: update `+deltaHours` on an `afterGate` while preserving arity. -/
def editAfterDelayOp (deltaHours : Nat) : CanvasNode → CanvasNode
  | .gate (.afterGate _) cs => .gate (.afterGate (max 1 deltaHours)) cs
  | other => other

/-- Local operator: adjust threshold `k` by `delta` within `[1, cs.length]`. -/
def adjustThresholdOp (delta : Int) : CanvasNode → CanvasNode
  | .gate (.thresholdGate k) cs =>
      let raw : Int := Int.ofNat k + delta
      let nextK : Nat := if raw ≤ 1 then 1 else raw.toNat
      .gate (.thresholdGate (clampThreshold nextK cs.length)) cs
  | other => other

/-- Local operator: put `n` under a new gate. `AND`, `OR` and `THRESHOLD` (as `2 of 2`) take
`defaultLeaf` as a second child; `AFTER` gets a delay of at least 1. `NOT` leaves `n` unchanged
when `n.containsTimeAtom`. -/
def wrapNodeOp (kind : GateKind) (n : CanvasNode) : CanvasNode :=
  match kind with
  | .notGate => if n.containsTimeAtom then n else .gate .notGate [n]
  | .afterGate d => .gate (.afterGate (max 1 d)) [n]
  | .andGate => .gate .andGate [n, defaultLeaf]
  | .orGate => .gate .orGate [n, defaultLeaf]
  | .thresholdGate _ => .gate (.thresholdGate 2) [n, defaultLeaf]

/-- Local operator: wrap node `n` in `AND(n, defaultTimeLeaf)` (`Now + 24h`). -/
def wrapWithTimeOp (n : CanvasNode) : CanvasNode :=
  .gate .andGate [n, defaultTimeLeaf]

/-- Local operator: replace leaf `EventAtom` (normalizing empty identifiers). -/
def editLeafAtomOp (atom : EventAtom) : CanvasNode → CanvasNode
  | .leaf _ =>
      match atom with
      | .sig oid tag =>
          let cleanOid := if oid.trimAscii.isEmpty then "pk1" else oid.trimAscii.toString
          let cleanTag := if tag.trimAscii.isEmpty then blobScopeTag else tag.trimAscii.toString
          .leaf (.sig cleanOid cleanTag)
      | .time ep =>
          .leaf (.time (max 1 ep))
      | .after anchor d =>
          .leaf (.after anchor (max 1 d))
      | .snark a2 a1 a0 y =>
          .leaf (.snark a2 a1 a0 y)
      | .pubWitness k t =>
          .leaf (.pubWitness k t)
      | .kzg pid z y =>
          let cleanPid := if pid.trimAscii.isEmpty then "trial" else pid.trimAscii.toString
          .leaf (.kzg cleanPid z y)
  | gateNode => gateNode

/-- Remove element at 0-based index `idx` from a list. -/
def eraseIdxList {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, i + 1 => x :: eraseIdxList xs i

/-- Local operator at the parent of the node to delete: a unary `NOT` or `AFTER` is replaced by
its child. Otherwise child `idx` is removed; an `AND`, `OR` or `THRESHOLD` left with one child is
replaced by that child, a gate left with none by `defaultLeaf`, and a threshold's `k` is clamped
to the new arity. -/
def deleteChildOrUnwrapOp (idx : Nat) : CanvasNode → CanvasNode
  | .gate .notGate [c] => c
  | .gate (.afterGate _) [c] => c
  | .gate kind cs =>
      let cs' := eraseIdxList cs idx
      match cs' with
      | [] => defaultLeaf
      | [sole] =>
          match kind with
          | .notGate => .gate .notGate [sole]
          | .afterGate d => .gate (.afterGate (max 1 d)) [sole]
          | .andGate => sole
          | .orGate => sole
          | .thresholdGate _ => sole
      | _ :: _ :: _ =>
          match kind with
          | .notGate => .gate .notGate [cs.headD defaultLeaf]
          | .afterGate d => .gate (.afterGate (max 1 d)) [cs.headD defaultLeaf]
          | .andGate => .gate .andGate cs'
          | .orGate => .gate .orGate cs'
          | .thresholdGate k => .gate (.thresholdGate (clampThreshold k cs'.length)) cs'
  | leafNode => leafNode

mutual

/-- Apply a local `CanvasNode → CanvasNode` transformation at `path` (no-op if `path` misses). -/
def modifyAtPath (op : CanvasNode → CanvasNode) : NodePath → CanvasNode → CanvasNode
  | [], n => op n
  | idx :: rest, .gate kind cs => .gate kind (modifyListAt idx op rest cs)
  | _ :: _, leaf@(.leaf _) => leaf

/-- Apply `modifyAtPath` to the `idx`-th element of a child list. -/
def modifyListAt (idx : Nat) (op : CanvasNode → CanvasNode) (rest : NodePath) :
    List CanvasNode → List CanvasNode
  | [] => []
  | c :: cs =>
      match idx with
      | 0 => modifyAtPath op rest c :: cs
      | i + 1 => c :: modifyListAt i op rest cs

end

/-- Delete or unwrap the node at `path`. At root `[]`, unwraps unary `NOT` or `AFTER` if present. -/
def deleteAtPath (path : NodePath) (root : CanvasNode) : CanvasNode :=
  match path.reverse with
  | [] =>
      match root with
      | .gate .notGate [c] => c
      | .gate (.afterGate _) [c] => c
      | other => other
  | childIdx :: revParent =>
      modifyAtPath (deleteChildOrUnwrapOp childIdx) revParent.reverse root

end CanvasNode

namespace EditorState

/-- Ensure `selectedPath` still resolves after a deletion/edit; fall back to `[]` if needed. -/
def normalizeSelection (canvas : CanvasNode) (sel : NodePath) : NodePath :=
  if (canvas.nodeAt? sel).isSome then sel else []

/-- Update the policy of entry `pid` inside `savedPolicies`. -/
def syncSavedPolicyList (pid : String) (newPol : Policy) :
    List SavedPolicy → List SavedPolicy
  | [] => []
  | sp :: rest =>
      if sp.id == pid then { sp with policy := newPol } :: rest
      else sp :: syncSavedPolicyList pid newPol rest

/-- Rename entry `pid` inside `savedPolicies`. -/
def renameSavedPolicyList (pid newTitle : String) :
    List SavedPolicy → List SavedPolicy
  | [] => []
  | sp :: rest =>
      if sp.id == pid then { sp with title := newTitle } :: rest
      else sp :: renameSavedPolicyList pid newTitle rest

/-- Update the policy of entry `iid` inside `policyInstances`. -/
def syncInstanceList (iid : String) (newPol : Policy) :
    List PolicyInstance → List PolicyInstance
  | [] => []
  | inst :: rest =>
      if inst.id == iid then { inst with policy := newPol } :: rest
      else inst :: syncInstanceList iid newPol rest

/-- Rename entry `iid` inside `policyInstances`. -/
def renameInstanceList (iid newName : String) :
    List PolicyInstance → List PolicyInstance
  | [] => []
  | inst :: rest =>
      if inst.id == iid then { inst with name := newName } :: rest
      else inst :: renameInstanceList iid newName rest

/-- Extract the prescribed elapsed duration (in seconds, `≥ 1`) from a `Time` policy. -/
def extractElapsedMinutes : Policy → Nat
  | .atom (.time d) => max 1 d
  | .after d _ => max 1 d
  | _ => 86400

/-- Extract the prescribed elapsed duration (in seconds, `≥ 1`) from a `CanvasNode`. -/
def extractCanvasElapsedMinutes : CanvasNode → Nat
  | .leaf (.time d) => max 1 d
  | .gate (.afterGate d) _ => max 1 d
  | _ => 86400

/-- Update the duration `cleanD` of a `Time` `CanvasNode`: an `AFTER` gate with one child keeps
the child and gets the new delay; anything else becomes a `.time` leaf. -/
def setCanvasElapsedDuration (cleanD : Nat) : CanvasNode → CanvasNode
  | .gate (.afterGate _) [c] => .gate (.afterGate (max 1 cleanD)) [c]
  | _ => .leaf (.time (max 1 cleanD))

/-- Format a single-blob commitment `pid` name (`"Buyout Offer"`, `"Security Audit"`, etc.). -/
def lookupCommTitle (entries : List ExecKzgEntry) (pid : String) (z : Nat) : String :=
  let base := (entries.find? (·.id == pid)).map (·.displayName) |>.getD pid
  if z == 0 then base else s!"{base}[#{z}]"

/-- Human-readable label for a `Commitment` policy (`"Buyout Offer = 250"`,
`"Security Audit ≠ 0"`). -/
def describeCommitmentPolicy (entries : List ExecKzgEntry) : Policy → String
  | .atom (.kzg pid z y) => s!"{lookupCommTitle entries pid z} = {y}"
  | .not (.atom (.kzg pid z y)) => s!"{lookupCommTitle entries pid z} ≠ {y}"
  | _ => "Commitment Match"

/-- Short description of a trigger `Policy`, used to name a `Time` policy or a Time gate when no
name was typed. -/
def describeShortTrigger (oracles : List ExecOracleKey) (entries : List ExecKzgEntry)
    (hasVal : Bool := true) (zks : List WitnessPolyTemplate := [])
    (pws : List PublicWitnessTemplate := []) : Policy → String
  | .atom (.sig oid _) =>
      (oracles.find? (·.id == oid)).map ExecOracleKey.displayName |>.getD oid
  | .atom (.kzg pid z y) =>
      if hasVal then s!"{lookupCommTitle entries pid z} = {y}"
      else s!"{lookupCommTitle entries pid z} = ?"
  | .not (.atom (.kzg pid z y)) =>
      if hasVal then s!"{lookupCommTitle entries pid z} ≠ {y}"
      else s!"{lookupCommTitle entries pid z} ≠ ?"
  | .atom (.snark a2 a1 a0 y) => statementTitle zks pws (.snark a2 a1 a0 y)
  | .atom (.pubWitness k t) => statementTitle zks pws (.pubWitness k t)
  | _ => "event"

/-- Compute the display name for a `Time` policy or a Time gate `pol`. -/
def suggestTimelockName (oracles : List ExecOracleKey) (entries : List ExecKzgEntry)
    (insts : List PolicyInstance) (trigInstId : String) (pol : Policy)
    (hasVal : Bool := true) (zks : List WitnessPolyTemplate := [])
    (pws : List PublicWitnessTemplate := []) : String :=
  match pol with
  | .after d sub =>
      let dStr := formatDuration (max 1 d)
      match if trigInstId.isEmpty then none else insts.find? (·.id == trigInstId) with
      | some ti => s!"+{dStr} after {ti.name}"
      | none => s!"+{dStr} after {describeShortTrigger oracles entries hasVal zks pws sub}"
  | .atom (.time d) =>
      s!"Now + {formatDuration (max 1 d)}"
  | _ =>
      "Now + 24h"

/-- Suggest a clean default `PolicyInstance.name` when saving with an empty name input. -/
def suggestInstanceName (oracles : List ExecOracleKey) (entries : List ExecKzgEntry)
    (insts : List PolicyInstance) (trigInstId tplId tplTitle : String)
    (countForTpl : Nat) (pol : Policy) : String :=
  if tplId == "timelock" then
    suggestTimelockName oracles entries insts trigInstId pol
  else if tplId == "data_check" then
    describeCommitmentPolicy entries pol
  else if tplId == "single_sig" then
    match pol with
    | .atom (.sig oid _) =>
        (oracles.find? (·.id == oid)).map ExecOracleKey.displayName |>.getD oid
    | _ => s!"{tplTitle} #{countForTpl}"
  else
    s!"{tplTitle} #{countForTpl}"

/-- Record `path` as having an explicit user-entered target value. -/
def addEditedPath (path : NodePath) (ps : List NodePath) : List NodePath :=
  if ps.contains path then ps else ps ++ [path]

/-- Label of the policy open on `1. Lock Secret`, from the parameters chosen so far. -/
def describeLivePolicy (oracles : List ExecOracleKey) (entries : List ExecKzgEntry)
    (zkConstraints : List WitnessPolyTemplate)
    (pubWitnesses : List PublicWitnessTemplate)
    (insts : List PolicyInstance)
    (selectedFeeds editedPaths : List NodePath)
    (trigInstId tplId tplTitle : String) (pol : Policy) : String :=
  if tplId == "timelock" then
    if selectedFeeds.contains [] then
      suggestTimelockName oracles entries insts trigInstId pol false zkConstraints pubWitnesses
    else
      tplTitle
  else if tplId == "relative_time" then
    let hasDur := selectedFeeds.contains []
    let hasTrig := selectedFeeds.contains [0] || selectedFeeds.contains [0, 0]
    if hasDur && hasTrig then
      let hasTrigVal := editedPaths.contains [0] || editedPaths.contains [0, 0]
      suggestTimelockName oracles entries insts trigInstId pol hasTrigVal zkConstraints pubWitnesses
    else
      tplTitle
  else if tplId == "data_check" then
    if !(selectedFeeds.contains [] || selectedFeeds.contains [0]) then
      tplTitle
    else if editedPaths.contains [] || editedPaths.contains [0] then
      describeCommitmentPolicy entries pol
    else
      match pol with
      | .atom (.kzg pid _ _) =>
          let nm := (entries.find? (·.id == pid)).map ExecKzgEntry.displayName |>.getD pid
          s!"{nm} = ?"
      | .not (.atom (.kzg pid _ _)) =>
          let nm := (entries.find? (·.id == pid)).map ExecKzgEntry.displayName |>.getD pid
          s!"{nm} ≠ ?"
      | _ => tplTitle
  else if tplId == "single_sig" then
    if !(selectedFeeds.contains [] || selectedFeeds.contains [0]) then
      tplTitle
    else
      match pol with
      | .atom (.sig oid _) =>
          (oracles.find? (·.id == oid)).map ExecOracleKey.displayName |>.getD oid
      | _ => tplTitle
  else if tplId == "secret_proof" then
    if !selectedFeeds.contains [] then
      tplTitle
    else
      match pol with
      | .atom (.snark a2 a1 a0 y) =>
          match zkConstraints.find? (fun t ↦
            t.a2 == a2 && t.a1 == a1 && t.a0 == a0 && t.sampleY == y) with
          | some t => t.title
          | none => s!"({formatQuadPoly "w" a2 a1 a0})·G = {zkPointShort y}"
      | _ => tplTitle
  else if tplId == "pub_witness" then
    if !selectedFeeds.contains [] then
      tplTitle
    else
      match pol with
      | .atom (.pubWitness k t) =>
          match pubWitnesses.find? (fun p ↦ p.kind == k && p.target == t) with
          | some p => p.title
          | none => k.describe t
      | _ => tplTitle
  else
    tplTitle

/-- `describeLivePolicy` for the policy open on `Lock Secret`. -/
def livePolicySummary (s : EditorState) : String :=
  describeLivePolicy s.oracles s.kzgEntries s.zkConstraints s.pubWitnessEntries s.policyInstances
    s.selectedFeedPaths s.editedValuePaths s.elapsedTriggerInstId s.activePolicyId s.policyNameDraft
    s.canvas.toPolicy

/-- The canvas being edited on `1. Lock Secret` (`s.canvas`). -/
def curTimelockCanvas (s : EditorState) : CanvasNode :=
  s.canvas

/-- Put `newCanvas` on `1. Lock Secret` when the open policy is `timelock` (or `relative_time`, a
template that no longer exists); otherwise leave `s` unchanged. -/
def applyTimelockCanvasUpdate (s : EditorState) (newCanvas : CanvasNode)
    (newTrigInstId : String) : EditorState :=
  let pol' := newCanvas.toPolicy
  let autoName :=
    suggestTimelockName s.oracles s.kzgEntries s.policyInstances newTrigInstId pol'
      (zks := s.zkConstraints) (pws := s.pubWitnessEntries)
  if s.activePolicyId == "timelock" || s.activePolicyId == "relative_time" then
    let insts' :=
      if s.activeInstanceId.isEmpty then s.policyInstances
      else syncInstanceList s.activeInstanceId pol' s.policyInstances
    { s with
      elapsedTriggerInstId := newTrigInstId
      draftDirty := true
      canvas := newCanvas
      selectedPath := []
      policyInstances := insts'
      lockInstanceId := ""
      lockPolicyId := s.activePolicyId
      lockCanvas := newCanvas
      lockPolicyName := autoName }
  else
    s

/-- Apply a template structure update `c'` on `Lock Secret` in pure template mode
(`activeInstanceId = ""`), updating only the template in `savedPolicies` without mutating instances.

`editedValuePaths` is cleared: it marks leaves by their path, and after the structure changes a
path can point at a different leaf, which would then pass for "value already set". -/
def applyDesignerCanvas (s : EditorState) (c' : CanvasNode) (selHint : NodePath) : EditorState :=
  let pol' := c'.toPolicy
  let saved' := syncSavedPolicyList s.activePolicyId pol' s.savedPolicies
  { s with
    activeInstanceId := ""
    draftDirty := false
    canvas := c'
    selectedFeedPaths := []
    editedValuePaths := []
    selectedPath := normalizeSelection c' selHint
    savedPolicies := saved' }

/-- Issue append-only Timestamp Log inclusion receipts at round `r0` for any verified attestations
in `bul` not yet recorded in `incLog`. -/
def syncInclusionReceipts (oracles : List ExecOracleKey)
    (kzgParams : ExecKzgPublicParams) (kzgEntries : List ExecKzgEntry)
    (bul : List ExecAttestation) (incLog : List ExecInclusionReceipt)
    (r0 : Nat) : List ExecInclusionReceipt :=
  bul.foldl (fun acc att ↦
    if acc.any (fun r ↦ r.lit == att.lit) then acc
    else
      match execIssueInclusionReceipt oracles kzgParams kzgEntries att r0 with
      | some recp => acc ++ [recp]
      | none => acc) incLog

/-- Collect all distinct NNF leaf `SignedLit`s referenced across all sealed entries on `ledger`. -/
def allLedgerSignedLits (entries : List LedgerEntry) : List SignedLit :=
  entries.foldl (fun acc e ↦
    e.blob.policy.toNNF.leafLiterals.foldl
      (fun acc2 l ↦ if acc2.contains l then acc2 else acc2 ++ [l]) acc) []

/-- Collect the distinct base `EventAtom`s named by the policies on `ledger`, with outer `.after`
shifts removed. `emitKzgForOpenedVars` uses it to find the `.kzg` atoms, including those under a
waiting period. -/
def allLedgerAtoms (entries : List LedgerEntry) : List EventAtom :=
  entries.foldl (fun acc e ↦
    let ats := (CanvasNode.ofPolicy e.blob.policy).distinctAtoms.map EventAtom.baseAtom
    ats.foldl (fun acc2 a ↦ if acc2.contains a then acc2 else acc2 ++ [a]) acc) []

/-- Single pass evaluating pending `{ atom := .after anchor delta, expected }` relative timelock
leaves via `execStatelessAfterBridge` whenever an inclusion receipt `recp ∈ incLog` for
`{ atom := anchor, expected }` and current beacon signature `σ_{currentRound}` satisfy
`recp.round + delta ≤ currentRound`. -/
def emitAfterAttestationsPass (oracles : List ExecOracleKey)
    (kzgParams : ExecKzgPublicParams) (kzgEntries : List ExecKzgEntry)
    (bul : List ExecAttestation) (incLog : List ExecInclusionReceipt)
    (targetLits : List SignedLit) (currentRound : Nat)
    (describe : SignedLit → String := fun l ↦ l.prettyHuman) :
    List ExecAttestation × List ExecInclusionReceipt × List String :=
  match bul.find? (fun a ↦ a.lit == { atom := .time currentRound, expected := true }) with
  | none => (bul, incLog, [])
  | some beaconAtt =>
      targetLits.foldl (fun (curBul, curInc, logs) lit ↦
        match lit.atom with
        | .after anchor delta =>
            if curBul.any (fun att ↦ att.lit == lit) then (curBul, curInc, logs)
            else
              let anchorLit : SignedLit := { atom := anchor, expected := lit.expected }
              match curInc.find? (fun r ↦ r.lit == anchorLit) with
              | none => (curBul, curInc, logs)
              | some recp =>
                  -- While the delay runs the bridge refuses, but only after four pairings: skip it.
                  if currentRound < recp.round + delta then (curBul, curInc, logs)
                  else
                    match execStatelessAfterBridge oracles anchorLit delta recp currentRound
                        beaconAtt with
                    | none => (curBul, curInc, logs)
                    | some att =>
                        let bulNext := curBul ++ [att]
                        let incNext :=
                          syncInclusionReceipts oracles kzgParams kzgEntries bulNext curInc
                            currentRound
                        (bulNext, incNext,
                          logs ++
                            [s!"{formatDuration delta} have passed since: {describe anchorLit}."])
        | _ => (curBul, curInc, logs)) (bul, incLog, [])

/-- Three passes of `emitAfterAttestationsPass`, each working on the attestations and receipts
left by the one before. It does not iterate to a fixed point. -/
def emitAfterAttestations (oracles : List ExecOracleKey)
    (kzgParams : ExecKzgPublicParams) (kzgEntries : List ExecKzgEntry)
    (bul : List ExecAttestation) (incLog : List ExecInclusionReceipt)
    (targetLits : List SignedLit) (currentRound : Nat)
    (describe : SignedLit → String := fun l ↦ l.prettyHuman) :
    List ExecAttestation × List ExecInclusionReceipt × List String :=
  let (b1, i1, l1) :=
    emitAfterAttestationsPass oracles kzgParams kzgEntries bul incLog targetLits currentRound
      describe
  let (b2, i2, l2) :=
    emitAfterAttestationsPass oracles kzgParams kzgEntries b1 i1 targetLits currentRound describe
  let (b3, i3, l3) :=
    emitAfterAttestationsPass oracles kzgParams kzgEntries b2 i2 targetLits currentRound describe
  (b3, i3, l1 ++ l2 ++ l3)

/-- Whether `emitAfterAttestations` can attest a relative-time condition at round `currentRound`,
and so needs the beacon signature `σ_{currentRound}`: some literal
`{ atom := .after anchor delta, expected }` in `targetLits` is not on `bul` yet, and its trigger
`{ atom := anchor, expected }` has a receipt on `incLog` at least `delta` rounds old, or
`delta = 0` (a receipt issued in the same step is then old enough). Receipts issued in the same
step are at round `currentRound`, so when this is `false` no condition can be attested. -/
def afterConditionDue (bul : List ExecAttestation) (incLog : List ExecInclusionReceipt)
    (targetLits : List SignedLit) (currentRound : Nat) : Bool :=
  targetLits.any fun lit ↦
    match lit.atom with
    | .after anchor delta =>
        !bul.any (·.lit == lit) &&
          (delta == 0 || incLog.any fun r ↦
            r.lit == { atom := anchor, expected := lit.expected } &&
              r.round + delta ≤ currentRound)
    | _ => false

/-- Collect all concrete `.time ep` timestamps referenced across sealed entries on `ledger`
(including inside `.after`). -/
def allLedgerTimeRounds (entries : List LedgerEntry) : List Nat :=
  (allLedgerSignedLits entries).filterMap fun l ↦
    match l.atom.baseAtom with
    | .time ep => some ep
    | _ => none

/-- Time-beacon signatures up to `currentRound`. The beacon is the server: it signs a round number
with the demo key of `timeBeaconId` (`execBeaconSignRound`). This adds to `existingBul` the
signature for `currentRound` (unless `publishCurrent = false` or `currentRound = 0`) and for each
round `r` in `archiveQueries` with `1 ≤ r ≤ currentRound`, skipping rounds already signed. Past
rounds are signed on request, not read from an archive. Signing a round and issuing its inclusion
receipt take two pairings and several scalar multiplications, so a caller passes
`publishCurrent = false` when nothing on the Ledger can use the signature for `currentRound`. -/
def emitBeaconArchiveUpTo (oracles : List ExecOracleKey)
    (existingBul : List ExecAttestation) (archiveQueries : List Nat) (currentRound : Nat)
    (publishCurrent : Bool := true) : List ExecAttestation :=
  let rounds :=
    ((if publishCurrent && currentRound > 0 then [currentRound] else []) ++
      archiveQueries.filter (fun r ↦ r > 0 && r ≤ currentRound)).foldl
      (fun acc r ↦ if acc.contains r then acc else acc ++ [r]) []
  let fresh := rounds.filterMap fun r ↦
    let already := existingBul.any (fun att ↦ att.lit.atom == .time r && att.lit.expected)
    if already then none else execBeaconSignRound oracles r
  existingBul ++ fresh

/-- Propagate KZG 1-pt / 2-pt Bézout opening proofs to any ledger `.kzg pid z y` atom whose
underlying commitment variable `(pid, z)` has already been publicly opened on `bul`. -/
def emitKzgForOpenedVars (kzgParams : ExecKzgPublicParams) (kzgEntries : List ExecKzgEntry)
    (bul : List ExecAttestation) (entries : List LedgerEntry) : List ExecAttestation :=
  (allLedgerAtoms entries).foldl (fun acc atom ↦
    match atom with
    | .kzg pid z y =>
        let varOpened := acc.any (fun a ↦
          match a.lit.atom with
          | .kzg p idx _ => p == pid && idx == z
          | _ => false)
        let exactExists := acc.any (fun a ↦ a.lit.atom == atom)
        if !varOpened || exactExists then acc
        else
          match kzgEntries.find? (fun e ↦ e.id == pid) with
          | none => acc
          | some entry =>
              let (lit, wit) := execProveKzgOpening kzgParams entry z y
              acc ++ [{ lit := lit, witness := wit }]
    | _ => acc) bul

/-- For every entry of `entries` that is still locked, try `execDisclose` against `bulletin`; when
it returns a proof that `execVerifyDisclosure` accepts, store the proof and mark the entry
unlocked at time `t`. -/
def reconcileLedger (oracles : List ExecOracleKey)
    (kzgParams : ExecKzgPublicParams) (kzgEntries : List ExecKzgEntry)
    (bulletin : List ExecAttestation) (t : Nat)
    (entries : List LedgerEntry) : List LedgerEntry :=
  entries.map fun e ↦
    match e.unlockedProof? with
    | some _ => e
    | none =>
        match execDisclose oracles kzgParams kzgEntries e.blob bulletin with
        | none => e
        | some proof =>
            let ok := execVerifyDisclosure oracles kzgParams kzgEntries e.blob proof
            if ok then
              { e with unlockedProof? := some proof, verified := true, unlockedAt? := some t }
            else e

/-- How many activity lines the shared world keeps (newest first). -/
def worldLogCap : Nat := 40

/-- One activity line for each secret that is unlocked in `after` and was not in `before`. -/
def unlockLogLines (before after : List LedgerEntry) : List String :=
  after.filterMap fun e ↦
    let wasUnlocked :=
      before.any (fun b ↦ b.blob.blobId == e.blob.blobId && b.unlockedProof?.isSome)
    if e.unlockedProof?.isSome && !wasUnlocked then some s!"{e.secretName} unlocked." else none

/-- Name of the secret stored under blob id `blobId` (`""` when there is none). A signature is
bound to one secret through this id. -/
def secretNameByBlob (ledger : List LedgerEntry) (blobId : String) : String :=
  match ledger.find? (·.blob.blobId == blobId) with
  | some e => e.secretName
  | none => ""

/-- Apply one `WorldEvent` to the bulletin and `revealedWitnesses`. An event whose atom is already
attested, either way, is ignored, so this function never adds a second outcome for an atom. A
signature is made with the authority's stored key; a proof, a revealed witness or a no-answer
claim is checked by its bridge; a commitment opening is computed from the stored polynomial. The
log lines are plain sentences: `titleOf` names a private-proof or public-witness statement by its
chain entry title, and `secretNameOf` names the secret a signature is bound to (`""` if unknown).
-/
def applyWorldEvent (oracles : List ExecOracleKey)
    (kzgParams : ExecKzgPublicParams) (kzgEntries : List ExecKzgEntry)
    (titleOf : EventAtom → String) (secretNameOf : String → String)
    (acc : List ExecAttestation × List (EventAtom × Nat) × List String)
    (ev : WorldEvent) :
    List ExecAttestation × List (EventAtom × Nat) × List String :=
  let (bul, revWits, logs) := acc
  match ev with
  | .sigEvent oid tag expected =>
      let atom : EventAtom := .sig oid tag
      if bul.any (fun a ↦ a.lit.atom == atom) then (bul, revWits, logs)
      else
        match oracles.find? (fun o ↦ o.id == oid) with
        | none => (bul, revWits, logs)
        | some o =>
            let sk := o.simSecretKey?.getD 1
            let lit : SignedLit := { atom := atom, expected := expected }
            let bul' := bul ++ [{ lit := lit, witness := [execBlsSign sk lit] }]
            let verb := if expected then "signed" else "declined"
            let secretName := secretNameOf tag
            let what := if secretName.isEmpty then s!"“{tag}”" else s!"for {secretName}"
            (bul', revWits, logs ++ [s!"{plainAuthorityName o.displayName} {verb} {what}."])
  | .snarkPos a2 a1 a0 y zkProof =>
      let atom : EventAtom := .snark a2 a1 a0 y
      if bul.any (fun a ↦ a.lit.atom == atom) then (bul, revWits, logs)
      else
        match execStatelessSnarkBridgePos oracles a2 a1 a0 y zkProof with
        | none => (bul, revWits, logs)
        | some att =>
            (bul ++ [att], revWits,
              logs ++ [s!"{titleOf atom} proven. The secret behind it stays private."])
  | .pubWitnessPos kind target w =>
      let atom : EventAtom := .pubWitness kind target
      if bul.any (fun a ↦ a.lit.atom == atom) then (bul, revWits, logs)
      else
        match execStatelessPubWitnessPos oracles kind target w with
        | none => (bul, revWits, logs)
        | some att =>
            let verb := if kind == .hashLock then "revealed" else "solved"
            (bul ++ [att], revWits ++ [(atom, w)],
              logs ++ [s!"{titleOf atom} {verb}: {revealedText kind w}"])
  | .pubWitnessNeg kind target =>
      let atom : EventAtom := .pubWitness kind target
      if bul.any (fun a ↦ a.lit.atom == atom) then (bul, revWits, logs)
      else
        match execStatelessPubWitnessNeg oracles kind target with
        | none => (bul, revWits, logs)
        | some att =>
            (bul ++ [att], revWits,
              logs ++ [s!"{titleOf atom} can never be solved: no answer exists."])
  | .kzgEvent pid z y =>
      let atom : EventAtom := .kzg pid z y
      if bul.any (fun a ↦ a.lit.atom == atom) then (bul, revWits, logs)
      else
        match kzgEntries.find? (fun e ↦ e.id == pid) with
        | none => (bul, revWits, logs)
        | some entry =>
            let actual := evalPolyModQ entry.proverCoeffs (z % ss512Q)
            let (lit, wit) := execProveKzgOpening kzgParams entry z y
            let slot :=
              if z == 0 then entry.displayName else s!"{entry.displayName} (value {z + 1})"
            (bul ++ [{ lit := lit, witness := wit }], revWits,
              logs ++ [s!"{slot} opened: {actual}."])

/-- Advance the clock of `s` by `deltaMinutes` seconds (at least 1; the parameter counts seconds,
despite its name), to `t'`: apply `events`, sign the time-beacon round `t'`, issue Timestamp Log
receipts for new attestations, attest the relative-time conditions that are due, and unlock the
secrets whose policy is now met. When `quiet` is `true`, no clock headline is logged, and beacon
signatures and receipts for rounds that no secret names are dropped, so the bulletin does not grow
by one entry per second. The round `t'` is then signed only when something can use it (a time
condition at `t'`, or `afterConditionDue`), since the next quiet step drops it otherwise. -/
def applyWorldStepBy (s : EditorState) (deltaMinutes : Nat) (events : List WorldEvent)
    (quiet : Bool := false) : EditorState :=
  let dt := max 1 deltaMinutes
  let t' := s.currentTime + dt
  let refTimes := allLedgerTimeRounds s.ledger
  let ledgerLits := allLedgerSignedLits s.ledger
  let keepTimeLit (l : SignedLit) : Bool :=
    match l.atom with
    | .time r => r == t' || refTimes.contains r
    | _ => true
  let baseBul :=
    if quiet then s.bulletin.filter (fun a ↦ keepTimeLit a.lit) else s.bulletin
  let baseInc :=
    if quiet then s.inclusionLog.filter (fun r ↦ keepTimeLit r.lit) else s.inclusionLog
  let (bulWithEvs, revWits', evLogs) :=
    events.foldl
      (applyWorldEvent s.oracles s.kzgParams s.kzgEntries
        (statementTitle s.zkConstraints s.pubWitnessEntries) (secretNameByBlob s.ledger))
      (baseBul, s.revealedWitnesses, [])
  let publishNow := !quiet || afterConditionDue bulWithEvs baseInc ledgerLits t'
  let bulAfterBeacon :=
    emitBeaconArchiveUpTo s.oracles bulWithEvs refTimes t' publishNow
  let incAfterEvs :=
    syncInclusionReceipts s.oracles s.kzgParams s.kzgEntries bulAfterBeacon baseInc t'
  let (bul', inc', afterLogs) :=
    emitAfterAttestations s.oracles s.kzgParams s.kzgEntries bulAfterBeacon incAfterEvs
      ledgerLits t'
      (plainLit s.oracles s.kzgEntries s.zkConstraints s.pubWitnessEntries)
  let beaconHeadline := s!"Clock advanced {formatDuration dt}, to {formatBeaconFriendly t'}."
  let allEvLogs := afterLogs ++ evLogs
  let tickLogs :=
    if quiet then allEvLogs
    else if allEvLogs.isEmpty then [beaconHeadline]
    else beaconHeadline :: allEvLogs
  let entries' := reconcileLedger s.oracles s.kzgParams s.kzgEntries bul' t' s.ledger
  let log' := (unlockLogLines s.ledger entries' ++ tickLogs ++ s.worldLog).take worldLogCap
  { s with
    currentTime := t'
    bulletin := bul'
    inclusionLog := inc'
    revealedWitnesses := revWits'
    worldLog := log'
    ledger := entries' }

/-- Title and coefficients `(title, a₂, a₁, a₀)` of the private code entry that
`registerZkConstraint rawTitle a2 a1 a0 _` adds to `s`. Coefficients are reduced mod `q`; `0 0 0`
asks for coefficients derived from the entry's number and title; a constant polynomial gets
`a₂ = 1`. The server calls this before registering, because the holder's number is made from the
code together with the coefficients (`codeToZkScalar`). Feeding the result back in returns it
unchanged. -/
def nextZkEntry (s : EditorState) (rawTitle : String) (a2 a1 a0 : Nat) :
    String × Nat × Nat × Nat :=
  let nextIdx := s.zkConstraints.length + 1
  let cleanTitle :=
    if rawTitle.trimAscii.isEmpty then s!"Private Code #{nextIdx}"
    else rawTitle.trimAscii.toString
  let a2q := a2 % ss512Q
  let a1q := a1 % ss512Q
  let a0q := a0 % ss512Q
  if a2q == 0 && a1q == 0 && a0q == 0 then
    let h := Sha256.sha256 s!"ConDiS.ZKConstraint|{nextIdx}:{cleanTitle}".toUTF8
    (cleanTitle, (h[0]!.toNat % 7) + 1, (h[1]!.toNat % 97) + 3,
      ((h[2]!.toNat * 256 + h[3]!.toNat) % 9000) + 101)
  else
    (cleanTitle, if a2q == 0 && a1q == 0 then 1 else a2q, a1q, a0q)

/-- Pure MVU transition function `EditorState → UIAction → EditorState`. -/
def update (s : EditorState) (act : UIAction) : EditorState :=
  match act with
  | .setTab tab =>
      let clamped := if tab ≤ 1 then 1 else 2
      { s with activeTab := clamped }
  | .selectSavedPolicy pid =>
      match s.savedPolicies.find? (fun p ↦ p.id == pid) with
      | none => s
      | some sp =>
          let c := CanvasNode.ofPolicy sp.policy
          { s with
            activeTab := 1
            activePolicyId := sp.id
            activeInstanceId := ""
            policyNameDraft := sp.title
            structureMode := false
            draftDirty := false
            selectedFeedPaths := []
            editedValuePaths := []
            elapsedTriggerInstId := ""
            lockInstanceId := ""
            lockPolicyId := sp.id
            lockPolicyName := sp.title
            lockCanvas := c
            canvas := c
            selectedPath := []
            editingOpen := true }
  | .createNewPolicy rawTitle =>
      let idx := s.nextCustomIdx
      let cleanTitle :=
        if rawTitle.trimAscii.isEmpty then s!"Custom Policy {idx}"
        else rawTitle.trimAscii.toString
      let newId := s!"custom_{idx}"
      let newSp : SavedPolicy := {
        id := newId
        title := cleanTitle
        policy := defaultNewPolicy
        isCustom := true
      }
      let c := CanvasNode.ofPolicy defaultNewPolicy
      { s with
        activeTab := 1
        savedPolicies := s.savedPolicies ++ [newSp]
        nextCustomIdx := idx + 1
        activePolicyId := newId
        activeInstanceId := ""
        policyNameDraft := cleanTitle
        structureMode := true
        draftDirty := false
        selectedFeedPaths := []
        editedValuePaths := []
        elapsedTriggerInstId := ""
        lockInstanceId := ""
        lockPolicyId := newId
        lockPolicyName := cleanTitle
        lockCanvas := c
        canvas := c
        selectedPath := []
        editingOpen := true }
  | .renameActivePolicy rawTitle =>
      let cleanTitle :=
        if rawTitle.trimAscii.isEmpty then s.policyNameDraft
        else rawTitle.trimAscii.toString
      let saved' := renameSavedPolicyList s.activePolicyId cleanTitle s.savedPolicies
      { s with
        policyNameDraft := cleanTitle
        savedPolicies := saved' }
  | .toggleStructureMode =>
      if s.structureMode then
        { s with structureMode := false, selectedPath := [] }
      else
        match s.savedPolicies.find? (fun p ↦ p.id == s.activePolicyId) with
        | some sp =>
            { s with
              activeInstanceId := ""
              structureMode := true
              draftDirty := false
              selectedFeedPaths := []
              editedValuePaths := []
              canvas := CanvasNode.ofPolicy sp.policy
              selectedPath := []
              editingOpen := true }
        | none =>
            { s with
              activeInstanceId := ""
              structureMode := true
              draftDirty := false
              selectedFeedPaths := []
              editedValuePaths := []
              selectedPath := []
              editingOpen := true }
  | .selectPolicyInstance iid =>
      if iid.isEmpty || iid == s.activeInstanceId then
        match s.savedPolicies.find? (fun p ↦ p.id == s.activePolicyId) with
        | some sp =>
            { s with
              activeTab := 1
              activeInstanceId := ""
              policyNameDraft := sp.title
              structureMode := false
              draftDirty := false
              elapsedTriggerInstId := ""
              canvas := CanvasNode.ofPolicy sp.policy
              selectedPath := [] }
        | none =>
            { s with
              activeTab := 1
              activeInstanceId := ""
              structureMode := false
              draftDirty := false
              elapsedTriggerInstId := ""
              selectedPath := [] }
      else
        match s.policyInstances.find? (fun i ↦ i.id == iid) with
        | none => s
        | some inst =>
            let tplTitle :=
              (s.savedPolicies.find? (·.id == inst.templateId)).map SavedPolicy.title
                |>.getD s.policyNameDraft
            let c := CanvasNode.ofPolicy inst.policy
            let matchedTrigId :=
              match inst.policy with
              | .after _ sub =>
                  (s.policyInstances.find?
                    (fun ti ↦ ti.templateId != "timelock" && ti.policy == sub)).map
                      PolicyInstance.id |>.getD ""
              | _ => ""
            { s with
              activeTab := 1
              activePolicyId := inst.templateId
              activeInstanceId := inst.id
              policyNameDraft := tplTitle
              structureMode := false
              draftDirty := true
              elapsedTriggerInstId := matchedTrigId
              canvas := c
              selectedPath := [] }
  | .createPolicyInstance rawName =>
      let idx := s.nextCustomIdx
      let countForTpl :=
        (s.policyInstances.filter (fun i ↦ i.templateId == s.activePolicyId)).length + 1
      let baseCanvas := s.canvas
      let basePol := baseCanvas.toPolicy
      let cleanName :=
        if rawName.trimAscii.isEmpty then
          suggestInstanceName s.oracles s.kzgEntries s.policyInstances s.elapsedTriggerInstId
            s.activePolicyId s.policyNameDraft countForTpl basePol
        else rawName.trimAscii.toString
      let newInstId := s!"inst_custom_{idx}"
      let newInst : PolicyInstance := {
        id := newInstId
        templateId := s.activePolicyId
        name := cleanName
        policy := basePol
      }
      { s with
        policyInstances := s.policyInstances ++ [newInst]
        nextCustomIdx := idx + 1
        activeInstanceId := newInstId
        structureMode := false
        draftDirty := true
        canvas := baseCanvas
        selectedPath := []
        lockInstanceId := newInstId
        lockPolicyId := s.activePolicyId
        lockPolicyName := cleanName
        lockCanvas := baseCanvas }
  | .renamePolicyInstance rawName =>
      if s.activeInstanceId.isEmpty then s
      else
        let cleanName := rawName.trimAscii.toString
        let pol' := s.canvas.toPolicy
        let synced := syncInstanceList s.activeInstanceId pol' s.policyInstances
        let insts' :=
          if cleanName.isEmpty then synced
          else renameInstanceList s.activeInstanceId cleanName synced
        let lockName' :=
          if s.lockInstanceId == s.activeInstanceId && !cleanName.isEmpty then cleanName
          else s.lockPolicyName
        let lockC' :=
          if s.lockInstanceId == s.activeInstanceId then s.canvas else s.lockCanvas
        { s with
          policyInstances := insts'
          lockPolicyName := lockName'
          lockCanvas := lockC' }
  | .updateInstanceLeaf path atom =>
      let c' := s.canvas.modifyAtPath (CanvasNode.editLeafAtomOp atom) path
      let pol' := c'.toPolicy
      let insts' :=
        if s.activeInstanceId.isEmpty then s.policyInstances
        else syncInstanceList s.activeInstanceId pol' s.policyInstances
      let lockC' :=
        if s.lockInstanceId.isEmpty ||
            (!s.activeInstanceId.isEmpty && s.lockInstanceId == s.activeInstanceId) then c'
        else s.lockCanvas
      let feeds' := addEditedPath path s.selectedFeedPaths
      let edited' :=
        match atom with
        | .kzg _ _ _ | .pubWitness _ _ => addEditedPath path s.editedValuePaths
        | _ => s.editedValuePaths
      { s with
        canvas := c'
        draftDirty := true
        selectedFeedPaths := feeds'
        editedValuePaths := edited'
        selectedPath := normalizeSelection c' path
        policyInstances := insts'
        lockCanvas := lockC' }
  | .updateInstanceAfter path deltaHours =>
      let c' := s.canvas.modifyAtPath (CanvasNode.editAfterDelayOp deltaHours) path
      let pol' := c'.toPolicy
      let insts' :=
        if s.activeInstanceId.isEmpty then s.policyInstances
        else syncInstanceList s.activeInstanceId pol' s.policyInstances
      let lockC' :=
        if s.lockInstanceId.isEmpty ||
            (!s.activeInstanceId.isEmpty && s.lockInstanceId == s.activeInstanceId) then c'
        else s.lockCanvas
      { s with
        canvas := c'
        draftDirty := true
        selectedFeedPaths := addEditedPath path s.selectedFeedPaths
        selectedPath := normalizeSelection c' path
        policyInstances := insts'
        lockCanvas := lockC' }
  | .setElapsedDuration deltaMinutes =>
      let cleanD := max 1 deltaMinutes
      let c' := setCanvasElapsedDuration cleanD s.curTimelockCanvas
      let sMarked := { s with selectedFeedPaths := addEditedPath [] s.selectedFeedPaths }
      applyTimelockCanvasUpdate sMarked c' s.elapsedTriggerInstId
  | .setElapsedTriggerType tplId =>
      let d := extractCanvasElapsedMinutes s.curTimelockCanvas
      let kept := if s.selectedFeedPaths.contains [] then [[]] else []
      let sClean := { s with selectedFeedPaths := kept, editedValuePaths := [] }
      if tplId.isEmpty || tplId == "timelock" then
        if s.activePolicyId == "relative_time" then
          applyTimelockCanvasUpdate sClean (.gate (.afterGate d) [.leaf (.sig "pk1" blobScopeTag)]) ""
        else
          applyTimelockCanvasUpdate sClean (.leaf (.time d)) ""
      else if tplId == "single_sig" then
        applyTimelockCanvasUpdate sClean (.gate (.afterGate d) [.leaf (.sig "pk1" blobScopeTag)]) ""
      else if tplId == "data_check" then
        applyTimelockCanvasUpdate sClean (.gate (.afterGate d) [.leaf (.kzg "trial" 0 0)]) ""
      else if tplId == "secret_proof" then
        applyTimelockCanvasUpdate sClean
          (.gate (.afterGate d) [.leaf defaultZkAtom]) ""
      else if tplId == "pub_witness" then
        applyTimelockCanvasUpdate sClean
          (.gate (.afterGate d) [.leaf defaultPwAtom]) ""
      else
        let cand? :=
          if tplId == "saved_inst" then
            s.policyInstances.find? (fun i ↦ i.templateId != "timelock")
          else
            s.policyInstances.find?
              (fun i ↦ i.templateId == tplId && i.templateId != "timelock")
        match cand? with
        | some ti =>
            applyTimelockCanvasUpdate sClean
              (.gate (.afterGate d) [CanvasNode.ofPolicy ti.policy]) ti.id
        | none =>
            applyTimelockCanvasUpdate sClean (.leaf (.time d)) ""
  | .setElapsedTriggerInstance trigInstId =>
      let d := extractCanvasElapsedMinutes s.curTimelockCanvas
      if trigInstId.isEmpty then
        applyTimelockCanvasUpdate s (.leaf (.time d)) ""
      else
        match s.policyInstances.find?
            (fun i ↦ i.id == trigInstId && i.templateId != "timelock") with
        | some ti =>
            applyTimelockCanvasUpdate s
              (.gate (.afterGate d) [CanvasNode.ofPolicy ti.policy]) ti.id
        | none =>
            applyTimelockCanvasUpdate s (.leaf (.time d)) ""
  | .setElapsedTriggerAtom atom negated =>
      let d := extractCanvasElapsedMinutes s.curTimelockCanvas
      let useNeg := negated && match atom with | .time _ => false | _ => true
      let evNode : CanvasNode :=
        if useNeg then .gate .notGate [.leaf atom] else .leaf atom
      let feeds' := addEditedPath [0, 0] (addEditedPath [0] s.selectedFeedPaths)
      let sEdited :=
        match atom with
        | .kzg _ _ _ | .pubWitness _ _ =>
            { s with
              selectedFeedPaths := feeds'
              editedValuePaths := addEditedPath [0, 0] (addEditedPath [0] s.editedValuePaths) }
        | _ =>
            { s with selectedFeedPaths := feeds' }
      applyTimelockCanvasUpdate sEdited (.gate (.afterGate d) [evNode]) ""
  | .usePolicyToLock =>
      match s.policyInstances.find? (fun i ↦ i.id == s.activeInstanceId) with
      | some inst =>
          { s with
            activeTab := 1
            lockInstanceId := inst.id
            lockPolicyId := inst.templateId
            lockPolicyName := inst.name
            lockCanvas := CanvasNode.ofPolicy inst.policy }
      | none =>
          if s.activePolicyId == "data_check" then
            { s with
              activeTab := 1
              structureMode := false
              lockInstanceId := ""
              lockPolicyId := "data_check"
              lockPolicyName := describeCommitmentPolicy s.kzgEntries s.canvas.toPolicy
              lockCanvas := s.canvas }
          else
            let idx := s.nextCustomIdx
            let countForTpl :=
              (s.policyInstances.filter (fun i ↦ i.templateId == s.activePolicyId)).length + 1
            let basePol := s.canvas.toPolicy
            let instName :=
              suggestInstanceName s.oracles s.kzgEntries s.policyInstances s.elapsedTriggerInstId
                s.activePolicyId s.policyNameDraft countForTpl basePol
            let newInstId := s!"inst_custom_{idx}"
            let newInst : PolicyInstance := {
              id := newInstId
              templateId := s.activePolicyId
              name := instName
              policy := basePol
            }
            { s with
              activeTab := 1
              policyInstances := s.policyInstances ++ [newInst]
              nextCustomIdx := idx + 1
              activeInstanceId := newInstId
              structureMode := false
              draftDirty := true
              lockInstanceId := newInstId
              lockPolicyId := s.activePolicyId
              lockPolicyName := instName
              lockCanvas := s.canvas }
  | .selectNode path =>
      { s with selectedPath := normalizeSelection s.canvas path, editingOpen := true }
  | .closeEditor =>
      { s with editingOpen := false }
  | .addChildLeaf path =>
      let c' := s.canvas.modifyAtPath CanvasNode.addChildOp path
      applyDesignerCanvas s c' path
  | .addTimeChild path =>
      let c' := s.canvas.modifyAtPath CanvasNode.addTimeChildOp path
      applyDesignerCanvas s c' path
  | .addSnarkChild path =>
      let c' := s.canvas.modifyAtPath CanvasNode.addSnarkChildOp path
      applyDesignerCanvas s c' path
  | .addPubWitnessChild path =>
      let c' := s.canvas.modifyAtPath CanvasNode.addPubWitnessChildOp path
      applyDesignerCanvas s c' path
  | .addKzgChild path =>
      let c' := s.canvas.modifyAtPath CanvasNode.addKzgChildOp path
      applyDesignerCanvas s c' path
  | .setGateKind path kind =>
      let c' := s.canvas.modifyAtPath (CanvasNode.setGateKindOp kind) path
      applyDesignerCanvas s c' path
  | .adjustThreshold path delta =>
      let c' := s.canvas.modifyAtPath (CanvasNode.adjustThresholdOp delta) path
      applyDesignerCanvas s c' path
  | .wrapNode path kind =>
      let c' := s.canvas.modifyAtPath (CanvasNode.wrapNodeOp kind) path
      applyDesignerCanvas s c' path
  | .wrapWithTime path =>
      let c' := s.canvas.modifyAtPath CanvasNode.wrapWithTimeOp path
      applyDesignerCanvas s c' path
  | .deleteNode path =>
      let c' := s.canvas.deleteAtPath path
      applyDesignerCanvas s c' path.dropLast
  | .updateLeaf path atom =>
      let c' := s.canvas.modifyAtPath (CanvasNode.editLeafAtomOp atom) path
      applyDesignerCanvas s c' path
  | .selectSecretInstance iid =>
      match s.policyInstances.find? (fun i ↦ i.id == iid) with
      | none => s
      | some inst =>
          let matchedTrigId :=
            match inst.policy with
            | .after _ sub =>
                (s.policyInstances.find?
                  (fun ti ↦ ti.templateId != "timelock" && ti.policy == sub)).map
                    PolicyInstance.id |>.getD ""
            | _ => ""
          { s with
            activeTab := 2
            elapsedTriggerInstId := matchedTrigId
            lockInstanceId := inst.id
            lockPolicyId := inst.templateId
            lockPolicyName := inst.name
            lockCanvas := CanvasNode.ofPolicy inst.policy }
  | .selectLockPolicy pid =>
      match s.savedPolicies.find? (fun p ↦ p.id == pid) with
      | none => s
      | some sp =>
          match s.policyInstances.find? (fun i ↦ i.templateId == sp.id) with
          | some inst =>
              { s with
                activeTab := 2
                lockInstanceId := inst.id
                lockPolicyId := sp.id
                lockPolicyName := inst.name
                lockCanvas := CanvasNode.ofPolicy inst.policy }
          | none =>
              { s with
                activeTab := 2
                lockPolicyId := sp.id
                lockPolicyName := sp.title
                lockCanvas := CanvasNode.ofPolicy sp.policy }
  | .instantiateLockLeaf path atom =>
      let lc' := s.lockCanvas.modifyAtPath (CanvasNode.editLeafAtomOp atom) path
      { s with lockCanvas := lc' }
  | .instantiateLockAfter path deltaHours =>
      let lc' := s.lockCanvas.modifyAtPath (CanvasNode.editAfterDelayOp deltaHours) path
      { s with lockCanvas := lc' }
  | .setSecretNameDraft nm =>
      { s with secretNameDraft := nm }
  | .setSecretDraft txt =>
      { s with secretDraft := txt }
  | .sealSecret coins =>
      let nextNum := s.ledger.length + 1
      let secName :=
        if s.secretNameDraft.trimAscii.isEmpty then s!"Secret #{nextNum}"
        else s.secretNameDraft.trimAscii.toString
      let secStr :=
        if s.secretDraft.trimAscii.isEmpty then s!"secret-payload-{nextNum}"
        else s.secretDraft
      let useExplicitInst := !s.lockInstanceId.isEmpty
      let activeCanvas := if useExplicitInst then s.lockCanvas else s.canvas
      let polLabel :=
        if useExplicitInst then s.lockPolicyName
        else
          describeLivePolicy s.oracles s.kzgEntries s.zkConstraints s.pubWitnessEntries
            s.policyInstances [[], [0], [0, 0]] [[], [0], [0, 0]]
            s.elapsedTriggerInstId s.activePolicyId s.policyNameDraft activeCanvas.toPolicy
      let lockedPol := activeCanvas.toPolicy.resolveNow s.currentTime
      match execDepositWithCoins s.oracles s.kzgParams s.kzgEntries
          lockedPol secStr.toUTF8 coins with
      | none => s
      | some blob =>
          let newEntry : LedgerEntry := {
            secretName := secName
            policyName := polLabel
            blob := blob
          }
          let entries0 := newEntry :: s.ledger
          let lits0 := allLedgerSignedLits entries0
          let bulBeacon :=
            emitBeaconArchiveUpTo s.oracles s.bulletin (allLedgerTimeRounds entries0) s.currentTime
              (afterConditionDue s.bulletin s.inclusionLog lits0 s.currentTime)
          let bul0 := emitKzgForOpenedVars s.kzgParams s.kzgEntries bulBeacon entries0
          let inc0 :=
            syncInclusionReceipts s.oracles s.kzgParams s.kzgEntries bul0 s.inclusionLog s.currentTime
          let (bul', inc', _) :=
            emitAfterAttestations s.oracles s.kzgParams s.kzgEntries bul0 inc0 lits0 s.currentTime
          let entries' :=
            reconcileLedger s.oracles s.kzgParams s.kzgEntries bul' s.currentTime entries0
          { s with
            activeTab := 2
            secretNameDraft := ""
            secretDraft := ""
            bulletin := bul'
            inclusionLog := inc'
            ledger := entries' }
  | .seedDemoSecrets items =>
      let newEntries : List LedgerEntry := items.filterMap fun (sName, pName, pol, sec, coins) ↦
        (execDepositWithCoins s.oracles s.kzgParams s.kzgEntries pol sec.toUTF8 coins).map
          fun b ↦ { secretName := sName, policyName := pName, blob := b }
      let entries0 := newEntries ++ s.ledger
      let lits0 := allLedgerSignedLits entries0
      let bulBeacon :=
        emitBeaconArchiveUpTo s.oracles s.bulletin (allLedgerTimeRounds entries0) s.currentTime
          (afterConditionDue s.bulletin s.inclusionLog lits0 s.currentTime)
      let bul0 := emitKzgForOpenedVars s.kzgParams s.kzgEntries bulBeacon entries0
      let inc0 :=
        syncInclusionReceipts s.oracles s.kzgParams s.kzgEntries bul0 s.inclusionLog s.currentTime
      let (bul', inc', _) :=
        emitAfterAttestations s.oracles s.kzgParams s.kzgEntries bul0 inc0 lits0 s.currentTime
      let entries' :=
        reconcileLedger s.oracles s.kzgParams s.kzgEntries bul' s.currentTime entries0
      { s with
        activeTab := 2
        bulletin := bul'
        inclusionLog := inc'
        ledger := entries' }
  | .toggleLedgerPolicy bid =>
      let nextExp :=
        if s.expandedBlobIds.contains bid then
          s.expandedBlobIds.filter (· != bid)
        else
          bid :: s.expandedBlobIds
      { s with expandedBlobIds := nextExp }
  | .stepWorld events =>
      applyWorldStepBy s 1 events
  | .stepWorldBy deltaMinutes events =>
      applyWorldStepBy s deltaMinutes events
  | .tickWorld =>
      applyWorldStepBy s 1 [] true
  | .toggleClockPause =>
      { s with clockPaused := !s.clockPaused }
  | .replayWorld =>
      let relocked := s.ledger.map fun e ↦
        { e with unlockedProof? := none, verified := false, unlockedAt? := none }
      { s with
        currentTime := s.startTime
        clockPaused := false
        bulletin := []
        inclusionLog := []
        revealedWitnesses := []
        worldLog := [s!"Clock rewound to the start, {formatBeaconFriendly s.startTime}."]
        ledger := relocked }
  | .resetWorld kp ke startUnix =>
      { s with
        oracles := defaultOracles
        kzgParams := kp
        kzgEntries := ke
        zkConstraints := witnessPolyTemplates
        pubWitnessEntries := pubWitnessTemplates
        startTime := startUnix
        currentTime := startUnix
        clockPaused := false
        bulletin := []
        inclusionLog := []
        revealedWitnesses := []
        worldLog := []
        ledger := []
        expandedBlobIds := [] }
  | .publishCustomRecord rawName v0 v1 v2 v3 =>
      let nextIdx := s.kzgEntries.length + 1
      let pid := s!"rec{nextIdx}"
      let cleanName :=
        if rawName.trimAscii.isEmpty then s!"Custom Record {nextIdx}"
        else rawName.trimAscii.toString
      let newEntry := mkCommittedRecord s.kzgParams.srsG1Powers pid cleanName [v0, v1, v2, v3]
      { s with kzgEntries := s.kzgEntries ++ [newEntry] }
  | .commitValues rawName rawVals blindingScalar =>
      let vals := if rawVals.isEmpty then [0] else rawVals.take 8
      let nextIdx := s.kzgEntries.length + 1
      let pid := s!"c{nextIdx}"
      let cleanName :=
        if rawName.trimAscii.isEmpty then s!"Commitment #{nextIdx}"
        else rawName.trimAscii.toString
      let vNames := (List.range vals.length).map (fun i ↦ s!"x{i + 1}")
      let newEntry :=
        mkCommittedRecord s.kzgParams.srsG1Powers pid cleanName vals blindingScalar vNames
      { s with kzgEntries := s.kzgEntries ++ [newEntry] }
  | .commitNamedValues rawName rawVars blindingScalar =>
      let pairs := if rawVars.isEmpty then [("x1", 0)] else rawVars.take 6
      let nextIdx := s.kzgEntries.length + 1
      let pid := s!"c{nextIdx}"
      let cleanName :=
        if rawName.trimAscii.isEmpty then s!"Commitment #{nextIdx}"
        else rawName.trimAscii.toString
      let vNames := (List.zipIdx pairs).map fun ((nm, _), i) ↦
        let tr := nm.trimAscii.toString
        if tr.isEmpty then s!"x{i + 1}" else tr
      let vals := pairs.map Prod.snd
      let newEntry :=
        mkCommittedRecord s.kzgParams.srsG1Powers pid cleanName vals blindingScalar vNames
      { s with kzgEntries := s.kzgEntries ++ [newEntry] }
  | .setCommitmentMatch markEdited pid y negated hasFeed =>
      let (curPid, curY) :=
        match s.canvas with
        | .leaf (.kzg oldPid _ oldY) => (oldPid, oldY)
        | .gate .notGate [.leaf (.kzg oldPid _ oldY)] => (oldPid, oldY)
        | _ => ("", 0)
      let effPid := if pid.isEmpty then (if curPid.isEmpty then "trial" else curPid) else pid
      let yUsed :=
        if markEdited then y
        else if effPid == curPid then curY
        else 0
      let cNew : CanvasNode :=
        if negated then .gate .notGate [.leaf (.kzg effPid 0 yUsed)]
        else .leaf (.kzg effPid 0 yUsed)
      let lockName := describeCommitmentPolicy s.kzgEntries cNew.toPolicy
      let feeds' :=
        if hasFeed && !pid.isEmpty then addEditedPath [0] (addEditedPath [] s.selectedFeedPaths)
        else s.selectedFeedPaths
      let edited' :=
        if markEdited then addEditedPath [0] (addEditedPath [] s.editedValuePaths)
        else if hasFeed && effPid == curPid then s.editedValuePaths
        else []
      { s with
        activeInstanceId := ""
        structureMode := false
        draftDirty := true
        selectedFeedPaths := feeds'
        editedValuePaths := edited'
        canvas := cNew
        selectedPath := []
        lockInstanceId := ""
        lockPolicyId := "data_check"
        lockPolicyName := lockName
        lockCanvas := cNew }
  | .registerAuthority rawName rawSecret =>
      let nextIdx := (signerOracles s.oracles).length + 1
      let oid := s!"pk{nextIdx}"
      let pkSym := oraclePkSymbol oid
      let tr := rawName.trimAscii.toString
      let baseName :=
        if tr.isEmpty then s!"Authority #{nextIdx}"
        else plainAuthorityName tr
      let skMod := rawSecret % ss512Q
      let sk := if skMod == 0 then 1 else skMod
      let newAuth : ExecOracleKey := {
        id := oid
        displayName := s!"{baseName} ({pkSym})"
        pubKey := CurvePoint.smulQ sk ss512Gen
        simSecretKey? := some sk
      }
      { s with oracles := s.oracles ++ [newAuth] }
  | .registerZkConstraint rawTitle a2 a1 a0 secretW =>
      let nextIdx := s.zkConstraints.length + 1
      let (cleanTitle, a2c, a1c, a0c) := s.nextZkEntry rawTitle a2 a1 a0
      let y := zkStatementNat a2c a1c a0c secretW
      let newTpl : WitnessPolyTemplate := {
        id := s!"zk_{nextIdx}"
        title := cleanTitle
        formula := formatQuadPoly "w" a2c a1c a0c
        a2 := a2c
        a1 := a1c
        a0 := a0c
        sampleY := y
      }
      { s with zkConstraints := s.zkConstraints ++ [newTpl] }
  | .registerPubWitness rawTitle kind secretW =>
      let nextIdx := s.pubWitnessEntries.length + 1
      let cleanTitle :=
        if rawTitle.trimAscii.isEmpty then
          if kind == .hashLock then s!"Claim Code #{nextIdx}" else s!"Public Proof #{nextIdx}"
        else rawTitle.trimAscii.toString
      let target :=
        match kind with
        | .hashMod =>
            let w0 := 1 + ((max 1 secretW - 1) % 2000)
            sha256TagMod1000 w0
        | .discreteLog =>
            let w0 := 1 + ((max 1 secretW - 1) % 2000)
            powMod 5 w0 65537
        | .factor =>
            let w0 := 2 + ((max 2 secretW - 2) % 70)
            w0 * 53
        | .powNonce =>
            let baseC := max 1 (secretW % 9900)
            let cands := (List.range 16).map (fun i ↦ baseC + i)
            (cands.find? (fun c ↦ !(solvePubWitnessBounded .powNonce c).isEmpty)).getD 7
        | .hashLock =>
            -- `secretW` encodes the claim code (`claimCodeToNat`); only its lock is kept.
            hashLockOfWitness secretW
      let newPw : PublicWitnessTemplate := {
        id := s!"pw_{nextIdx}"
        title := cleanTitle
        kind := kind
        target := target
        formula := formatPubWitnessFormula kind target
      }
      { s with pubWitnessEntries := s.pubWitnessEntries ++ [newPw] }
  | .emitWorldEventsNow events =>
      let (bulWithEvs, revWits', evLogs) :=
        events.foldl
          (applyWorldEvent s.oracles s.kzgParams s.kzgEntries
            (statementTitle s.zkConstraints s.pubWitnessEntries) (secretNameByBlob s.ledger))
          (s.bulletin, s.revealedWitnesses, [])
      let inc0 :=
        syncInclusionReceipts s.oracles s.kzgParams s.kzgEntries bulWithEvs s.inclusionLog
          s.currentTime
      let (bul', inc', afterLogs) :=
        emitAfterAttestations s.oracles s.kzgParams s.kzgEntries bulWithEvs inc0
          (allLedgerSignedLits s.ledger) s.currentTime
          (plainLit s.oracles s.kzgEntries s.zkConstraints s.pubWitnessEntries)
      let entries' :=
        reconcileLedger s.oracles s.kzgParams s.kzgEntries bul' s.currentTime s.ledger
      let allNewLogs := unlockLogLines s.ledger entries' ++ afterLogs ++ evLogs
      let log' :=
        if allNewLogs.isEmpty then s.worldLog
        else (allNewLogs ++ s.worldLog).take worldLogCap
      { s with
        bulletin := bul'
        inclusionLog := inc'
        revealedWitnesses := revWits'
        worldLog := log'
        ledger := entries' }
  | .openCommitment pid varIdx? =>
      match s.kzgEntries.find? (fun e ↦ e.id == pid) with
      | none => s
      | some entry =>
          let zs :=
            match varIdx? with
            | some z => if z < entry.tableEntries.length then [z] else []
            | none => List.range entry.tableEntries.length
          let (bulOpened, openLogs) :=
            zs.foldl (fun (accBul, accLogs) z ↦
              let alreadyOpened := accBul.any (fun a ↦
                match a.lit.atom with
                | .kzg p idx _ => p == pid && idx == z
                | _ => false)
              if alreadyOpened then (accBul, accLogs)
              else
                let actual := evalPolyModQ entry.proverCoeffs (z % ss512Q)
                let (lit, wit) := execProveKzgOpening s.kzgParams entry z actual
                let lhs :=
                  if entry.tableEntries.length ≤ 1 && z == 0 then entry.displayName
                  else s!"{entry.displayName}.{entry.varLabel z}"
                let msg :=
                  s!"{lhs} opened: {actual}."
                (accBul ++ [{ lit := lit, witness := wit }], accLogs ++ [msg]))
              (s.bulletin, [])
          let bulPropagated := emitKzgForOpenedVars s.kzgParams s.kzgEntries bulOpened s.ledger
          let inc0 :=
            syncInclusionReceipts s.oracles s.kzgParams s.kzgEntries bulPropagated s.inclusionLog
              s.currentTime
          let (bul', inc', afterLogs) :=
            emitAfterAttestations s.oracles s.kzgParams s.kzgEntries bulPropagated inc0
              (allLedgerSignedLits s.ledger) s.currentTime
              (plainLit s.oracles s.kzgEntries s.zkConstraints s.pubWitnessEntries)
          let entries' :=
            reconcileLedger s.oracles s.kzgParams s.kzgEntries bul' s.currentTime s.ledger
          let allNewLogs := unlockLogLines s.ledger entries' ++ afterLogs ++ openLogs
          let log' :=
            if allNewLogs.isEmpty then s.worldLog
            else (allNewLogs ++ s.worldLog).take worldLogCap
          { s with
            bulletin := bul'
            inclusionLog := inc'
            worldLog := log'
            ledger := entries' }
  | .switchLeafFeed path atom markFeed =>
      let c' := s.canvas.modifyAtPath (CanvasNode.editLeafAtomOp atom) path
      let pol' := c'.toPolicy
      let insts' :=
        if s.activeInstanceId.isEmpty then s.policyInstances
        else syncInstanceList s.activeInstanceId pol' s.policyInstances
      let lockC' :=
        if s.lockInstanceId.isEmpty ||
            (!s.activeInstanceId.isEmpty && s.lockInstanceId == s.activeInstanceId) then c'
        else s.lockCanvas
      let feeds' :=
        if markFeed then addEditedPath path s.selectedFeedPaths
        else s.selectedFeedPaths.filter (· != path)
      let edited' := s.editedValuePaths.filter (· != path)
      { s with
        canvas := c'
        draftDirty := true
        selectedFeedPaths := feeds'
        editedValuePaths := edited'
        selectedPath := normalizeSelection c' path
        policyInstances := insts'
        lockCanvas := lockC' }
  | .switchElapsedTriggerFeed atom negated =>
      let d := extractCanvasElapsedMinutes s.curTimelockCanvas
      let (oldPid, oldY) :=
        match s.curTimelockCanvas with
        | .gate (.afterGate _) [.leaf (.kzg p _ y0)] => (p, y0)
        | .gate (.afterGate _) [.gate .notGate [.leaf (.kzg p _ y0)]] => (p, y0)
        | _ => ("", 0)
      let hadTrig := s.selectedFeedPaths.contains [0] || s.selectedFeedPaths.contains [0, 0]
      let (atomUsed, keepEdited) :=
        match atom with
        | .kzg pid z _ =>
            if hadTrig && pid == oldPid then (EventAtom.kzg pid z oldY, true)
            else (EventAtom.kzg pid z 0, false)
        | _ => (atom, false)
      let useNeg := negated && match atomUsed with | .time _ => false | _ => true
      let evNode : CanvasNode :=
        if useNeg then .gate .notGate [.leaf atomUsed] else .leaf atomUsed
      let feeds' := addEditedPath [0, 0] (addEditedPath [0] s.selectedFeedPaths)
      let sClean :=
        if keepEdited then { s with selectedFeedPaths := feeds' }
        else { s with selectedFeedPaths := feeds', editedValuePaths := [] }
      applyTimelockCanvasUpdate sClean (.gate (.afterGate d) [evNode]) ""

end EditorState

end ConDiS.UI
