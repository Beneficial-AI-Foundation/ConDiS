/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import Std.Http
public import VeriDisclose.UI.RenderSVG

/-!
# `Std.Http` Server and Randomized World Simulation Driver

Serves:
1. Interactive three-workspace application (`GET /`, `GET /studio`, `POST /api/ui/action`);
2. Public JSON ledger & witness endpoints (`/api/blobs`, `/api/attestations`);
3. OS-CSPRNG-driven **Time Arrow** world simulation (`sampleOneWorldTickIO`), discovering roots
   via `solvePolyWitnessModQ` and generating zero-knowledge proofs, BLS signatures, and signer-free
   KZG vector-commitment openings over published records.
-/

@[expose] public section

namespace VeriDisclose.Server

open Std Async Http Server
open VeriDisclose.Exec
open VeriDisclose.Wire
open VeriDisclose.UI

/-- Parse a gate slug (`"and"`, `"or"`, `"not"`, `"after"`, `"thresh"`) into a `GateKind`. -/
def parseGateSlug (g : String) (deltaHours : Nat := 6) : GateKind :=
  match g with
  | "or" => .orGate
  | "not" => .notGate
  | "after" => .afterGate (max 1 deltaHours)
  | "thresh" => .thresholdGate 2
  | _ => .andGate

/-- Construct the initial studio state with a freshly sampled OS-CSPRNG world record catalog. -/
def mkInitialStudioStateIO : IO EditorState := do
  let (kp, ke) ← sampleRandomKzgWorldIO
  return initialEditorState.update (.resetWorld kp ke)

/-- Sample newly arrived real-world witness events during a **Time Arrow** step (`IO`). -/
def sampleWorldEventsIO (st : EditorState) : IO (List WorldEvent) := do
  let lits := EditorState.allLedgerSignedLits st.ledger
  let pending := (EditorState.allLedgerAtoms st.ledger).filter fun atom ↦
    (match atom with | .time _ => false | _ => true) &&
      !(st.bulletin.any (fun a ↦ a.lit.atom == atom))
  let mut evs : List WorldEvent := []
  for atom in pending do
    match atom with
    | .time _ | .after _ _ => pure ()
    | .sig oid tag =>
        let rb ← IO.getRandomBytes 2
        let onlyNeg :=
          lits.any (fun l ↦ l.atom == atom && !l.expected) &&
            !lits.any (fun l ↦ l.atom == atom && l.expected)
        if rb[0]!.toNat % 100 < 45 then
          let pTrue := if onlyNeg then 25 else 75
          let exp := rb[1]!.toNat % 100 < pTrue
          evs := evs ++ [.sigEvent oid tag exp]
    | .snark a2 a1 a0 y =>
        let rb ← IO.getRandomBytes 2
        if rb[0]!.toNat % 100 < 48 then
          match solvePolyWitnessModQ a2 a1 a0 y with
          | [] =>
              evs := evs ++ [.snarkNeg a2 a1 a0 y]
          | w1 :: rest =>
              let w := if rb[1]!.toNat % 2 == 0 then w1 else rest.headD w1
              let zkProof ← execProveR1csIO a2 a1 a0 y w
              evs := evs ++ [.snarkPos a2 a1 a0 y zkProof]
    | .pubWitness kind target =>
        let rb ← IO.getRandomBytes 2
        if rb[0]!.toNat % 100 < 52 then
          if kind == .hashLock then
            -- Nobody can search for a claim code. The simulated world only knows the public demo
            -- code of a starter entry; a code registered by a user is revealed by that user alone.
            match findPwEntry? st.pubWitnessEntries kind target with
            | some p =>
                if !p.demoSecret.isEmpty then
                  evs := evs ++ [.pubWitnessPos kind target (claimCodeToNat p.demoSecret)]
            | none => pure ()
          else
            match solvePubWitnessBounded kind target with
            | [] =>
                if execIsPubWitnessUnsatisfiable kind target then
                  evs := evs ++ [.pubWitnessNeg kind target]
            | sols =>
                let pickIdx := rb[1]!.toNat % sols.length
                let w := sols[pickIdx]?.getD (sols.headD 1)
                evs := evs ++ [.pubWitnessPos kind target w]
    | .kzg pid z y =>
        let rb ← IO.getRandomBytes 1
        if rb[0]!.toNat % 100 < 52 then
          evs := evs ++ [.kzgEvent pid z y]
  return evs

/-- Build 4 realistic demo secrets spanning `Commitments Chain`, `Private Proofs Chain`,
`Public Witnesses Chain`, and `Relative Time` in the shared world, using fresh OS CSPRNG `DepositCoins`. -/
def buildSeedDemoActionIO (_st : EditorState) : IO UIAction := do
  let pOffer : Policy := .atom (.kzg "offer" 0 250)
  let pRecov : Policy := .atom defaultZkAtom
  let pSwap : Policy := .atom defaultPwAtom
  let pRelAudit : Policy := .after 360 (.not (.atom (.kzg "audit" 0 0)))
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

/-- `Public Witness` chain entry named by the JSON field `pwId` (`"__first__"` is the first entry). -/
def resolvePw (st : EditorState) (j : Lean.Json) : Option PublicWitnessTemplate :=
  match (j.getObjValAs? String "pwId").toOption with
  | some "__first__" => st.pubWitnessEntries.head?
  | some pid => st.pubWitnessEntries.find? (·.id == pid)
  | none => none

/-- Literal number `lit` (in `distinctSignedLits` order) of the secret stored under `blobId`. Buttons
on a secret name their condition this way, so they always act on that secret's own statement. -/
def resolveLedgerLit (st : EditorState) (j : Lean.Json) : Option SignedLit := do
  let bid ← (j.getObjValAs? String "blobId").toOption
  let idx ← (j.getObjValAs? Nat "lit").toOption
  let entry ← st.ledger.find? (·.blob.blobId == bid)
  (distinctSignedLits entry.blob.policy.toNNF.leafLiterals)[idx]?

/-- Trimmed text of the JSON field `secretText` (`""` when the field is absent). Phrases and claim
codes travel as text, never as numbers. -/
def secretTextOf (j : Lean.Json) : String :=
  ((j.getObjValAs? String "secretText").toOption.getD "").trimAscii.toString

/-- Reveal a public witness for the statement `(pk, tgt)` with the text the user typed (`""` when
nothing was typed). `title` names the statement in notices; `demoCode` is the public demo code of
a starter entry (`""` otherwise).
- Claim code: the typed code (or the demo code) must hash to the lock. Nobody can search for it.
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

/-- `revealPubWitness` for the statement `(pk, tgt)`, taking the title and the demo code from its
chain entry when it is listed. -/
def revealStatement (st : EditorState) (pk : PubPredKind) (tgt : Nat) (text : String) :
    EditorState :=
  match findPwEntry? st.pubWitnessEntries pk tgt with
  | some p => revealPubWitness st p.title p.demoSecret pk tgt text
  | none => revealPubWitness st (pk.describe tgt) "" pk tgt text

/-- Prove the `Private Proof` statement `(a2, a1, a0, y)` with the phrase the user typed: it must
be the phrase the statement was made from. `title` names the statement in notices. -/
def proveWithPhraseIO (st : EditorState) (title : String) (a2 a1 a0 y : Nat) (phrase : String) :
    IO EditorState := do
  if phrase.isEmpty then
    return withNotice st s!"Type the phrase for {title}, or use Simulate holder."
  else
    let w := phraseToZkScalar phrase
    if zkStatementY a2 a1 a0 w == y then
      let zkProof ← execProveR1csIO a2 a1 a0 y w
      return st.update (.emitWorldEventsNow [.snarkPos a2 a1 a0 y zkProof])
    else
      return withNotice st s!"That phrase does not match {title}. Nothing was proved."

/-- The studio plays the holder of `(a2, a1, a0, y)` without the phrase. This works only because
the demo relation is a quadratic, which anyone can solve for a valid witness. -/
def simulateHolderIO (st : EditorState) (a2 a1 a0 y : Nat) : IO EditorState := do
  match solvePolyWitnessModQ a2 a1 a0 y with
  | [] => return st.update (.emitWorldEventsNow [.snarkNeg a2 a1 a0 y])
  | w :: _ =>
      let zkProof ← execProveR1csIO a2 a1 a0 y w
      return st.update (.emitWorldEventsNow [.snarkPos a2 a1 a0 y zkProof])

/-- Whether `pol` waits for a claim code to be proved wrong. Nothing can disprove a hash lock, so
such a policy could never open through that branch. -/
def needsDisprovedClaimCode (pol : Policy) : Bool :=
  pol.toNNF.leafLiterals.any fun l ↦
    !l.expected &&
      match l.atom.baseAtom with
      | .pubWitness .hashLock _ => true
      | _ => false

/-- Decode a client JSON request and execute the corresponding pure `EditorState.update` actions.
The notice of the previous action is dropped first; a refused action sets a new one. -/
def applyClientRequestCoreIO (prevState : EditorState) (body : String) : IO EditorState := do
  let curState := clearNotice prevState
  match Lean.Json.parse body with
  | .error _ => return curState
  | .ok j =>
      let kind := (j.getObjValAs? String "kind").toOption.getD ""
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
          return curState.update (.renameActivePolicy title)
      | "toggleStructureMode" =>
          return curState.update .toggleStructureMode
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
          return curState.update (.updateInstanceLeaf path (.sig oid blobScopeTag))
      | "instActiveSig" =>
          let oid := (j.getObjValAs? String "oracleId").toOption.getD "pk1"
          let topic := (j.getObjValAs? String "topic").toOption.getD blobScopeTag
          return curState.update (.updateInstanceLeaf path (.sig oid topic))
      | "instActiveTime" =>
          let ep := max 1 ((j.getObjValAs? Nat "epoch").toOption.getD 1440)
          return curState.update (.updateInstanceLeaf path (.time ep))
      | "instActiveAfter" =>
          let d := max 1 ((j.getObjValAs? Nat "delta").toOption.getD 360)
          return curState.update (.updateInstanceAfter path d)
      | "instLockAfter" =>
          let d := max 1 ((j.getObjValAs? Nat "delta").toOption.getD 360)
          return curState.update (.instantiateLockAfter path d)
      | "setElapsedDuration" =>
          let d := max 1 ((j.getObjValAs? Nat "delta").toOption.getD 1440)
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
          let z := (j.getObjValAs? Nat "z").toOption.getD 0
          let y := (j.getObjValAs? Nat "y").toOption.getD 1
          let neg := (j.getObjValAs? Bool "negated").toOption.getD false
          return curState.update (.setElapsedTriggerAtom (.kzg pid z y) neg)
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
          let y := (j.getObjValAs? Nat "y").toOption.getD 0
          let neg := (j.getObjValAs? Bool "negated").toOption.getD false
          return curState.update (.setCommitmentMatch markEdited pid y neg)
      | "setCommitmentMatchAuto" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
          let neg := (j.getObjValAs? Bool "negated").toOption.getD false
          return curState.update (.setCommitmentMatch false pid 0 neg)
      | "instActiveKzg" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
          let z := (j.getObjValAs? Nat "z").toOption.getD 0
          let y := (j.getObjValAs? Nat "y").toOption.getD 0
          return curState.update (.updateInstanceLeaf path (.kzg pid z y))
      | "instActiveKzgAuto" =>
          let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
          let z := (j.getObjValAs? Nat "z").toOption.getD 0
          return curState.update (.switchLeafFeed path (.kzg pid z 0))
      | "switchLeafFeed" =>
          match (j.getObjValAs? String "predKind").toOption with
          | some pkSlug =>
              let pk := PubPredKind.ofSlug pkSlug
              return curState.update (.switchLeafFeed path (.pubWitness pk 0))
          | none =>
              let pid := (j.getObjValAs? String "polyId").toOption.getD "trial"
              let z := (j.getObjValAs? Nat "z").toOption.getD 0
              return curState.update (.switchLeafFeed path (.kzg pid z 0))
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
          let d := max 1 ((j.getObjValAs? Nat "delta").toOption.getD 6)
          return curState.update (.setGateKind path (parseGateSlug g d))
      | "adjustThreshold" =>
          let d := (j.getObjValAs? Int "delta").toOption.getD 0
          return curState.update (.adjustThreshold path d)
      | "wrapNode" =>
          let g := (j.getObjValAs? String "gate").toOption.getD "and"
          let d := max 1 ((j.getObjValAs? Nat "delta").toOption.getD 6)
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
          let ep := (j.getObjValAs? Nat "epoch").toOption.getD 5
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
      | "registerZkConstraint" =>
          -- A new private proof is made from a phrase: the phrase becomes the witness, only the
          -- statement computed from it is kept.
          let title := (j.getObjValAs? String "title").toOption.getD ""
          let phrase := secretTextOf j
          let mode := (j.getObjValAs? String "mode").toOption.getD "ledger"
          if phrase.isEmpty then
            return withNotice curState "Type the secret phrase this entry will stand for."
          else
            let st1 :=
              curState.update (.registerZkConstraint title 0 0 0 (phraseToZkScalar phrase))
            match st1.zkConstraints.getLast? with
            | none => return st1
            | some t =>
                let atom : EventAtom := .snark t.a2 t.a1 t.a0 t.sampleY
                let st2 :=
                  if mode == "ledger" then st1
                  else if mode == "elapsed" then st1.update (.setElapsedTriggerAtom atom false)
                  else st1.update (.updateInstanceLeaf path atom)
                return withNotice st2
                  s!"{t.title} is on the Ledger. The phrase itself was not stored." false
      | "registerPubWitness" =>
          -- A new public witness is a claim code: only its SHA-256 lock is kept.
          let title := (j.getObjValAs? String "title").toOption.getD ""
          let code := secretTextOf j
          let mode := (j.getObjValAs? String "mode").toOption.getD "ledger"
          if code.isEmpty then
            return withNotice curState "Type the claim code that will open this entry."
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
              proveWithPhraseIO curState t.title t.a2 t.a1 t.a0 t.sampleY (secretTextOf j)
      | "simulateZkHolder" =>
          match resolveZk curState j with
          | none => return withNotice curState missingEntryNotice
          | some t => simulateHolderIO curState t.a2 t.a1 t.a0 t.sampleY
      | "triggerSigNow" =>
          let oid := (j.getObjValAs? String "oracleId").toOption.getD "pk1"
          let tag := (j.getObjValAs? String "tag").toOption.getD blobScopeTag
          return curState.update (.emitWorldEventsNow [.sigEvent oid tag true])
      | "triggerPubWitnessNow" =>
          match resolvePw curState j with
          | none => return withNotice curState missingEntryNotice
          | some p =>
              return revealPubWitness curState p.title p.demoSecret p.kind p.target
                (secretTextOf j)
      | "actOnSecretLit" =>
          match resolveLedgerLit curState j with
          | none => return withNotice curState missingEntryNotice
          | some lit =>
              -- The page drew this button from `nextStepAtom`; the same description says what
              -- to do, so a button can never act on anything but its own secret's condition.
              let valid := curState.bulletin.map ExecAttestation.lit
              let simulate := (j.getObjValAs? Bool "simulate").toOption.getD false
              match nextStepAtom valid curState.inclusionLog curState.currentTime lit.expected
                  lit.atom with
              | .sign oid tag expected =>
                  return curState.update (.emitWorldEventsNow [.sigEvent oid tag expected])
              | .openCommitment pid z =>
                  return curState.update (.openCommitment pid (some z))
              | .prove a2 a1 a0 y =>
                  if simulate then simulateHolderIO curState a2 a1 a0 y
                  else
                    let title :=
                      statementTitle curState.zkConstraints curState.pubWitnessEntries
                        (.snark a2 a1 a0 y)
                    proveWithPhraseIO curState title a2 a1 a0 y (secretTextOf j)
              | .reveal pk tgt =>
                  return revealStatement curState pk tgt (secretTextOf j)
              | .advance minutes =>
                  return curState.update (.stepWorldBy minutes [])
              | .done | .dead | .none =>
                  return withNotice curState "Nothing can be done about that condition right now."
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
          if needsDisprovedClaimCode activeCanvas.toPolicy then
            return withNotice curState
              ("This policy waits for a claim code to be proved wrong, which can never happen. " ++
                "Remove the NOT around the claim code.")
          else
            let coins ← sampleDepositCoinsIO activeCanvas.toPolicy.toNNF
            return ((curState.update (.setSecretNameDraft rawName)).update
              (.setSecretDraft rawSec)).update (.sealSecret coins)
      | "toggleLedgerPolicy" =>
          let bid := (j.getObjValAs? String "blobId").toOption.getD ""
          return curState.update (.toggleLedgerPolicy bid)
      | "seedDemo" =>
          let act ← buildSeedDemoActionIO curState
          return curState.update act
      | "stepWorld" =>
          -- The clock only moves time. What the simulated world does is a separate action, so a
          -- clock step never signs, declines or reveals behind the user's back.
          let rawSteps := (j.getObjValAs? Nat "steps").toOption.getD 1
          let deltaMins := min (max rawSteps 1) 525600
          return curState.update (.stepWorldBy deltaMins [])
      | "worldActs" =>
          -- Let the simulated world act once, at the current time: each pending authority may
          -- sign or decline, a solver may answer a puzzle, a starter's demo secret may be used.
          let evs ← sampleWorldEventsIO curState
          if evs.isEmpty then
            return withNotice curState "Nobody in the simulated world acted this time." false
          else
            return curState.update (.emitWorldEventsNow evs)
      | "replayWorld" =>
          -- Back at the start, whatever remains was there from the start.
          return { curState.update .replayWorld with postedAt := [] }
      | "resetWorld" =>
          let (kp, ke) ← sampleRandomKzgWorldIO
          return { curState.update (.resetWorld kp ke) with postedAt := [] }
      | _ => return curState

/-- Bookkeeping for the public record: stamp every secret and chain entry that `new` has and `old`
did not with the clock round and the number of signed statements already on the record. The
record is then drawn in the order things were really posted. -/
def stampPostings (old new : EditorState) : EditorState :=
  let known := postingKeys old
  let fresh := (postingKeys new).filter fun k ↦ !known.contains k
  if fresh.isEmpty then new
  else
    { new with
      postedAt := new.postedAt ++ fresh.map fun k ↦
        { key := k, round := new.currentTime, before := old.bulletin.length } }

/-- Execute one client request (`applyClientRequestCoreIO`) and stamp what it posted. -/
def applyClientRequestIO (prevState : EditorState) (body : String) : IO EditorState := do
  let next ← applyClientRequestCoreIO prevState body
  return stampPostings prevState next

/-- Shared HTTP handler holding an `IO.Ref EditorState`. -/
structure StudioHandler where
  /-- Mutable reference to the current studio & ledger state. -/
  stateRef : IO.Ref EditorState

instance : Handler StudioHandler where
  ResponseBody := Body.Full
  onRequest self req := do
    let rawUri := toString req.line.uri
    let path := (rawUri.splitOn "?").headD "/"
    match req.line.method, path with
    | Method.get, "/" | Method.get, "/studio" =>
        -- A full page load starts without the notice of an earlier action.
        let st := clearNotice (← self.stateRef.get)
        self.stateRef.set st
        Response.ok
          |>.header! "Cache-Control" "no-store"
          |>.html (renderFullStudioPage st)
    | Method.post, "/api/ui/action" =>
        let bodyBytes : ByteArray ← req.body.readAll (maximumSize := some 65536)
        let bodyStr := String.fromUTF8? bodyBytes |>.getD ""
        let curSt ← self.stateRef.get
        let nextSt ← applyClientRequestIO curSt bodyStr
        self.stateRef.set nextSt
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
        Response.notFound |>.text s!"Not Found: {path}"

/-- Start the VeriDisclose `Std.Http` server on `127.0.0.1:port`. -/
def runStudioServer (port : UInt16 := 8080) : IO Unit := Async.block do
  let initSt ← mkInitialStudioStateIO
  let stateRef ← IO.mkRef initSt
  let addr : Net.SocketAddress := .v4 ⟨.ofParts 127 0 0 1, port⟩
  let server ← Server.serve addr { stateRef := stateRef : StudioHandler }
  IO.println s!"ConDiS studio listening at http://127.0.0.1:{port}"
  server.waitShutdown

end VeriDisclose.Server
