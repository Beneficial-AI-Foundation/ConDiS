/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VeriDisclose.Wire.Codec

/-!
# Visual Policy Studio, Parameterizer & Live Ledger MVU Model

Organizes `VeriDisclose` into three dedicated workspaces:
1. **`Policies` (`activeTab = 1`)**: Policy Library dock (starter templates + `+ New Policy`)
   and interactive SVG Policy Designer using intuitive condition names (`Signature`, `Time`,
   `Secret Proof`, `Data Check`).
2. **`Lock Secret` (`activeTab = 2`)**: Select any saved/custom policy, instantiate concrete
   leaf parameters (`lockCanvas`), and seal a secret onto the public Ledger.
3. **`Ledger` (`activeTab = 3`)**: Lists all sealed secrets alongside their dependent events,
   individual event statuses, policy status symbol, and a **Time Arrow** world simulation that
   advances `t` and provisions real cryptographic witnesses — automatically unlocking secrets
   inline on the Ledger as soon as their policy is satisfied.
-/

@[expose] public section

namespace VeriDisclose.UI

open VeriDisclose.Exec

/-- Path of 0-based child indices from the canvas root (`[]` = root node). -/
abbrev NodePath : Type := List Nat

/-- Format a `NodePath` as a dot-separated string (`"root"` for `[]`, `"0.1.2"` otherwise). -/
def formatNodePath (path : NodePath) : String :=
  if path.isEmpty then "root"
  else String.intercalate "." (path.map toString)

/-- Parse a dot-separated `NodePath` string (`"root"` or `""` -> `[]`). -/
def parseNodePath (s : String) : NodePath :=
  let trimmed := s.trimAscii.toString
  if trimmed.isEmpty || trimmed == "root" then []
  else (trimmed.splitOn ".").filterMap String.toNat?

/-- Logic gate kind in the visual circuit editor. -/
inductive GateKind where
  /-- Conjunction gate (`AND`). -/
  | andGate
  /-- Disjunction gate (`OR`). -/
  | orGate
  /-- Unary negation inverter (`NOT`). -/
  | notGate
  /-- Unary relative-time operator (`AFTER +deltaHours`). -/
  | afterGate (deltaHours : Nat)
  /-- `k`-of-`n` threshold gate (`THRESHOLD k`). -/
  | thresholdGate (k : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Visual policy circuit node rendered on the interactive SVG canvas. -/
inductive CanvasNode where
  /-- Atomic leaf condition (`.sig`, `.time`, `.snark`, or `.kzg`). -/
  | leaf (atom : EventAtom)
  /-- Logic gate combining child circuit nodes. -/
  | gate (kind : GateKind) (children : List CanvasNode)
  deriving Repr, Inhabited

mutual

/-- Structural decidable equality for `CanvasNode`. -/
def CanvasNode.decEq : (a b : CanvasNode) → Decidable (a = b)
  | .leaf ax, .leaf ay =>
      match _root_.decEq ax ay with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
  | .gate kx xs, .gate ky ys =>
      match _root_.decEq kx ky, CanvasNode.decEqList xs ys with
      | isTrue hk, isTrue hxs => isTrue (by rw [hk, hxs])
      | isFalse hk, _ => isFalse (by intro h; injection h with hk' _; exact hk hk')
      | _, isFalse hxs => isFalse (by intro h; injection h with _ hxs'; exact hxs hxs')
  | .leaf _, .gate _ _ | .gate _ _, .leaf _ =>
      isFalse (by intro h; nomatch h)

/-- Structural decidable equality for `List CanvasNode`. -/
def CanvasNode.decEqList : (xs ys : List CanvasNode) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
      match CanvasNode.decEq x y, CanvasNode.decEqList xs ys with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (by intro h; injection h with h1' _; exact h1 h1')
      | _, isFalse h2 => isFalse (by intro h; injection h with _ h2'; exact h2 h2')
  | [], _ :: _ => isFalse (by intro h; nomatch h)
  | _ :: _, [] => isFalse (by intro h; nomatch h)

end

instance : DecidableEq CanvasNode := CanvasNode.decEq

namespace CanvasNode

mutual

/-- Boolean structural well-formedness check on a visual `CanvasNode`:
- `notGate` has exact arity `1`;
- `andGate` and `orGate` are non-empty;
- `thresholdGate k` satisfies `1 ≤ k ≤ children.length`. -/
def wellFormedB : CanvasNode → Bool
  | .leaf _ => true
  | .gate .notGate cs => (cs.length == 1) && wellFormedListB cs
  | .gate (.afterGate _) cs => (cs.length == 1) && wellFormedListB cs
  | .gate .andGate cs => !cs.isEmpty && wellFormedListB cs
  | .gate .orGate cs => !cs.isEmpty && wellFormedListB cs
  | .gate (.thresholdGate k) cs => decide (1 ≤ k ∧ k ≤ cs.length) && wellFormedListB cs

/-- Structural helper checking `wellFormedB` across child nodes. -/
def wellFormedListB : List CanvasNode → Bool
  | [] => true
  | c :: cs => wellFormedB c && wellFormedListB cs

end

/-- Propositional well-formedness invariant `n.WellFormed`. -/
def WellFormed (n : CanvasNode) : Prop :=
  n.wellFormedB = true

mutual

/-- Translate a visual `CanvasNode` into its underlying cryptographic `Policy`. -/
def toPolicy : CanvasNode → Policy
  | .leaf a => .atom a
  | .gate .notGate [c] => .not (toPolicy c)
  | .gate .notGate cs => .not (.and (toPolicyList cs))
  | .gate (.afterGate d) [c] => .after d (toPolicy c)
  | .gate (.afterGate d) cs => .after d (.and (toPolicyList cs))
  | .gate .andGate cs => .and (toPolicyList cs)
  | .gate .orGate cs => .or (toPolicyList cs)
  | .gate (.thresholdGate k) cs => .threshold k (toPolicyList cs)

/-- Translate a list of child `CanvasNode`s into `List Policy`. -/
def toPolicyList : List CanvasNode → List Policy
  | [] => []
  | c :: cs => toPolicy c :: toPolicyList cs

end

mutual

/-- Lift a `Policy` onto a visual `CanvasNode` tree. -/
def ofPolicy : Policy → CanvasNode
  | .atom a => .leaf a
  | .not p => .gate .notGate [ofPolicy p]
  | .after d p => .gate (.afterGate d) [ofPolicy p]
  | .and ps => .gate .andGate (ofPolicyList ps)
  | .or ps => .gate .orGate (ofPolicyList ps)
  | .threshold k ps => .gate (.thresholdGate k) (ofPolicyList ps)

/-- Lift a list of sub-policies onto `List CanvasNode`. -/
def ofPolicyList : List Policy → List CanvasNode
  | [] => []
  | p :: ps => ofPolicy p :: ofPolicyList ps

end

mutual

/-- Direct three-valued visual circuit evaluation over gates and incoming wires. -/
def evalVisual (env : EventAtom → TriVal) : CanvasNode → TriVal
  | .leaf a => env a
  | .gate .notGate [c] => (evalVisual env c).not
  | .gate .notGate cs =>
      let vs := evalVisualList env cs
      (if TriVal.countVal .false vs ≥ 1 then TriVal.false
       else if TriVal.countVal .true vs ≥ cs.length then TriVal.true
       else TriVal.unknown).not
  | .gate (.afterGate d) [c] => evalVisual (fun a ↦ env (.after a d)) c
  | .gate (.afterGate d) cs =>
      let vs := evalVisualList (fun a ↦ env (.after a d)) cs
      if TriVal.countVal .false vs ≥ 1 then .false
      else if TriVal.countVal .true vs ≥ cs.length then .true
      else .unknown
  | .gate .andGate cs =>
      let vs := evalVisualList env cs
      if TriVal.countVal .false vs ≥ 1 then .false
      else if TriVal.countVal .true vs ≥ cs.length then .true
      else .unknown
  | .gate .orGate cs =>
      let vs := evalVisualList env cs
      if TriVal.countVal .true vs ≥ 1 then .true
      else if TriVal.countVal .false vs ≥ cs.length then .false
      else .unknown
  | .gate (.thresholdGate k) cs =>
      let vs := evalVisualList env cs
      if TriVal.countVal .true vs ≥ k then .true
      else if TriVal.countVal .false vs ≥ cs.length - k + 1 then .false
      else .unknown

/-- Evaluate a list of visual child nodes. -/
def evalVisualList (env : EventAtom → TriVal) : List CanvasNode → List TriVal
  | [] => []
  | c :: cs => evalVisual env c :: evalVisualList env cs

end

/-- Look up the sub-node at `path` if the path is valid. -/
def nodeAt? : CanvasNode → NodePath → Option CanvasNode
  | n, [] => some n
  | .leaf _, _ :: _ => none
  | .gate _ cs, idx :: rest =>
      match cs[idx]? with
      | none => none
      | some child => nodeAt? child rest

mutual

/-- Collect `EventAtom`s referenced in a `CanvasNode` tree. -/
def collectAtoms : CanvasNode → List EventAtom
  | .leaf a => [a]
  | .gate _ cs => collectAtomsList cs

/-- Collect atoms across a list of child nodes. -/
def collectAtomsList : List CanvasNode → List EventAtom
  | [] => []
  | c :: cs => collectAtoms c ++ collectAtomsList cs

end

/-- Deduplicated list of `EventAtom`s appearing on the canvas. -/
def distinctAtoms (n : CanvasNode) : List EventAtom :=
  (n.collectAtoms).foldl (fun acc a ↦ if acc.contains a then acc else acc ++ [a]) []

mutual

/-- Collect `(NodePath, EventAtom)` for every leaf in DFS order (used by `Lock Secret`
parameter instantiation). -/
def collectLeafPathsAux (prefixPath : NodePath) : CanvasNode → List (NodePath × EventAtom)
  | .leaf a => [(prefixPath, a)]
  | .gate _ cs => collectLeafPathsList prefixPath 0 cs

/-- Helper collecting `(NodePath, EventAtom)` across sibling subtrees. -/
def collectLeafPathsList (prefixPath : NodePath) (idx : Nat) :
    List CanvasNode → List (NodePath × EventAtom)
  | [] => []
  | c :: cs =>
      collectLeafPathsAux (prefixPath ++ [idx]) c ++
        collectLeafPathsList prefixPath (idx + 1) cs

end

/-- Enumerate all leaf `(path, atom)` pairs in `n`. -/
def collectLeafPaths (n : CanvasNode) : List (NodePath × EventAtom) :=
  collectLeafPathsAux [] n

mutual

/-- Collect `(NodePath, deltaHours, childNode)` for every `afterGate` in DFS order. -/
def collectAfterPathsAux (prefixPath : NodePath) :
    CanvasNode → List (NodePath × Nat × CanvasNode)
  | .leaf _ => []
  | .gate (.afterGate d) (c :: cs) =>
      (prefixPath, d, c) :: collectAfterPathsList prefixPath 0 (c :: cs)
  | .gate _ cs => collectAfterPathsList prefixPath 0 cs

/-- Helper collecting `afterGate` entries across sibling subtrees. -/
def collectAfterPathsList (prefixPath : NodePath) (idx : Nat) :
    List CanvasNode → List (NodePath × Nat × CanvasNode)
  | [] => []
  | c :: cs =>
      collectAfterPathsAux (prefixPath ++ [idx]) c ++
        collectAfterPathsList prefixPath (idx + 1) cs

end

/-- Enumerate all `(path, deltaHours, child)` `AFTER` gates in `n`. -/
def collectAfterPaths (n : CanvasNode) : List (NodePath × Nat × CanvasNode) :=
  collectAfterPathsAux [] n

/-- Check whether `targetPath` lies strictly beneath an `afterGate` in `root`. -/
def isUnderAfterGate (root : CanvasNode) (targetPath : NodePath) : Bool :=
  (List.range targetPath.length).any fun len ↦
    match root.nodeAt? (targetPath.take len) with
    | some (.gate (.afterGate _) _) => true
    | _ => false

mutual

/-- Whether `n` contains any monotonic `.time` or `AFTER` node (cannot be wrapped in `NOT`
in non-interactive Witness Encryption). -/
def containsTimeAtom : CanvasNode → Bool
  | .leaf (.time _) => true
  | .leaf (.after _ _) => true
  | .leaf _ => false
  | .gate (.afterGate _) _ => true
  | .gate _ cs => containsTimeAtomList cs

/-- List helper for `containsTimeAtom`. -/
def containsTimeAtomList : List CanvasNode → Bool
  | [] => false
  | c :: cs => containsTimeAtom c || containsTimeAtomList cs

end

end CanvasNode

/-! ## Deterministic SVG Circuit Layout -/

/-- Positioned visual node in the rendered SVG circuit diagram. -/
structure PositionedNode where
  /-- Tree address from root. -/
  path : NodePath
  /-- Horizontal center coordinate in SVG user units. -/
  cx : Nat
  /-- Vertical center coordinate in SVG user units. -/
  cy : Nat
  /-- Underlying `CanvasNode`. -/
  node : CanvasNode
  /-- Evaluated three-valued signal badge shown on the SVG card. -/
  status : TriVal
  /-- Whether this node participates in the active minimal witness cut. -/
  onWitnessCut : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Positioned Bezier wire connecting a parent gate to a child node in SVG. -/
structure PositionedWire where
  /-- Parent center X. -/
  x1 : Nat
  /-- Parent bottom Y. -/
  y1 : Nat
  /-- Child center X. -/
  x2 : Nat
  /-- Child top Y. -/
  y2 : Nat
  /-- Signal carried by the child onto the parent input pin. -/
  signal : TriVal
  /-- Whether this wire lies on the active minimal witness cut. -/
  highlighted : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Complete positioned SVG scene produced from a `CanvasNode`. -/
structure CircuitLayout where
  /-- Total SVG canvas width. -/
  width : Nat
  /-- Total SVG canvas height. -/
  height : Nat
  /-- Positioned nodes in top-down order. -/
  nodes : List PositionedNode
  /-- Positioned Bezier wires connecting gates to inputs. -/
  wires : List PositionedWire
  deriving DecidableEq, Repr, Inhabited

/-- Horizontal half-width (in pixels) of a rendered SVG gate or leaf card. -/
def nodeHalfWidth : CanvasNode → Nat
  | .leaf _ => 92
  | .gate (.afterGate _) _ => 64
  | .gate _ _ => 54

mutual

/-- Vertical pixel span required by a `CanvasNode` subtree in left-to-right circuit layout. -/
def subtreeSpan : CanvasNode → Nat
  | .leaf _ => 62
  | .gate _ cs => max 62 (subtreeSpanList cs)

/-- Sum of vertical spans across sibling subtrees. -/
def subtreeSpanList : List CanvasNode → Nat
  | [] => 0
  | c :: cs => subtreeSpan c + subtreeSpanList cs

end

mutual

/-- Maximum tree depth (`1` for a single leaf). -/
def treeDepth : CanvasNode → Nat
  | .leaf _ => 1
  | .gate _ cs => 1 + treeDepthList cs

/-- Maximum depth across sibling subtrees. -/
def treeDepthList : List CanvasNode → Nat
  | [] => 0
  | c :: cs => max (treeDepth c) (treeDepthList cs)

end

mutual

/-- Check whether any leaf in a subtree belongs to the active minimal witness cut `cutAtoms`. -/
def touchesCut (cutAtoms : List EventAtom) : CanvasNode → Bool
  | .leaf a => cutAtoms.contains a
  | .gate (.afterGate d) cs =>
      let innerCut := cutAtoms.filterMap fun a ↦
        match a with
        | .after base d' => if d' == d then some base else none
        | _ => none
      touchesCutList (cutAtoms ++ innerCut) cs
  | .gate _ cs => touchesCutList cutAtoms cs

/-- Check whether any sibling touches `cutAtoms`. -/
def touchesCutList (cutAtoms : List EventAtom) : List CanvasNode → Bool
  | [] => false
  | c :: cs => touchesCut cutAtoms c || touchesCutList cutAtoms cs

end

mutual

/-- Recursively assign left-to-right `(cx, cy)` coordinates, signal status, and directional
wires for a subtree. -/
def layoutSubtree (env : EventAtom → TriVal) (cutAtoms : List EventAtom) (maxD : Nat)
    (path : NodePath) (topY depth : Nat) :
    CanvasNode → (Nat × Nat × TriVal × Bool × List PositionedNode × List PositionedWire)
  | n@(.leaf _) =>
      let span := subtreeSpan n
      let cx := 114
      let cy := topY + span / 2
      let st := n.evalVisual env
      let onCut := touchesCut cutAtoms n
      let pnode : PositionedNode :=
        { path := path, cx := cx, cy := cy, node := n, status := st, onWitnessCut := onCut }
      (cx + nodeHalfWidth n, cy, st, onCut, [pnode], [])
  | n@(.gate _ cs) =>
      let span := subtreeSpan n
      let gateCol := (maxD - 2) - depth
      let cx := 314 + gateCol * 168
      let cy := topY + span / 2
      let st := n.evalVisual env
      let onCut := st == .true && touchesCut cutAtoms n
      let (_, childInfos, childNodes, childWires) :=
        layoutChildren env cutAtoms maxD path 0 topY (depth + 1) cs
      let parentLeftX := cx - nodeHalfWidth n
      let inWires := childInfos.map fun (cRightX, ccy, cst, childCut) ↦ {
        x1 := cRightX
        y1 := ccy
        x2 := parentLeftX - 3
        y2 := cy
        signal := cst
        highlighted := onCut && childCut
      }
      let pnode : PositionedNode :=
        { path := path, cx := cx, cy := cy, node := n, status := st, onWitnessCut := onCut }
      (cx + nodeHalfWidth n, cy, st, onCut, pnode :: childNodes, inWires ++ childWires)

/-- Lay out sibling subtrees top-to-bottom starting at `curY`. -/
def layoutChildren (env : EventAtom → TriVal) (cutAtoms : List EventAtom) (maxD : Nat)
    (parentPath : NodePath) (idx curY depth : Nat) :
    List CanvasNode →
      (Nat × List (Nat × Nat × TriVal × Bool) × List PositionedNode × List PositionedWire)
  | [] => (curY, [], [], [])
  | c :: cs =>
      let cSpan := subtreeSpan c
      let (cRightX, ccy, cst, cCut, cNodes, cWires) :=
        layoutSubtree env cutAtoms maxD (parentPath ++ [idx]) curY depth c
      let (endY, restInfos, restNodes, restWires) :=
        layoutChildren env cutAtoms maxD parentPath (idx + 1) (curY + cSpan) depth cs
      (endY, (cRightX, ccy, cst, cCut) :: restInfos, cNodes ++ restNodes, cWires ++ restWires)

end

/-- Compute the complete left-to-right positioned SVG layout for `root`, including the final
output wire feeding into the `Secret` node on the right (`x ∈ [width - 68, width - 22]`). -/
def computeLayout (env : EventAtom → TriVal) (cutAtoms : List EventAtom)
    (root : CanvasNode) : CircuitLayout :=
  let maxD := treeDepth root
  let padY := 18
  let totalH := max 98 (subtreeSpan root + padY * 2)
  let startY := (totalH - subtreeSpan root) / 2
  let (rootRightX, rootCy, rootSt, _, nodes, wires) :=
    layoutSubtree env cutAtoms maxD [] startY 0 root
  let secretLeftX := rootRightX + 50
  let secretW := 46
  let totalW := secretLeftX + secretW + 22
  let secretWire : PositionedWire := {
    x1 := rootRightX
    y1 := rootCy
    x2 := secretLeftX - 3
    y2 := rootCy
    signal := rootSt
    highlighted := rootSt == .true
  }
  { width := totalW, height := totalH, nodes := nodes, wires := wires ++ [secretWire] }

/-! ## Saved Policy Library, Sealed Ledger Entries, and World Simulation Events -/

/-- Named policy template stored in the user's Policy Library (starter or custom). -/
structure SavedPolicy where
  /-- Unique policy template slug (`"single_sig"`, `"custom_1"`, etc.). -/
  id : String
  /-- Intuitive human-readable template name. -/
  title : String
  /-- Canonical template `Policy` structure (`WellFormed` invariant). -/
  policy : Policy
  /-- Whether created by the user (`true`) or preloaded (`false`). -/
  isCustom : Bool := false
  deriving DecidableEq, Inhabited

/-- Named concrete instance of a Policy Template (`templateId`), selectable in `Secret`. -/
structure PolicyInstance where
  /-- Unique instance slug (`"inst_sig_board"`, `"inst_custom_1"`, etc.). -/
  id : String
  /-- Parent template `SavedPolicy.id`. -/
  templateId : String
  /-- Concise human-readable instance name (`"Board Approval"`, `"Factor of 91"`, etc.). -/
  name : String
  /-- Concrete instantiated `Policy` (`WellFormed` invariant). -/
  policy : Policy
  deriving DecidableEq, Inhabited

/-- Sealed secret record on the public `Ledger`, automatically unlocked once its policy holds. -/
structure LedgerEntry where
  /-- User-assigned name of the sealed secret (`e.g. "Q4 Financial Report"`). -/
  secretName : String
  /-- Human-readable name of the policy under which this secret was sealed. -/
  policyName : String
  /-- Cryptographic `ExecServerBlob` stored on the untrusted ledger. -/
  blob : ExecServerBlob
  /-- Populated automatically when `execDisclose` recovers the secret and passes verification. -/
  unlockedProof? : Option ExecDisclosureProof := none
  /-- Result of public `execVerifyDisclosure` on `unlockedProof?`. -/
  verified : Bool := false
  /-- World time `t` when the secret unlocked. -/
  unlockedAt? : Option Nat := none
  deriving DecidableEq, Inhabited

/-- Browsable polynomial template `a₂·w² + a₁·w + a₀ = y` for `Witness Proof` conditions. -/
structure WitnessPolyTemplate where
  /-- Template slug. -/
  id : String
  /-- Short human-readable template name (used on buttons). -/
  title : String
  /-- Mathematical formula label. -/
  formula : String
  /-- Quadratic coefficient `a₂`. -/
  a2 : Nat
  /-- Linear coefficient `a₁`. -/
  a1 : Nat
  /-- Constant coefficient `a₀`. -/
  a0 : Nat
  /-- Public value `y` of the statement `a₂·w² + a₁·w + a₀ ≡ y (mod q)`. -/
  sampleY : Nat
  /-- One plain-language line saying what this entry stands for. -/
  hint : String
  /-- Short label for the 184px diagram cards (a truncated `title` is used when this is empty). -/
  shortTitle : String := ""
  /-- Public demo phrase of a starter entry. Empty for entries registered by a user: their phrase
  is never stored. -/
  demoSecret : String := ""
  deriving DecidableEq, Inhabited

/-- Starter `Private Proof` entry whose statement is derived from the public demo phrase `demo`,
exactly as a user-registered phrase would be. -/
def mkStarterZk (id title shortTitle : String) (a2 a1 a0 : Nat) (demo hint : String) :
    WitnessPolyTemplate :=
  { id := id, title := title, formula := formatQuadPoly "w" a2 a1 a0, a2 := a2, a1 := a1, a0 := a0,
    sampleY := zkStatementY a2 a1 a0 (phraseToZkScalar demo), hint := hint,
    shortTitle := shortTitle, demoSecret := demo }

/-- Starter entry `Recovery Credential`: the default `Private Proof` wherever one is needed. -/
def recoveryCredential : WitnessPolyTemplate :=
  mkStarterZk "salted_cred" "Recovery Credential" "Recovery" 1 97 1337 "tulip-harbor-42"
    "The holder proves they know the recovery phrase; the phrase stays private"

/-- Catalog of public polynomial statements `P(w) ≡ y (mod q)` on the `Private Proofs Chain`. -/
def witnessPolyTemplates : List WitnessPolyTemplate := [
  recoveryCredential,
  mkStarterZk "rabin_pass" "Beneficiary Passcode" "Beneficiary" 1 1 0 "maple-quartz-7"
    "The beneficiary proves they know the passcode; it stays private",
  mkStarterZk "keyed_token" "Auditor Credential" "Auditor" 2 19 257 "audit-token-2026"
    "The auditor proves they know the access token; it stays private"
]

/-- Statement of `recoveryCredential` as a policy atom (new leaves, starter policies, seed demo). -/
def defaultZkAtom : EventAtom :=
  .snark recoveryCredential.a2 recoveryCredential.a1 recoveryCredential.a0
    recoveryCredential.sampleY

/-- A long number shortened for narrow places (`1234…6789`); short numbers print in full. -/
def shortNat (n : Nat) : String :=
  let s := toString n
  if s.length ≤ 14 then s
  else (s.take 4).toString ++ "…" ++ (s.drop (s.length - 4)).toString

/-- Clean mathematical statement for a `Public Witness` condition `(kind, target)`. -/
def formatPubWitnessFormula (kind : PubPredKind) (target : Nat) : String :=
  match kind with
  | .hashMod => s!"SHA-256(w) mod 1000 = {target % 1000}"
  | .discreteLog => s!"5^w mod 65537 = {target % 65537}"
  | .factor => s!"1 < w < {target} ∧ w divides {target}"
  | .powNonce => s!"SHA-256(\"{target}:\" ∥ w) < 2^247"
  | .hashLock => s!"SHA-256(code) = 0x{shortHex (bytesToHex (natToBytesBE target 32)) 8}"

/-- How a revealed public witness reads on screen: a claim code in quotes, a puzzle answer as a
number. The code is text typed by a user, so every caller must HTML-escape the result. -/
def revealedText (kind : PubPredKind) (w : Nat) : String :=
  match kind with
  | .hashLock =>
      match natToClaimCode? w with
      | some code => s!"“{code}”"
      | none => s!"#{shortNat w}"
  | _ => toString w

/-- Public mathematical statement `R(target, w)` registered on the `Public Witnesses Chain`
(unlocked when `w` is publicly revealed in plaintext on the Ledger). -/
structure PublicWitnessTemplate where
  /-- Entry slug (`"pw_hash"`, `"pw_dlog"`, etc.). -/
  id : String
  /-- Short human-readable title shown on chain pills and dropdowns. -/
  title : String
  /-- Underlying computable predicate kind. -/
  kind : PubPredKind
  /-- Public target parameter (`y`, composite `N`, or challenge seed). -/
  target : Nat
  /-- Mathematical relation label displayed in monospace. -/
  formula : String
  /-- One plain-language line saying what this entry stands for. -/
  hint : String
  /-- Short label for the 184px diagram cards (a truncated `title` is used when this is empty). -/
  shortTitle : String := ""
  /-- Public demo code of a starter claim-code entry. Empty for entries registered by a user:
  their code is never stored. -/
  demoSecret : String := ""
  deriving DecidableEq, Inhabited

/-- Public demo claim code behind the starter entry `Swap Claim Code`. -/
def demoSwapCode : String := "swap-alpha"

/-- Starter entry `Swap Claim Code`: a real hash lock on `demoSwapCode`, and the default
`Public Witness` wherever one is needed. -/
def swapClaimCode : PublicWitnessTemplate :=
  { id := "pw_code"
    title := "Swap Claim Code"
    kind := .hashLock
    target := hashLockTarget demoSwapCode
    formula := formatPubWitnessFormula .hashLock (hashLockTarget demoSwapCode)
    hint := "One-time code, public once used"
    shortTitle := "Swap code"
    demoSecret := demoSwapCode }

/-- Starter public statements on the `Public Witnesses Chain`: one claim code (only its holder can
reveal it) and two open puzzles (anyone can compute the answer). -/
def pubWitnessTemplates : List PublicWitnessTemplate := [
  swapClaimCode,
  { id := "pw_factor"
    title := "Factoring Bounty"
    kind := .factor
    target := 2021
    formula := formatPubWitnessFormula .factor 2021
    hint := "Open puzzle, anyone can solve it"
    shortTitle := "Factoring" },
  { id := "pw_pow"
    title := "Work Puzzle"
    kind := .powNonce
    target := 7
    formula := formatPubWitnessFormula .powNonce 7
    hint := "Open puzzle, anyone can solve it"
    shortTitle := "Work puzzle" }
]

/-- Statement of `swapClaimCode` as a policy atom (new leaves, starter policies, seed demo). -/
def defaultPwAtom : EventAtom :=
  .pubWitness swapClaimCode.kind swapClaimCode.target

/-- Chain entry carrying the `Private Proof` statement `(a2, a1, a0, y)`, when it is listed. -/
def findZkEntry? (zks : List WitnessPolyTemplate) (a2 a1 a0 y : Nat) : Option WitnessPolyTemplate :=
  zks.find? (fun t ↦ t.a2 == a2 && t.a1 == a1 && t.a0 == a0 && t.sampleY == y)

/-- Chain entry carrying the `Public Witness` statement `(k, t)`, when it is listed. -/
def findPwEntry? (pws : List PublicWitnessTemplate) (k : PubPredKind) (t : Nat) :
    Option PublicWitnessTemplate :=
  pws.find? (fun p ↦ p.kind == k && p.target == t)

/-- Name a private-proof or public-witness statement by its chain entry title, so that pages, logs
and policy names never have to print a 255-bit number. Other atoms, and statements that are not
listed, get a generic name. -/
def statementTitle (zks : List WitnessPolyTemplate) (pws : List PublicWitnessTemplate) :
    EventAtom → String
  | .snark a2 a1 a0 y =>
      match findZkEntry? zks a2 a1 a0 y with
      | some t => t.title
      | none => "Private Proof"
  | .pubWitness k t =>
      match findPwEntry? pws k t with
      | some p => p.title
      | none => k.describe t
  | other => other.prettyHuman

/-- Wall-clock label for the page and the activity lines (`"24 Nov 2026, 09:01 UTC"`). -/
def formatBeaconFriendly (r : Nat) : String :=
  let (yr, mo, dy, hr, mn) := beaconRoundToCivil r
  s!"{dy} {shortMonthName mo} {yr}, {pad2Nat hr}:{pad2Nat mn} UTC"

/-- A span of minutes in days, hours and minutes (`"1d"`, `"6h"`, `"23h 59m"`). -/
def formatDurationLong (mins : Nat) : String :=
  let d := mins / 1440
  let h := (mins % 1440) / 60
  let m := mins % 60
  let parts :=
    (if d > 0 then [s!"{d}d"] else []) ++ (if h > 0 then [s!"{h}h"] else []) ++
      (if m > 0 || mins == 0 then [s!"{m}m"] else [])
  String.intercalate " " parts

/-- An authority's name as it reads in a sentence or on a button: the registered name without its
key label, so "Governance Board (pk₁)" reads "Governance Board". The key label stays in the
diagrams and pickers, where it tells the keys apart. -/
def plainAuthorityName (displayName : String) : String :=
  match displayName.splitOn " (" with
  | first :: _ :: _ => if first.isEmpty then displayName else first
  | _ => displayName

/-- `plainAuthorityName` of the authority registered as `oid` (`oid` itself when it is unknown). -/
def plainAuthorityOf (oracles : List ExecOracleKey) (oid : OracleId) : String :=
  (oracles.find? (·.id == oid)).map (fun o ↦ plainAuthorityName o.displayName) |>.getD oid

/-- A condition in plain words, as it reads in a sentence about what a secret waits for:
"Governance Board signs", "Clinical Trial is opened and equals 5", "Swap Claim Code is
revealed". `expected = false` is the opposite outcome ("declines", "differs from"). Names come from
the authorities and the chain entries; no formula is printed. -/
def plainAtom (oracles : List ExecOracleKey) (kzg : List ExecKzgEntry)
    (zks : List WitnessPolyTemplate) (pws : List PublicWitnessTemplate) (expected : Bool) :
    EventAtom → String
  | .sig oid _ =>
      let who := plainAuthorityOf oracles oid
      if expected then s!"{who} signs" else s!"{who} declines"
  | .time ep =>
      if expected then s!"the clock reaches {formatBeaconFriendly ep}"
      else s!"the clock is still before {formatBeaconFriendly ep}"
  | .snark a2 a1 a0 y =>
      let title := statementTitle zks pws (.snark a2 a1 a0 y)
      if expected then s!"{title} is proven" else s!"{title} is shown to have no solution"
  | .pubWitness k t =>
      let title := statementTitle zks pws (.pubWitness k t)
      if !expected then s!"{title} is shown to have no answer"
      else if k == .hashLock then s!"{title} is revealed"
      else s!"{title} is solved"
  | .kzg pid z y =>
      let name := (kzg.find? (·.id == pid)).map ExecKzgEntry.displayName |>.getD pid
      let slot := if z == 0 then name else s!"{name} (value {z + 1})"
      if expected then s!"{slot} is opened and equals {y}"
      else s!"{slot} is opened and differs from {y}"
  | .after anchor d =>
      s!"{plainAtom oracles kzg zks pws expected anchor}, then {formatDuration d} pass"

/-- `plainAtom` for a signed literal. -/
def plainLit (oracles : List ExecOracleKey) (kzg : List ExecKzgEntry)
    (zks : List WitnessPolyTemplate) (pws : List PublicWitnessTemplate) (l : SignedLit) : String :=
  plainAtom oracles kzg zks pws l.expected l.atom

/-- Join the parts of an "and" / "or" group; a group inside another group is parenthesised. -/
def plainGroup (nested : Bool) (sep : String) (parts : List String) : String :=
  match parts with
  | [one] => one
  | _ =>
      let body := String.intercalate sep parts
      if nested then s!"({body})" else body

mutual

/-- A policy in normal form as one plain phrase: conditions joined with "and" / "or", "at least k
of" for a threshold. `describe` words a single condition (see `plainLit`). -/
def plainMonotone (describe : SignedLit → String) (nested : Bool) : MonotonePolicy → String
  | .lit l =>
      match l.atom with
      | .after _ _ => if nested then s!"({describe l})" else describe l
      | _ => describe l
  | .all ps => plainGroup nested " and " (plainMonotoneList describe ps)
  | .any ps => plainGroup nested " or " (plainMonotoneList describe ps)
  | .thresh k ps =>
      let body :=
        s!"at least {k} of: " ++ String.intercalate "; " (plainMonotoneList describe ps)
      if nested then s!"({body})" else body

/-- `plainMonotone` over the children of a group. -/
def plainMonotoneList (describe : SignedLit → String) : List MonotonePolicy → List String
  | [] => []
  | p :: ps => plainMonotone describe true p :: plainMonotoneList describe ps

end

/-- What can be done next about one condition of a locked secret. The Ledger page draws a control
for it and the server performs it, both from this one description, so they cannot disagree. -/
inductive NextStep where
  /-- The condition is already met on the Ledger. -/
  | done
  /-- The opposite outcome is on the Ledger: this condition can no longer be met. -/
  | dead
  /-- Authority `oid` signs (`expected = true`) or declines (`expected = false`) for `tag`. -/
  | sign (oid : OracleId) (tag : String) (expected : Bool)
  /-- Open value `z` of commitment `pid`. -/
  | openCommitment (pid : String) (z : Nat)
  /-- Prove the private-proof statement. -/
  | prove (a2 a1 a0 y : Nat)
  /-- Reveal a claim code, or solve a puzzle. -/
  | reveal (kind : PubPredKind) (target : Nat)
  /-- Let this many minutes pass. -/
  | advance (minutes : Nat)
  /-- Nothing a person can do: it would take a certificate that the statement has no answer. -/
  | none
  deriving DecidableEq, Inhabited

/-- `otherwise`, unless the Ledger already settles `lit` one way or the other. -/
def nextStepUnlessSettled (valid : List SignedLit) (lit : SignedLit) (otherwise : NextStep) :
    NextStep :=
  if valid.contains lit then .done
  else if valid.contains lit.negate then .dead
  else otherwise

/-- Next step for the condition `(atom, expected)`, given what is attested on the Ledger (`valid`),
the timestamped inclusions (`incLog`) and the clock (`now`). A relative-time condition first needs
its trigger; once that is on the Ledger, the step is to wait out the delay. -/
def nextStepAtom (valid : List SignedLit) (incLog : List ExecInclusionReceipt) (now : Nat)
    (expected : Bool) : EventAtom → NextStep
  | .sig oid tag =>
      nextStepUnlessSettled valid { atom := .sig oid tag, expected := expected }
        (.sign oid tag expected)
  | .time ep =>
      nextStepUnlessSettled valid { atom := .time ep, expected := expected }
        (if expected then .advance (max 1 (ep - now)) else .none)
  | .kzg pid z y =>
      nextStepUnlessSettled valid { atom := .kzg pid z y, expected := expected }
        (.openCommitment pid z)
  | .snark a2 a1 a0 y =>
      nextStepUnlessSettled valid { atom := .snark a2 a1 a0 y, expected := expected }
        (if expected then .prove a2 a1 a0 y else .none)
  | .pubWitness k t =>
      nextStepUnlessSettled valid { atom := .pubWitness k t, expected := expected }
        (if expected then .reveal k t else .none)
  | .after anchor d =>
      nextStepUnlessSettled valid { atom := .after anchor d, expected := expected }
        (match incLog.find? (fun r ↦ r.lit == { atom := anchor, expected := expected }) with
         | some r => .advance (max 1 (r.round + d - now))
         | none => nextStepAtom valid incLog now expected anchor)

mutual

/-- Whether a policy in normal form can still be met when the conditions marked `lost` never will
be: an "and" needs all of its parts, an "or" one of them, a threshold at least `k`. -/
def canStillHold (lost : SignedLit → Bool) : MonotonePolicy → Bool
  | .lit l => !lost l
  | .all ps => canStillHoldCount lost ps == ps.length
  | .any ps => canStillHoldCount lost ps > 0
  | .thresh k ps => canStillHoldCount lost ps ≥ k

/-- How many of `ps` can still be met (see `canStillHold`). -/
def canStillHoldCount (lost : SignedLit → Bool) : List MonotonePolicy → Nat
  | [] => 0
  | p :: ps => (if canStillHold lost p then 1 else 0) + canStillHoldCount lost ps

end

/-- Whether a secret locked under `pol` can still open: no condition it depends on has been
settled the wrong way. A relative-time condition is lost as soon as its trigger is, even though
nothing is ever attested about the waiting period itself. -/
def policyCanStillOpen (valid : List SignedLit) (incLog : List ExecInclusionReceipt) (now : Nat)
    (pol : Policy) : Bool :=
  canStillHold (fun l ↦ nextStepAtom valid incLog now l.expected l.atom == .dead) pol.toNNF

/-- Real-world witness event arising during a randomized **Time Arrow** tick (`stepWorld`). -/
inductive WorldEvent where
  /-- Signer `oid` attests `(tag, expected)`. -/
  | sigEvent (oid : OracleId) (tag : String) (expected : Bool)
  /-- Network prover submits a zero-knowledge proof `zkProof` for `a₂w²+a₁w+a₀=y` (without `w`). -/
  | snarkPos (a2 a1 a0 y : Nat) (zkProof : ExecR1csZkProof)
  /-- Network auditor certifies `a₂w²+a₁w+a₀=y` has no root in `𝔽_q`. -/
  | snarkNeg (a2 a1 a0 y : Nat)
  /-- Solver publicly reveals `w : Nat` satisfying computable predicate `(kind, target)`. -/
  | pubWitnessPos (kind : PubPredKind) (target w : Nat)
  /-- Auditor certifies `(kind, target)` has no witness on its domain. -/
  | pubWitnessNeg (kind : PubPredKind) (target : Nat)
  /-- Data availability node publishes signer-free KZG witness for `polyId(z)` vs `y`. -/
  | kzgEvent (polyId : String) (z : Nat) (y : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Directory of registered public-key authorities (`pk₁ .. pk₃`) plus protocol verifiers. -/
def defaultOracles : List ExecOracleKey := [
  mkDemoOracle "pk1" "Governance Board (pk₁)",
  mkDemoOracle "pk2" "Security Auditor (pk₂)",
  mkDemoOracle "pk3" "Price Oracle (pk₃)",
  mkDemoOracle timeBeaconId "Time",
  mkDemoOracle zkVerifierId "Private Proof Verifier",
  mkDemoOracle pubWitnessId "Public Witness Verifier",
  mkDemoOracle relTimeId "Relative Time Verifier",
  mkDemoOracle logAuthorityId "Timestamp Log"
]

/-- Compact authority role name used inside 184px SVG leaf cards so labels never overflow. -/
def authoritySvgName : OracleId → String
  | "pk1" => "Board"
  | "pk2" => "Auditor"
  | "pk3" => "Oracle"
  | other => other

/-- Compact key label (`Board (pk₁)`, `Auditor (pk₂)`, `Oracle (pk₃)`) displayed inside `SIGN`
cards when signing the secret lock itself. -/
def authorityKeyBadge : OracleId → String
  | "pk1" => "Board (pk₁)"
  | "pk2" => "Auditor (pk₂)"
  | "pk3" => "Oracle (pk₃)"
  | other => other

/-- Only the operational public-key signer entities (`pk₁, pk₂, pk₃`). -/
def signerOracles (oracles : List ExecOracleKey) : List ExecOracleKey :=
  oracles.filter (fun o ↦
    o.id != timeBeaconId && o.id != zkVerifierId && o.id != pubWitnessId &&
      o.id != relTimeId && o.id != logAuthorityId)

/-- Default policy template used when clicking `+ New`. -/
def defaultNewPolicy : Policy :=
  .and [.atom (.sig "pk1" blobScopeTag), .atom (.time 1440)]

/-- Reusable starter **Policies** (templates) in `1. Policies`. -/
def starterPolicies : List SavedPolicy := [
  { id := "single_sig"
    title := "Single Signature"
    policy := .atom (.sig "pk1" blobScopeTag) },
  { id := "timelock"
    title := "Elapsed Time"
    policy := .atom (.time 1440) },
  { id := "data_check"
    title := "Commitment Match"
    policy := .atom (.kzg "trial" 0 1) },
  { id := "secret_proof"
    title := "Private Proof"
    policy := .atom defaultZkAtom },
  { id := "pub_witness"
    title := "Public Witness"
    policy := .atom defaultPwAtom },
  { id := "relative_time"
    title := "Relative Time"
    policy := .after 360 (.atom (.sig "pk1" blobScopeTag)) },
  { id := "htlc_swap"
    title := "Witness-Locked Swap"
    policy := .or [
      .and [
        .atom (.sig "pk1" blobScopeTag),
        .atom defaultPwAtom
      ],
      .atom (.time 1440)
    ] },
  { id := "escrow_timeout"
    title := "Escrow with Timeout"
    policy := .or [
      .and [
        .atom (.sig "pk1" blobScopeTag),
        .atom (.sig "pk2" blobScopeTag)
      ],
      .and [
        .atom (.time 1440),
        .not (.atom (.sig "pk3" blobScopeTag))
      ]
    ] },
  { id := "dead_man_switch"
    title := "Dead-Man Switch"
    policy := .and [
      .after 360 (.atom (.sig "pk1" blobScopeTag)),
      .not (.atom (.sig "pk2" blobScopeTag))
    ] },
  { id := "multi_factor"
    title := "Multi-Factor Release"
    policy := .and [
      .atom (.time 1440),
      .or [
        .atom (.kzg "trial" 0 1),
        .atom defaultZkAtom
      ]
    ] }
]

/-- Zero pre-baked trivial instances: policies are instantiated on the fly directly inside
`Lock Secret` (or from live `Commitments` and `ZK Constraints` on the `Ledger`). -/
def starterInstances : List PolicyInstance := []

/-- Deduplicate a list of `SignedLit`s while preserving first-seen order. -/
def distinctSignedLits (ls : List SignedLit) : List SignedLit :=
  ls.foldl (fun acc l ↦ if acc.contains l then acc else acc ++ [l]) []

/-- When a secret or a chain entry was first posted: the clock round, and how many signed
statements were on the public record before it. Kept by the HTTP layer, never by `update`. An
entry with no stamp was there from the start of the world. -/
structure PostingStamp where
  /-- `secretPostingKey`, `commitmentPostingKey`, `zkPostingKey` or `pwPostingKey` of the entry. -/
  key : String
  /-- Clock round at which it was posted. -/
  round : Nat
  /-- Number of signed statements already on the record when it was posted. -/
  before : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Posting key of the locked secret stored under `blobId`. -/
def secretPostingKey (blobId : String) : String := "secret:" ++ blobId

/-- Posting key of the commitment `pid`. -/
def commitmentPostingKey (pid : String) : String := "com:" ++ pid

/-- Posting key of the private-proof entry `id`. -/
def zkPostingKey (id : String) : String := "zk:" ++ id

/-- Posting key of the public-witness entry `id`. -/
def pwPostingKey (id : String) : String := "pw:" ++ id

/-- Complete verified MVU state for the two-panel `VeriDisclose` application
(`1. Lock Secret` · `2. Ledger`). -/
structure EditorState where
  /-- Active workspace tab (`1` = Lock Secret, `2` = Ledger). -/
  activeTab : Nat := 1
  /-- Policy Templates library (starter + custom). -/
  savedPolicies : List SavedPolicy := starterPolicies
  /-- Optional named Policy Instances (empty by default; templates are edited on the fly). -/
  policyInstances : List PolicyInstance := starterInstances
  /-- Monotonic counter for naming newly created custom templates & instances. -/
  nextCustomIdx : Nat := 1
  /-- Currently selected template ID on `1. Lock Secret`. -/
  activePolicyId : String
  /-- Currently selected instance ID (`""` when editing templates on the fly). -/
  activeInstanceId : String
  /-- Editable title draft for the active template on `1. Lock Secret`. -/
  policyNameDraft : String
  /-- Whether `1. Lock Secret` is currently editing gate/class structure (`true`) or leaf parameters (`false`). -/
  structureMode : Bool := false
  /-- Visual circuit tree displayed on `1. Lock Secret` (`WellFormed` invariant). -/
  canvas : CanvasNode
  /-- Selected node path on `canvas` (`nodeAt?` resolves invariant). -/
  selectedPath : NodePath
  /-- Whether the inline structure bar on `1. Lock Secret` is open. -/
  editingOpen : Bool := true
  /-- Whether the live draft has concrete parameter edits (`true`). -/
  draftDirty : Bool := false
  /-- Leaf `NodePath`s whose numeric target (`y` or `N`) has been explicitly entered by the user. -/
  editedValuePaths : List NodePath := []
  /-- Optional saved `PolicyInstance.id` currently selected in `After Event`. -/
  elapsedTriggerInstId : String := ""
  /-- Optional `PolicyInstance.id` when sealing from an explicit saved instance (`""` = seal `canvas` directly). -/
  lockInstanceId : String
  /-- Parent template ID of `lockCanvas`. -/
  lockPolicyId : String
  /-- Display name of `lockCanvas`. -/
  lockPolicyName : String
  /-- Secondary lock canvas (`WellFormed` invariant). -/
  lockCanvas : CanvasNode
  /-- Public name/label input for the secret being locked on `1. Lock Secret`. -/
  secretNameDraft : String := ""
  /-- Confidential secret plaintext input on `1. Lock Secret`. -/
  secretDraft : String := ""
  /-- Registered signer keys + `Time` + `Private Proof` + `Public Witness` verifiers. -/
  oracles : List ExecOracleKey := defaultOracles
  /-- Public KZG SRS parameters (signer-free Commitment Match WE). -/
  kzgParams : ExecKzgPublicParams := defaultKzgRegistry.1
  /-- Published KZG-committed blobs on the `Commitments Chain`. -/
  kzgEntries : List ExecKzgEntry := defaultKzgRegistry.2
  /-- Public polynomial statements `P(w) ≡ y (mod q)` on the `Private Proofs Chain`. -/
  zkConstraints : List WitnessPolyTemplate := witnessPolyTemplates
  /-- Public mathematical statements `R(target, w)` on the `Public Witnesses Chain`. -/
  pubWitnessEntries : List PublicWitnessTemplate := pubWitnessTemplates
  /-- Current world clock `t` driven by the Time Arrow on `Ledger`. -/
  currentTime : Nat := 0
  /-- Public bulletin of verified leaf witnesses/attestations in the world. -/
  bulletin : List ExecAttestation := []
  /-- Append-only Timestamp Log inclusion receipts `(lit, r₀, sig)` across all event classes. -/
  inclusionLog : List ExecInclusionReceipt := []
  /-- Publicly revealed witness numbers `(atom, w)` published when `Public Witness` conditions fire. -/
  revealedWitnesses : List (EventAtom × Nat) := []
  /-- Concise log of recent events in the shared world. -/
  worldLog : List String := []
  /-- Sealed secrets on the public `Secrets` chain (newest first). -/
  ledger : List LedgerEntry := []
  /-- `blobId`s whose Policy Tree visualization is currently expanded on `Ledger`. -/
  expandedBlobIds : List String := []
  /-- One-line message for the person at the screen. Set by the HTTP layer, never by `update`. -/
  notice : String := ""
  /-- Whether `notice` reports a refused action (`true`) or plain information (`false`). -/
  noticeIsError : Bool := false
  /-- When each secret and each entry registered during the session was posted, in posting order.
  Set by the HTTP layer, never by `update`; it only places entries on the public record. -/
  postedAt : List PostingStamp := []
  deriving Inhabited

/-- Pure initial `EditorState` starting on `1. Lock Secret`. -/
def initialEditorState : EditorState :=
  let firstTpl := starterPolicies.headD
    { id := "single_sig", title := "Single Signature", policy := defaultNewPolicy }
  let tplCanvas := CanvasNode.ofPolicy firstTpl.policy
  { activeTab := 1
    savedPolicies := starterPolicies
    policyInstances := starterInstances
    nextCustomIdx := 1
    activePolicyId := firstTpl.id
    activeInstanceId := ""
    policyNameDraft := firstTpl.title
    structureMode := false
    canvas := tplCanvas
    selectedPath := []
    editingOpen := true
    draftDirty := false
    editedValuePaths := []
    elapsedTriggerInstId := ""
    lockInstanceId := ""
    lockPolicyId := firstTpl.id
    lockPolicyName := firstTpl.title
    lockCanvas := tplCanvas
    secretNameDraft := ""
    secretDraft := ""
    oracles := defaultOracles
    kzgParams := defaultKzgRegistry.1
    kzgEntries := defaultKzgRegistry.2
    zkConstraints := witnessPolyTemplates
    pubWitnessEntries := pubWitnessTemplates
    currentTime := 0
    bulletin := []
    inclusionLog := []
    revealedWitnesses := []
    worldLog := []
    ledger := []
    expandedBlobIds := [] }

/-! ## Public record

Everything on the Ledger that anyone can see, as one list in the order it was posted: the secrets
(as locked boxes), the chain entries, every signed statement, and the moment each secret opened.
It is a view of the state (`bulletin`, `inclusionLog`, `ledger`, the three entry lists), not a
second copy of it. -/

/-- What an entry of the public record is about; it picks the entry's colour. -/
inductive RecordKind where
  | start | secret | commitment | privateProof | publicWitness | signature | clock | unlocked
  deriving DecidableEq, Repr, Inhabited

/-- One entry of the public record. -/
structure RecordItem where
  /-- Id of the entry's block in the page (`rec-0`, `rec-1`, …, oldest first). -/
  anchor : String := ""
  kind : RecordKind := .start
  /-- What was posted, in plain words. -/
  title : String := ""
  /-- A second, quieter line. -/
  detail : String := ""
  /-- Short label on the row this entry belongs to ("Proven", "Opened: 250"). -/
  chip : String := ""
  /-- Clock round shown on the entry, when it is known. -/
  round? : Option Nat := none
  /-- Exact detail for the math view. -/
  math : String := ""
  /-- Posting key of the secret or chain entry this is about (`""` when there is none). -/
  subject : String := ""
  /-- A decline, or a certificate that a statement has no answer. -/
  negative : Bool := false
  /-- The entry that put its subject on the record (a secret locked, a chain entry posted). -/
  isPosting : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A round as a short time beside the clock: the hour alone on the clock's own day ("09:12"),
with the day on any other ("25 Nov, 09:12"). -/
def formatBeaconNear (now r : Nat) : String :=
  let (yr, mo, dy, hr, mn) := beaconRoundToCivil r
  let (yr0, mo0, dy0, _, _) := beaconRoundToCivil now
  let clock := s!"{pad2Nat hr}:{pad2Nat mn}"
  if yr == yr0 && mo == mo0 && dy == dy0 then clock else s!"{dy} {shortMonthName mo}, {clock}"

/-- Smallest `n` in `lo .. hi` with `f n`, for an `f` that stays true once it is true (`hi` when
there is none below it). Binary search; `fuel` bounds the number of halvings. -/
def firstTrueBelow (f : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if lo ≥ hi then lo
      else
        let mid := (lo + hi) / 2
        if f mid then firstTrueBelow f fuel lo mid else firstTrueBelow f fuel (mid + 1) hi

/-- Posting keys of everything that sits on the Ledger: chain entries first, then secrets in the
order they were locked. -/
def postingKeys (s : EditorState) : List String :=
  s.kzgEntries.map (fun e ↦ commitmentPostingKey e.id) ++
    s.zkConstraints.map (fun t ↦ zkPostingKey t.id) ++
    s.pubWitnessEntries.map (fun p ↦ pwPostingKey p.id) ++
    s.ledger.reverse.map (fun e ↦ secretPostingKey e.blob.blobId)

/-- The public record of `s`, oldest first.

Order: signed statements keep the order of the bulletin. A secret or an entry posted during the
session sits where its stamp says (after the statements that were already there). A secret's
"unlocked" entry follows the statement that completed its policy. Entries with no stamp were
there from the start and are counted in the first block.

Not every signed statement is an entry: a commitment opening is shown once (the bulletin carries
one statement per value a policy compares it with), and the clock only when it reaches a deadline
some secret waits for. -/
def publicRecord (s : EditorState) : List RecordItem :=
  let lits := s.bulletin.map ExecAttestation.lit
  let n := lits.length
  let stampOf := fun (key : String) ↦ s.postedAt.find? (·.key == key)
  let receiptRound := fun (l : SignedLit) ↦ (s.inclusionLog.find? (·.lit == l)).map (·.round)
  let keyLabel := fun (oid : OracleId) ↦
    ((s.oracles.find? (·.id == oid)).map (fun o ↦ s!"{o.displayName}, key {o.pubKey.shortLabel}")).getD oid
  let secretNameOf := fun (bid : String) ↦
    ((s.ledger.find? (·.blob.blobId == bid)).map (·.secretName)).getD ""
  let deadlines : List Nat := s.ledger.flatMap fun e ↦
    e.blob.policy.toNNF.leafLiterals.filterMap fun l ↦
      match l.atom with
      | .time ep => some ep
      | _ => none
  -- 1. Signed statements, in bulletin order. Statement `i` sits at position `2 * i + 1`; whatever
  -- was posted when `b` statements were on the record sits at `2 * b`, just before statement `b`.
  let stated : List (Nat × Nat × RecordItem) := (List.zipIdx s.bulletin).filterMap fun (att, i) ↦
    let l := att.lit
    let placed := fun (item : RecordItem) ↦
      some (2 * i + 1, 0, { item with round? := item.round?.orElse fun _ ↦ receiptRound l })
    match l.atom with
    | .sig oid tag =>
        let who := plainAuthorityOf s.oracles oid
        let verb := if l.expected then "signed" else "declined"
        let name := secretNameOf tag
        let what := if name.isEmpty then s!"“{tag}”" else s!"for {name}"
        placed {
          kind := .signature, title := s!"{who} {verb} {what}", chip := s!"{who} {verb}",
          subject := secretPostingKey tag, negative := !l.expected,
          math := s!"signature by {keyLabel oid}" }
    | .kzg pid z y =>
        let seenBefore := (s.bulletin.take i).any fun a ↦
          match a.lit.atom with
          | .kzg p z' _ => p == pid && z' == z
          | _ => false
        if seenBefore then none
        else
          let entry? := s.kzgEntries.find? (·.id == pid)
          let name := (entry?.map ExecKzgEntry.displayName).getD pid
          let slot :=
            if (entry?.map (·.tableEntries.length)).getD 1 ≤ 1 then name
            else s!"{name} (value {z + 1})"
          let value :=
            match entry? with
            | some e => toString (evalPolyModQ e.proverCoeffs z)
            | none => if l.expected then toString y else "?"
          placed {
            kind := .commitment, title := s!"{slot} opened: {value}", chip := s!"Opened: {value}",
            subject := commitmentPostingKey pid,
            math := "KZG opening proof against the commitment, no signer" }
    | .snark a2 a1 a0 y =>
        let entry? := findZkEntry? s.zkConstraints a2 a1 a0 y
        let title := statementTitle s.zkConstraints s.pubWitnessEntries l.atom
        let subject := (entry?.map (fun t ↦ zkPostingKey t.id)).getD ""
        if l.expected then
          placed {
            kind := .privateProof, title := s!"{title} proven", chip := "Proven",
            detail := "the phrase stays private", subject := subject,
            math := s!"zero-knowledge proof checked, signed by {keyLabel zkVerifierId}" }
        else
          placed {
            kind := .privateProof, title := s!"{title} has no solution", chip := "No solution",
            subject := subject, negative := true,
            math := s!"signed by {keyLabel zkVerifierId}" }
    | .pubWitness k t =>
        let entry? := findPwEntry? s.pubWitnessEntries k t
        let title := statementTitle s.zkConstraints s.pubWitnessEntries l.atom
        let subject := (entry?.map (fun p ↦ pwPostingKey p.id)).getD ""
        if l.expected then
          let shown :=
            ((s.revealedWitnesses.find? (fun (a, _) ↦ a == l.atom)).map
              (fun (_, w) ↦ revealedText k w)).getD ""
          let verb := if k == .hashLock then "revealed" else "solved"
          let tail := if shown.isEmpty then "" else s!": {shown}"
          placed {
            kind := .publicWitness, title := s!"{title} {verb}{tail}",
            chip := (if k == .hashLock then "Revealed" else "Solved") ++ tail,
            detail := "now public", subject := subject,
            math := s!"checked on the published value, signed by {keyLabel pubWitnessId}" }
        else
          placed {
            kind := .publicWitness, title := s!"{title} has no answer", chip := "No answer",
            subject := subject, negative := true,
            math := s!"signed by {keyLabel pubWitnessId}" }
    | .time r =>
        if l.expected && deadlines.contains r then
          placed {
            kind := .clock, title := s!"Clock reached {formatBeaconFriendly r}", chip := "Reached",
            round? := some r, math := s!"beacon signature for the round, {keyLabel timeBeaconId}" }
        else none
    | .after anchor d =>
        placed {
          kind := .clock, title := s!"{formatDuration d} waiting period over",
          detail := "since: " ++ plainAtom s.oracles s.kzgEntries s.zkConstraints s.pubWitnessEntries
            l.expected anchor,
          chip := "Waited", math := s!"timestamp receipt plus beacon, signed by {keyLabel relTimeId}" }
  -- 2. Secrets and entries posted during the session, in posting order.
  let secretItem := fun (e : LedgerEntry) (round? : Option Nat) ↦
    ({ kind := .secret, title := s!"{e.secretName} locked", detail := "locked box and its policy",
       chip := "Locked", round? := round?, subject := secretPostingKey e.blob.blobId,
       isPosting := true,
       math := "ciphertext, commitment and policy" } : RecordItem)
  let stamped : List (Nat × Nat × RecordItem) := s.postedAt.filterMap fun st ↦
    let item? : Option RecordItem :=
      ((s.ledger.find? (fun e ↦ secretPostingKey e.blob.blobId == st.key)).map
        (fun e ↦ secretItem e (some st.round))) <|>
      ((s.kzgEntries.find? (fun e ↦ commitmentPostingKey e.id == st.key)).map fun e ↦
        { kind := .commitment, title := s!"{e.displayName} posted", detail := "a hidden value",
          chip := "Posted", round? := some st.round, subject := st.key, isPosting := true,
          math := s!"commitment {e.commitment.shortLabel}" }) <|>
      ((s.zkConstraints.find? (fun t ↦ zkPostingKey t.id == st.key)).map fun t ↦
        { kind := .privateProof, title := s!"{t.title} posted", detail := "lock for a private proof",
          chip := "Posted", round? := some st.round, subject := st.key, isPosting := true,
          math := "the statement a proof must meet" }) <|>
      ((s.pubWitnessEntries.find? (fun p ↦ pwPostingKey p.id == st.key)).map fun p ↦
        { kind := .publicWitness, title := s!"{p.title} posted",
          detail := if p.kind == .hashLock then "lock for a claim code" else "an open puzzle",
          chip := "Posted", round? := some st.round, subject := st.key, isPosting := true,
          math := "the statement a published value must meet" })
    item?.map fun item ↦ (2 * min st.before n, 2, item)
  let unstamped : List (Nat × Nat × RecordItem) := s.ledger.reverse.filterMap fun e ↦
    if (stampOf (secretPostingKey e.blob.blobId)).isSome then none
    else some (0, 2, secretItem e none)
  -- 3. A secret opens with the statement that completes its policy, or as soon as it is locked
  -- when the record already met it.
  let unlocks : List (Nat × Nat × RecordItem) := s.ledger.reverse.filterMap fun e ↦
    if e.unlockedProof?.isNone then none
    else
      let nnf := e.blob.policy.toNNF
      let metBy := fun (k : Nat) ↦ canStillHold (fun l ↦ !(lits.take k).contains l) nnf
      let k := firstTrueBelow metBy (n + 1) 0 n
      let lockPos := min n (((stampOf (secretPostingKey e.blob.blobId)).map (·.before)).getD 0)
      let item : RecordItem :=
        { kind := .unlocked, title := s!"{e.secretName} unlocked", detail := "anyone can read it now",
          chip := "Unlocked", round? := e.unlockedAt?, subject := secretPostingKey e.blob.blobId,
          math := "decryption needs only what is on the record" }
      if k > lockPos then some (2 * k, 1, item) else some (2 * lockPos, 3, item)
  -- 4. What was there from the start.
  let fromStart := fun (keys : List String) ↦ (keys.filter fun k ↦ (stampOf k).isNone).length
  let nCom := fromStart (s.kzgEntries.map fun e ↦ commitmentPostingKey e.id)
  let nZk := fromStart (s.zkConstraints.map fun t ↦ zkPostingKey t.id)
  let nPw := fromStart (s.pubWitnessEntries.map fun p ↦ pwPostingKey p.id)
  let start : RecordItem :=
    { kind := .start, title := "World starts",
      detail := s!"{nCom} commitments, {nZk} private proofs and {nPw} public witnesses are posted",
      chip := "Posted at the start", round? := some 0, subject := "start",
      math := "public keys and parameters are listed in Details" }
  let ordered :=
    ((0, 0, start) :: (stated ++ stamped ++ unstamped ++ unlocks)).mergeSort fun a b ↦
      a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)
  (List.zipIdx ordered).map fun ((_, _, item), i) ↦ { item with anchor := s!"rec-{i}" }

end VeriDisclose.UI
