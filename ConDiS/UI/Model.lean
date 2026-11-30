/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import ConDiS.Wire.Codec

/-!
# Visual Policy Studio, Parameterizer & Live Ledger MVU Model

Organizes `ConDiS` into three dedicated workspaces:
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

namespace ConDiS.UI

open ConDiS.Exec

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

/-- Whether nothing can ever prove the condition `atom` wrong. A claim code is a hash lock and a
private code is a one-way statement: neither has a "no answer" certificate, so a policy that
negates one could never be met through that branch. A waiting period inherits this from the event
that starts it. -/
def cannotBeDisproved : EventAtom → Bool
  | .snark _ _ _ _ => true
  | .pubWitness .hashLock _ => true
  | .after anchor _ => cannotBeDisproved anchor
  | _ => false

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
  /-- Public statement: the point `Y = (a₂·w² + a₁·w + a₀)·G` as one number
  (`CurvePoint.toNat`), for the holder's number `w`. -/
  sampleY : Nat
  /-- Short label for the 184px diagram cards (a truncated `title` is used when this is empty). -/
  shortTitle : String := ""
  /-- Public demo code of a starter entry. Empty for entries registered by a user: their code
  is never stored. -/
  demoSecret : String := ""
  deriving DecidableEq, Inhabited

/-- Starter `Private Proof` entry whose statement is derived from the public demo code `demo`,
exactly as a user-registered code would be. -/
def mkStarterZk (id title shortTitle : String) (a2 a1 a0 : Nat) (demo : String) :
    WitnessPolyTemplate :=
  { id := id, title := title, formula := formatQuadPoly "w" a2 a1 a0, a2 := a2, a1 := a1, a0 := a0,
    sampleY := zkStatementNat a2 a1 a0 (codeToZkScalar a2 a1 a0 demo),
    shortTitle := shortTitle, demoSecret := demo }

/-- Starter entry `Recovery Credential`: the default `Private Proof` wherever one is needed. -/
def recoveryCredential : WitnessPolyTemplate :=
  mkStarterZk "salted_cred" "Recovery Credential" "Recovery" 1 97 1337 "tulip-harbor-42"

/-- Catalog of public statements `P(w)·G = Y` on the `Private Proofs Chain`. -/
def witnessPolyTemplates : List WitnessPolyTemplate := [
  recoveryCredential,
  mkStarterZk "rabin_pass" "Beneficiary Passcode" "Beneficiary" 1 1 0 "maple-quartz-7",
  mkStarterZk "keyed_token" "Auditor Credential" "Auditor" 2 19 257 "audit-token-2026"
]

/-- What a commitment is, in one short phrase. Shown on hover; the same for every commitment. -/
def commitmentTip : String := "Hidden value. Checkable once opened."

/-- What a private code is, in one short phrase. Shown on hover; the same for every entry, so no
entry carries an explanation of its own. -/
def privateCodeTip : String := "A code its holder proves they know. It is never shown."

/-- What a signature entry is, in one short phrase. Shown on hover; the same for every entry. -/
def signatureTip : String :=
  "An authority's signature on the blob of one secret. Public once given."

/-- What a public witness of kind `k` is, in one short phrase. Shown on hover; it depends only on
whether the entry is a claim code or an open puzzle. -/
def publicWitnessTip (k : PubPredKind) : String :=
  if k == .hashLock then "Hash lock. Its code becomes public when used."
  else "Open puzzle. Anyone can work out an answer and publish it."

/-- Statement of `recoveryCredential` as a policy atom (new leaves, starter policies, seed demo). -/
def defaultZkAtom : EventAtom :=
  .snark recoveryCredential.a2 recoveryCredential.a1 recoveryCredential.a0
    recoveryCredential.sampleY

/-- A long number shortened for narrow places (`1234…6789`); short numbers print in full. -/
def shortNat (n : Nat) : String :=
  let s := toString n
  if s.length ≤ 14 then s
  else (s.take 4).toString ++ "…" ++ (s.drop (s.length - 4)).toString

/-- Clean mathematical statement for a `Public Proof` condition `(kind, target)`. -/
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

/-- Public mathematical statement `R(target, w)` registered on the `Public Proofs Chain`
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
  /-- Short label for the 184px diagram cards (a truncated `title` is used when this is empty). -/
  shortTitle : String := ""
  /-- Public demo code of a starter claim-code entry. Empty for entries registered by a user:
  their code is never stored. -/
  demoSecret : String := ""
  deriving DecidableEq, Inhabited

/-- Public demo claim code behind the starter entry `Swap Claim Code`. -/
def demoSwapCode : String := "swap-alpha"

/-- Starter entry `Swap Claim Code`: a real hash lock on `demoSwapCode`, and the default
`Public Proof` wherever one is needed. -/
def swapClaimCode : PublicWitnessTemplate :=
  { id := "pw_code"
    title := "Swap Claim Code"
    kind := .hashLock
    target := hashLockTarget demoSwapCode
    formula := formatPubWitnessFormula .hashLock (hashLockTarget demoSwapCode)
    shortTitle := "Swap code"
    demoSecret := demoSwapCode }

/-- Starter public statements on the `Public Proofs Chain`: one claim code (only its holder can
reveal it) and two open puzzles (anyone can compute the answer). -/
def pubWitnessTemplates : List PublicWitnessTemplate := [
  swapClaimCode,
  { id := "pw_factor"
    title := "Factoring Bounty"
    kind := .factor
    target := 2021
    formula := formatPubWitnessFormula .factor 2021
    shortTitle := "Factoring" },
  { id := "pw_pow"
    title := "Work Puzzle"
    kind := .powNonce
    target := 7
    formula := formatPubWitnessFormula .powNonce 7
    shortTitle := "Work puzzle" }
]

/-- Statement of `swapClaimCode` as a policy atom (new leaves, starter policies, seed demo). -/
def defaultPwAtom : EventAtom :=
  .pubWitness swapClaimCode.kind swapClaimCode.target

/-- Chain entry carrying the `Private Proof` statement `(a2, a1, a0, y)`, when it is listed. -/
def findZkEntry? (zks : List WitnessPolyTemplate) (a2 a1 a0 y : Nat) : Option WitnessPolyTemplate :=
  zks.find? (fun t ↦ t.a2 == a2 && t.a1 == a1 && t.a0 == a0 && t.sampleY == y)

/-- Chain entry carrying the `Public Proof` statement `(k, t)`, when it is listed. -/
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
      | none => "Unlisted code"
  | .pubWitness k t =>
      match findPwEntry? pws k t with
      | some p => p.title
      | none => k.describe t
  | other => other.prettyHuman

/-- Wall-clock label for the page and the activity lines (`"24 Nov 2026, 09:00:01 UTC"`). -/
def formatBeaconFriendly (unixSec : Nat) : String :=
  let (yr, mo, dy, hr, mn, sc) := beaconRoundToCivil unixSec
  s!"{dy} {shortMonthName mo} {yr}, {pad2Nat hr}:{pad2Nat mn}:{pad2Nat sc} UTC"

/-- A span of seconds in days, hours, minutes and seconds (`"1d"`, `"6h"`, `"23h 59m"`, `"15s"`). -/
def formatDurationLong (secs : Nat) : String :=
  let d := secs / 86400
  let h := (secs % 86400) / 3600
  let m := (secs % 3600) / 60
  let s := secs % 60
  let parts :=
    (if d > 0 then [s!"{d}d"] else []) ++
      (if h > 0 then [s!"{h}h"] else []) ++
      (if m > 0 then [s!"{m}m"] else []) ++
      (if s > 0 || secs == 0 then [s!"{s}s"] else [])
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
the authorities and the chain entries; no formula is printed.

`named` decorates each name it prints, given the event the name belongs to: the identity for plain
text, or a wrapper that turns the name into a link to its chain entry. -/
def plainAtomWith (named : EventAtom → String → String) (oracles : List ExecOracleKey)
    (kzg : List ExecKzgEntry) (zks : List WitnessPolyTemplate) (pws : List PublicWitnessTemplate)
    (expected : Bool) : EventAtom → String
  | .sig oid tag =>
      let who := named (.sig oid tag) (plainAuthorityOf oracles oid)
      if expected then s!"{who} signs" else s!"{who} declines"
  | .time ep =>
      if expected then s!"the clock reaches {formatBeaconFriendly ep}"
      else s!"the clock is still before {formatBeaconFriendly ep}"
  | .snark a2 a1 a0 y =>
      let title := named (.snark a2 a1 a0 y) (statementTitle zks pws (.snark a2 a1 a0 y))
      if expected then s!"{title} is proven" else s!"{title} is proved wrong"
  | .pubWitness k t =>
      let title := named (.pubWitness k t) (statementTitle zks pws (.pubWitness k t))
      if !expected then s!"{title} is shown to have no answer"
      else if k == .hashLock then s!"{title} is revealed"
      else s!"{title} is solved"
  | .kzg pid z y =>
      let name :=
        named (.kzg pid z y) ((kzg.find? (·.id == pid)).map ExecKzgEntry.displayName |>.getD pid)
      let slot := if z == 0 then name else s!"{name} (value {z + 1})"
      if expected then s!"{slot} is opened and equals {y}"
      else s!"{slot} is opened and differs from {y}"
  | .after anchor d =>
      s!"{plainAtomWith named oracles kzg zks pws expected anchor}, then {formatDuration d} pass"

/-- `plainAtomWith` with names as plain text. -/
def plainAtom (oracles : List ExecOracleKey) (kzg : List ExecKzgEntry)
    (zks : List WitnessPolyTemplate) (pws : List PublicWitnessTemplate) (expected : Bool)
    (atom : EventAtom) : String :=
  plainAtomWith (fun _ name ↦ name) oracles kzg zks pws expected atom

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
  /-- Nothing a person can do: the condition needs something proved wrong that nothing can
  disprove, or a "no answer" certificate that only the solver of an open puzzle can give. -/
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
  mkDemoOracle pubWitnessId "Public Proof Verifier",
  mkDemoOracle relTimeId "Relative Time Verifier",
  mkDemoOracle logAuthorityId "Timestamp Log"
]

/-- Convert an ASCII decimal string (`"1"`, `"12"`) into Unicode subscript digits (`"₁"`, `"₁₂"`). -/
def digitsSubscript (s : String) : String :=
  String.ofList <| s.toList.map fun c ↦
    match c with
    | '0' => '₀' | '1' => '₁' | '2' => '₂' | '3' => '₃' | '4' => '₄'
    | '5' => '₅' | '6' => '₆' | '7' => '₇' | '8' => '₈' | '9' => '₉'
    | other => other

/-- Symbolic key name for an authority (`"pk1"` → `"pk₁"`, `"pk4"` → `"pk₄"`). -/
def oraclePkSymbol (oid : OracleId) : String :=
  if oid.startsWith "pk" then
    let rest := (oid.drop 2).toString
    if !rest.isEmpty && rest.toList.all Char.isDigit then s!"pk{digitsSubscript rest}"
    else oid
  else oid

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

/-- Compact key label displayed inside `184px` `SIGN` cards, resolving user-registered authorities
from `oracles` while preserving the canonical starter labels (`Board (pk₁)`, etc.). -/
def authorityCardBadge (oracles : List ExecOracleKey) (oid : OracleId) : String :=
  match oid with
  | "pk1" => "Board (pk₁)"
  | "pk2" => "Auditor (pk₂)"
  | "pk3" => "Oracle (pk₃)"
  | _ =>
      let sym := oraclePkSymbol oid
      match oracles.find? (·.id == oid) with
      | none => sym
      | some o =>
          let base := plainAuthorityName o.displayName
          let short := if base.length ≤ 7 then base else (base.take 6).toString ++ "…"
          s!"{short} ({sym})"

/-- Only the operational public-key signer entities (`pk₁, pk₂, pk₃`). -/
def signerOracles (oracles : List ExecOracleKey) : List ExecOracleKey :=
  oracles.filter (fun o ↦
    o.id != timeBeaconId && o.id != zkVerifierId && o.id != pubWitnessId &&
      o.id != relTimeId && o.id != logAuthorityId)

/-- Default policy template used when clicking `+ New`. -/
def defaultNewPolicy : Policy :=
  .and [.atom (.sig "pk1" blobScopeTag), .atom (.time 86400)]

/-- Reusable starter **Policies** (templates) in `Lock Secret`. -/
def starterPolicies : List SavedPolicy := [
  { id := "single_sig"
    title := "Signature"
    policy := .atom (.sig "pk1" blobScopeTag) },
  { id := "timelock"
    title := "Time"
    policy := .atom (.time 86400) },
  { id := "data_check"
    title := "Commitment"
    policy := .atom (.kzg "trial" 0 1) },
  { id := "secret_proof"
    title := "Private Proof"
    policy := .atom defaultZkAtom },
  { id := "pub_witness"
    title := "Public Proof"
    policy := .atom defaultPwAtom },
  { id := "time_after_sig"
    title := "Time after Signature"
    policy := .after 21600 (.atom (.sig "pk1" blobScopeTag)) },
  { id := "time_after_reveal"
    title := "Time after Reveal"
    policy := .after 21600 (.atom defaultPwAtom) },
  { id := "htlc_swap"
    title := "Hash-Locked Swap"
    policy := .or [
      .and [
        .atom (.sig "pk1" blobScopeTag),
        .atom defaultPwAtom
      ],
      .atom (.time 86400)
    ] },
  { id := "escrow_timeout"
    title := "Escrow with Timeout"
    policy := .or [
      .and [
        .atom (.sig "pk1" blobScopeTag),
        .atom (.sig "pk2" blobScopeTag)
      ],
      .atom (.time 86400)
    ] },
  { id := "multi_factor"
    title := "Multi-Factor Release"
    policy := .and [
      .atom (.time 86400),
      .or [
        .atom (.kzg "trial" 0 1),
        .atom defaultZkAtom
      ]
    ] },
  -- Any two of three authorities sign: the `k`-of-`n` gate on its own.
  -- ANCHOR: starterQuorum
  { id := "quorum"
    title := "Quorum"
    policy := .threshold 2 [
      .atom (.sig "pk1" blobScopeTag),
      .atom (.sig "pk2" blobScopeTag),
      .atom (.sig "pk3" blobScopeTag)
    ] },
  -- ANCHOR_END: starterQuorum
  -- The owner opens it at any time with a private code; after a waiting period, any two of
  -- three trustees can open it instead.
  -- ANCHOR: starterVaultRecovery
  { id := "vault_recovery"
    title := "Vault Recovery"
    policy := .or [
      .atom defaultZkAtom,
      .and [
        .atom (.time 86400),
        .threshold 2 [
          .atom (.sig "pk1" blobScopeTag),
          .atom (.sig "pk2" blobScopeTag),
          .atom (.sig "pk3" blobScopeTag)
        ]
      ]
    ] }
  -- ANCHOR_END: starterVaultRecovery
]

/-- Whether `sp` is one of the built-in atomic templates, listed under "Atomic": a starter template
whose starter policy is one condition, possibly negated. The other starter templates are listed
under "Composed", and policies made with `+ New` under "Custom". This is decided from
`starterPolicies` and `isCustom`, not from `sp.policy`, so editing a policy never moves it to
another group. -/
def SavedPolicy.isAtomic (sp : SavedPolicy) : Bool :=
  !sp.isCustom &&
    starterPolicies.any fun t ↦
      t.id == sp.id &&
        match t.policy with
        | .atom _ | .not (.atom _) => true
        | _ => false

/-- Zero pre-baked trivial instances: policies are instantiated on the fly directly inside
`Lock Secret` (or from live `Commitments` and `ZK Constraints` on the `Ledger`). -/
def starterInstances : List PolicyInstance := []

/-- Deduplicate a list of `SignedLit`s while preserving first-seen order. -/
def distinctSignedLits (ls : List SignedLit) : List SignedLit :=
  ls.foldl (fun acc l ↦ if acc.contains l then acc else acc ++ [l]) []

/-- Complete verified MVU state for the two-panel `ConDiS` application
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
  /-- `NodePath`s on `canvas` whose entity/entry/duration parameter has been chosen by the user. -/
  selectedFeedPaths : List NodePath := []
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
  /-- Registered signer keys + `Time` + `Private Proof` + `Public Proof` verifiers. -/
  oracles : List ExecOracleKey := defaultOracles
  /-- Public KZG SRS parameters (signer-free Commitment Match WE). -/
  kzgParams : ExecKzgPublicParams := defaultKzgRegistry.1
  /-- Published KZG-committed blobs on the `Commitments Chain`. -/
  kzgEntries : List ExecKzgEntry := defaultKzgRegistry.2
  /-- Public statements `P(w)·G = Y` on the `Private Proofs Chain`. -/
  zkConstraints : List WitnessPolyTemplate := witnessPolyTemplates
  /-- Public mathematical statements `R(target, w)` on the `Public Proofs Chain`. -/
  pubWitnessEntries : List PublicWitnessTemplate := pubWitnessTemplates
  /-- Unix UTC timestamp (in seconds) when the current world started (`Rewind` returns here). -/
  startTime : Nat := defaultStartUnixSec
  /-- Current UTC timestamp (in Unix seconds) on `Ledger`. -/
  currentTime : Nat := defaultStartUnixSec
  /-- Whether the automatic `1 s` Ledger clock is paused (`false` = running). -/
  clockPaused : Bool := false
  /-- Public bulletin of verified leaf witnesses/attestations in the world. -/
  bulletin : List ExecAttestation := []
  /-- Append-only Timestamp Log inclusion receipts `(lit, r₀, sig)` across all event classes. -/
  inclusionLog : List ExecInclusionReceipt := []
  /-- Publicly revealed witness numbers `(atom, w)` published when `Public Proof` conditions fire. -/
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
  deriving Inhabited

/-- Pure initial `EditorState` starting on `1. Lock Secret`. -/
def initialEditorState : EditorState :=
  let firstTpl := starterPolicies.headD
    { id := "single_sig", title := "Signature", policy := defaultNewPolicy }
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
    selectedFeedPaths := []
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
    startTime := defaultStartUnixSec
    currentTime := defaultStartUnixSec
    bulletin := []
    inclusionLog := []
    revealedWitnesses := []
    worldLog := []
    ledger := []
    expandedBlobIds := [] }

/-- Whether the policy open on `Lock Secret` is a built-in template, atomic or composed. Built-in
templates are fixed: `Lock Secret` offers neither renaming them nor editing their structure. Only
policies made with `+ New` (the "Custom" group) can be edited. -/
def EditorState.activePolicyIsFixed (s : EditorState) : Bool :=
  match s.savedPolicies.find? (·.id == s.activePolicyId) with
  | some sp => !sp.isCustom
  | none => false

/-- The authorities already chosen for the other signatures in the group of the signature at
`path`. The group is the gate right above it (`AND`, `OR`, `k of n`); only signatures on the same
statement `tag` count, and only those whose authority was chosen. One signature meets every
condition that names its authority, so a group must not name an authority twice: a `2 of 3` could
otherwise be met by one signer. A signature that is the whole policy has no group. -/
def EditorState.takenSigners (s : EditorState) (path : NodePath) (tag : String) :
    List OracleId :=
  if path.isEmpty then []
  else
    let parent := path.dropLast
    match s.canvas.nodeAt? parent with
    | some (.gate _ cs) =>
        (List.zipIdx cs).filterMap fun (c, i) ↦
          let p := parent ++ [i]
          match c with
          | .leaf (.sig oid t) =>
              if p != path && t == tag && s.selectedFeedPaths.contains p then some oid else none
          | _ => none
    | _ => []

/-- The first authority that is chosen for two signatures of one group on `s.canvas`, if any
(see `EditorState.takenSigners`). -/
def EditorState.repeatedSigner? (s : EditorState) : Option OracleId :=
  s.canvas.collectLeafPaths.findSome? fun (p, a) ↦
    match a with
    | .sig oid tag =>
        if s.selectedFeedPaths.contains p && (s.takenSigners p tag).contains oid then some oid
        else none
    | _ => none

/-- The events a policy depends on: the base event of each of its conditions (a waiting period
counts as the event that starts it), each once, in the order they appear. -/
def policyDependencies (pol : Policy) : List EventAtom :=
  (pol.toNNF.leafLiterals.map (·.atom.baseAtom)).foldl
    (fun acc a ↦ if acc.contains a then acc else acc ++ [a]) []

/-- Every signature that a secret on the Ledger asks for, as (authority, tag) pairs, each once:
secrets in the order they were locked, conditions in the order of each policy. These are the
entries of the Signatures Chain, and the only signatures the HTTP layer will give. -/
def signatureRequests (s : EditorState) : List (OracleId × String) :=
  (s.ledger.reverse.flatMap fun e ↦ policyDependencies e.blob.policy).foldl
    (fun acc a ↦
      match a with
      | .sig oid tag => if acc.contains (oid, tag) then acc else acc ++ [(oid, tag)]
      | _ => acc) []

end ConDiS.UI
