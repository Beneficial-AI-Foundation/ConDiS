/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

public import VeriDisclose.UI.Style
public import VeriDisclose.UI.Update

/-!
# Minimal Two-Panel SVG & HTML Renderer (`Lock Secret` · `Ledger`)

1. **`Policies` (`activeTab = 1`)**: Browse atomic & composed policy templates, read their
   unlock semantics, inspect or create **Named Policy Instances** for each template, and optionally
   edit gate/condition structure (`Edit Structure`).
2. **`Secret` (`activeTab = 2`)**: Minimal instance picker — simply pick any Named Policy Instance,
   visualise its concrete circuit, and lock a named secret onto the Ledger.
3. **`Ledger` (`activeTab = 3`)**: **Time Arrow** world simulation + locked secrets with clickable
   instance pills that unfold live **Evaluated Policy Trees** (displaying revealed `w` for
   `Public Proof` vs. hidden `w` for `Private Proof`).
-/

@[expose] public section

namespace VeriDisclose.UI

open VeriDisclose.Exec
open VeriDisclose.Wire

/-- Escape user-supplied text for safe HTML attribute/text interpolation. -/
def escapeHtml (s : String) : String :=
  s.foldl (fun acc ch ↦
    match ch with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | '"' => acc ++ "&quot;"
    | '\'' => acc ++ "&#39;"
    | c => acc.push c) ""

/-- Escape a string for safe inclusion inside a single-quoted JS string literal in `onclick`. -/
def escapeJsSingle (s : String) : String :=
  s.foldl (fun acc ch ↦
    match ch with
    | '\\' => acc ++ "\\\\"
    | '\'' => acc ++ "\\'"
    | '"' => acc ++ "&quot;"
    | '<' => acc ++ "\\x3c"
    | '>' => acc ++ "\\x3e"
    | '\n' => acc ++ " "
    | c => acc.push c) ""

/-- A line of exact math (a formula or a hex tag) under the row it belongs to. It is
hidden unless the page carries the `math-on` class, which the "Show math" switch in the top bar
toggles. `html` is inserted as is, so callers escape any text. The comment markers let the test
suite cut these parts out when it checks that the plain view shows no formula. -/
def mathLine (html : String) : String :=
  s!"<!--math--><div class=\"math\">{html}</div><!--/math-->"

/-- Inline variant of `mathLine`. Inside a flex row it still takes a line of its own. -/
def mathInline (html : String) : String :=
  s!"<!--math--><span class=\"math\">{html}</span><!--/math-->"

/-- The two parts of a statement in the math view: what is public, and what the witness is. -/
def mathParts (publicHtml witnessHtml : String) : String :=
  s!"<span class=\"math-part\"><b>Public:</b> {publicHtml}</span>" ++
    s!"<span class=\"math-part\"><b>Witness:</b> {witnessHtml}</span>"

/-- Exact statement of a `Private Proof` for the math view, as HTML: the public point, and the
witness, which is never published. Rows show a short label of the point; `full` (Details) prints
both coordinates. The coordinates are read off the number by arithmetic: the point is never
decoded here. -/
def zkMathText (a2 a1 a0 y : Nat) (full : Bool := false) : String :=
  let coord := fun (c : Nat) ↦ "0x" ++ bytesToHex (natToBytesBE (c % (1 <<< 520)) 65)
  let pointHtml :=
    if full then s!"the point Y = (x, y) with x = {coord (y >>> 520)} and y = {coord y}"
    else s!"the point Y = <span style=\"white-space:nowrap;\">{zkPointShort y}</span>"
  mathParts pointHtml
    (s!"the number w made from the private code, with " ++
      s!"({escapeHtml (formatQuadPoly "w" a2 a1 a0)})·G = Y. It is never " ++
      "published: a zero-knowledge proof shows that its holder knows it.")

/-- What is public about a `Public Proof` statement, for the math view (HTML). -/
def pwPublicMath (k : PubPredKind) (t : Nat) : String :=
  match k with
  | .hashLock => s!"the lock y = 0x{bytesToHex (natToBytesBE t 32)}"
  | .factor => s!"the number N = {t}"
  | .powNonce => s!"the puzzle number s = {t}"
  | .hashMod => s!"the tag t = {t % 1000}"
  | .discreteLog => s!"the value y = {t % 65537}"

/-- The witness of a `Public Proof` statement, for the math view (HTML): what has to be
published, and the check it must pass. -/
def pwWitnessMath (k : PubPredKind) (t : Nat) : String :=
  match k with
  | .hashLock => s!"a code (text) with SHA-256(“{escapeHtml claimCodeDomain}” ‖ code) = y"
  | .factor => "a number w with 1 &lt; w &lt; N that divides N"
  | .powNonce =>
      s!"a number w ≤ 4096 with SHA-256(“{t}:” ‖ w) &lt; 2^247 (nine leading zero bits)"
  | .hashMod => "a number w ≤ 2000 with SHA-256(w) mod 1000 = t"
  | .discreteLog => "a number w ≤ 2000 with 5^w mod 65537 = y"

/-- Exact statement of a `Public Proof` for the math view, as HTML: the public object, and the
witness that meets the condition once it is published. -/
def pwMathText (k : PubPredKind) (t : Nat) : String :=
  mathParts (pwPublicMath k t) (pwWitnessMath k t ++ ". Publishing it meets the condition.")

/-- The object behind a `Public Proof` condition and what meets it, in a few plain words. Shown
beside the entry on `Lock Secret`; the exact object is in the math view (`pwMathText`). -/
def pwPlainObject (k : PubPredKind) (t : Nat) : String :=
  match k with
  | .hashLock => "hash lock · met when its code is published"
  | .factor => s!"factoring puzzle on {t} · met when a factor is published"
  | .powNonce => s!"work puzzle no. {t} · met when a number that passes its hash test is published"
  | .hashMod => "hash-tag puzzle · met when a number with that tag is published"
  | .discreteLog => "exponent puzzle · met when the exponent is published"

/-- Look up the human-friendly display name of a sealed KZG batch (`"audit"` → `"Sealed Audit Report"`). -/
def recordDisplayName (entries : List ExecKzgEntry) (pid : String) : String :=
  match entries.find? (fun e ↦ e.id == pid) with
  | some e => e.displayName
  | none => pid

/-- Short human-readable commitment label (`"trial"` → `"Trial"`, `"exam"` → `"Contest"`,
`"offer"` → `"Offer"`, `"draw"` → `"Ticket"`, `"audit"` → `"Audit"`, or custom name). -/
def commSymbol (entries : List ExecKzgEntry) (pid : String) : String :=
  match pid with
  | "trial" => "Trial"
  | "exam" => "Contest"
  | "offer" => "Offer"
  | "draw" => "Ticket"
  | "audit" => "Audit"
  | _ =>
      match entries.find? (fun e ↦ e.id == pid) with
      | some e =>
          if e.displayName.length > 10 then (e.displayName.take 9).toString ++ "…"
          else e.displayName
      | none => pid

/-- Format left-hand side of a single-blob commitment check (`Trial`, `Offer`, `My Bid`;
only appends `[#z]` for multi-index tables with `z > 0` or `length > 1`). -/
def formatCommLhs (entries : List ExecKzgEntry) (pid : String) (z : Nat) : String :=
  let base := commSymbol entries pid
  let len := (entries.find? (·.id == pid)).map (fun e ↦ e.tableEntries.length) |>.getD 1
  if z == 0 && len ≤ 1 then base
  else s!"{base}[#{z}]"

/-- Label of a chain entry on a `184px` diagram card: its `shortTitle`, or its title cut to fit. -/
def cardLabel (shortTitle title : String) : String :=
  if !shortTitle.isEmpty then shortTitle
  else if title.length ≤ 12 then title
  else (title.take 11).toString ++ "…"

/-- Format a `Private Proof` statement compactly for `184px` SVG pills: the chain entry's card
label when it is listed. -/
def compactZkLabel (zks : List WitnessPolyTemplate) (a2 a1 a0 y : Nat) : String :=
  match findZkEntry? zks a2 a1 a0 y with
  | some t => cardLabel t.shortTitle t.title
  | none => "Unlisted code"

/-- Format a `Public Proof` statement compactly for `184px` SVG pills (using its named title
on the `Public Proofs Chain` when registered, or falling back to `k.describe t`). -/
def compactPubWitnessLabel (pws : List PublicWitnessTemplate) (k : PubPredKind) (t : Nat) :
    String :=
  match findPwEntry? pws k t with
  | some p => cardLabel p.shortTitle p.title
  | none =>
      let desc := k.describe t
      if desc.length > 13 then (desc.take 11).toString ++ "…" else desc

/-- Chain entry id of the `Private Proof` statement `(a2, a1, a0, y)`, or `""` when it is not on the
`Private Proofs Chain`. The page names statements by entry id: their numbers never pass through
the browser, where large ones would be rounded. -/
def zkEntryId (zks : List WitnessPolyTemplate) (a2 a1 a0 y : Nat) : String :=
  match findZkEntry? zks a2 a1 a0 y with
  | some t => t.id
  | none => ""

/-- Chain entry id of the `Public Proof` statement `(k, t)`, or `""` when it is unlisted. -/
def pwEntryId (pws : List PublicWitnessTemplate) (k : PubPredKind) (t : Nat) : String :=
  match findPwEntry? pws k t with
  | some p => p.id
  | none => ""

/-- `<option>` list for picking a `Private Proof` chain entry by id. When `curId = ""`, keeps a
disabled placeholder (`placeholder`), so the picker never shows a wrong or pre-filled selection. -/
def renderZkOptions (zks : List WitnessPolyTemplate) (curId : String)
    (placeholder : String := "Choose private proof...") : String :=
  let unlisted :=
    if curId.isEmpty then
      s!"<option value=\"\" selected disabled>{escapeHtml placeholder}</option>"
    else ""
  let opts := String.intercalate "" <| zks.map fun t ↦
    let sel := if t.id == curId then "selected" else ""
    s!"<option value=\"{escapeHtml t.id}\" {sel}>{escapeHtml t.title}</option>"
  unlisted ++ opts ++ "<option value=\"__new__\">+ New private code...</option>"

/-- `<option>` list for picking a `Public Proof` chain entry by id (`unlistedLabel` names a
statement that is not on the chain). -/
def renderPwOptions (pws : List PublicWitnessTemplate) (curId unlistedLabel : String) : String :=
  let unlisted :=
    if curId.isEmpty then
      s!"<option value=\"\" selected disabled>{escapeHtml unlistedLabel}</option>"
    else ""
  let opts := String.intercalate "" <| pws.map fun p ↦
    let sel := if p.id == curId then "selected" else ""
    s!"<option value=\"{escapeHtml p.id}\" {sel}>{escapeHtml p.title}</option>"
  unlisted ++ opts ++ "<option value=\"__new__\">+ New claim code...</option>"

/-- What a policy waits for, as one plain phrase ("Governance Board (pk₁) signs and …"), built over
its normal form with the names of the authorities and chain entries known to `s`. -/
def policySentence (s : EditorState) (pol : Policy) : String :=
  plainMonotone (plainLit s.oracles s.kzgEntries s.zkConstraints s.pubWitnessEntries) false
    pol.toNNF

/-! ## 1. Schematic SVG Renderer (`Policies` & `Secret`) -/

/-- Render a directional left-to-right Bezier `<path>` wire in SVG with arrowhead. -/
def renderSvgWire (w : PositionedWire) : String :=
  let midX := (w.x1 + w.x2) / 2
  s!"<path d=\"M {w.x1} {w.y1} C {midX} {w.y1}, {midX} {w.y2}, {w.x2} {w.y2}\" fill=\"none\" stroke=\"#64748b\" stroke-width=\"2\" marker-end=\"url(#vdArrow)\"/>"

/-- Render the target `Secret` node on the right end of a policy diagram: a double ring (drawn
like an accepting state) around a keyhole. `leftX` is the left edge of its 46-unit footprint. -/
def renderSecretLockBox (leftX cy : Nat) : String :=
  s!"<g transform=\"translate({leftX + 23} {cy})\" data-tip=\"Secret\">
    <circle r=\"21\" fill=\"#f8fafc\" stroke=\"#334155\" stroke-width=\"1.5\"/>
    <circle r=\"14\" fill=\"none\" stroke=\"#1e293b\" stroke-width=\"3.4\"/>
    <circle cy=\"-3.07\" r=\"3.23\" fill=\"#1e293b\"/>
    <path d=\"M-1.62 -0.98L-2.76 5.86H2.76L1.62 -0.98Z\" fill=\"#1e293b\"/>
  </g>"

/-- Render a schematic gate or leaf card in SVG. -/
def renderSvgNode (oracles : List ExecOracleKey) (entries : List ExecKzgEntry)
    (zks : List WitnessPolyTemplate) (pws : List PublicWitnessTemplate)
    (selectedFeeds editedPaths : List NodePath)
    (isTemplate canSelect showHalo : Bool)
    (selectedPath : NodePath) (pn : PositionedNode) : String :=
  let isSelected := showHalo && pn.path == selectedPath
  let hasFeed := selectedFeeds.contains pn.path
  let pathStr := formatNodePath pn.path
  let strokeW := if isSelected then "2.6" else "1.5"
  let dashLeaf := if (isTemplate || !hasFeed) && !isSelected then "stroke-dasharray=\"5,3\"" else ""
  let clickAttr :=
    if canSelect then s!"onclick=\"sendAction(\{kind:'selectNode', path:'{pathStr}'})\""
    else ""
  let clsAttr := if canSelect then "class=\"svg-node\"" else ""
  let selHalo :=
    if isSelected then
      match pn.node with
      | .gate (.afterGate _) _ =>
          s!"<rect x=\"{pn.cx - 69}\" y=\"{pn.cy - 25}\" width=\"138\" height=\"50\" rx=\"13\" fill=\"none\" stroke=\"#14b8a6\" stroke-width=\"2\" stroke-dasharray=\"4,3\"/>"
      | .gate _ _ =>
          s!"<rect x=\"{pn.cx - 59}\" y=\"{pn.cy - 25}\" width=\"118\" height=\"50\" rx=\"13\" fill=\"none\" stroke=\"#14b8a6\" stroke-width=\"2\" stroke-dasharray=\"4,3\"/>"
      | .leaf _ =>
          s!"<rect x=\"{pn.cx - 98}\" y=\"{pn.cy - 27}\" width=\"196\" height=\"54\" rx=\"12\" fill=\"none\" stroke=\"#14b8a6\" stroke-width=\"2\" stroke-dasharray=\"4,3\"/>"
    else ""
  match pn.node with
  | .gate kind cs =>
      let (gateTitle, headerCol, outerW, innerW) :=
        match kind with
        | .andGate => ("AND", "#0f766e", 108, 82)
        | .orGate => ("OR", "#2563eb", 108, 82)
        | .notGate => ("NOT", "#7c3aed", 108, 82)
        | .afterGate d =>
            let lbl :=
              if isTemplate then "AFTER a delay"
              else if !hasFeed then "AFTER +?"
              else s!"AFTER +{formatDuration d}"
            (lbl, "#4338ca", 128, 104)
        | .thresholdGate k => (s!"{k} of {cs.length}", "#b45309", 108, 82)
      let borderCol :=
        match kind with
        | .afterGate _ => if isSelected then "#4338ca" else "#818cf8"
        | _ => if isSelected then "#0f766e" else "#cbd5e1"
      let cardBg := match kind with | .afterGate _ => "#eef2ff" | _ => "#ffffff"
      s!"<g {clsAttr} {clickAttr}>
        {selHalo}
        <rect x=\"{pn.cx - outerW / 2}\" y=\"{pn.cy - 20}\" width=\"{outerW}\" height=\"40\" rx=\"10\" fill=\"{cardBg}\" stroke=\"{borderCol}\" stroke-width=\"{strokeW}\"/>
        <rect x=\"{pn.cx - innerW / 2}\" y=\"{pn.cy - 11}\" width=\"{innerW}\" height=\"22\" rx=\"6\" fill=\"{headerCol}\"/>
        <text x=\"{pn.cx}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#ffffff\" font-size=\"11\" font-weight=\"700\">{escapeHtml gateTitle}</text>
      </g>"
  | .leaf atom =>
      match atom with
      | .sig oid _ =>
          let rhs :=
            if isTemplate then "any authority"
            else if !hasFeed then "authority ?"
            else authorityCardBadge oracles oid
          let borderCol := if isSelected then "#0f766e" else "#94a3b8"
          s!"<g {clsAttr} {clickAttr}>
            {selHalo}
            <rect x=\"{pn.cx - 92}\" y=\"{pn.cy - 22}\" width=\"184\" height=\"44\" rx=\"10\" fill=\"#ffffff\" stroke=\"{borderCol}\" stroke-width=\"{strokeW}\" {dashLeaf}/>
            <rect x=\"{pn.cx - 82}\" y=\"{pn.cy - 11}\" width=\"42\" height=\"22\" rx=\"5\" fill=\"#0f766e\"/>
            <text x=\"{pn.cx - 61}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#ffffff\" font-size=\"9.5\" font-weight=\"700\">SIGN</text>
            <text x=\"{pn.cx + 22}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#0f172a\" font-family=\"JetBrains Mono, monospace\" font-size=\"10.5\" font-weight=\"700\">{escapeHtml rhs}</text>
          </g>"
      | .time delta =>
          let rhs :=
            if isTemplate then "after a delay"
            else if !hasFeed then "Now + ?"
            else s!"Now + {formatDuration delta}"
          let borderCol := if isSelected then "#4338ca" else "#818cf8"
          s!"<g {clsAttr} {clickAttr}>
            {selHalo}
            <rect x=\"{pn.cx - 92}\" y=\"{pn.cy - 22}\" width=\"184\" height=\"44\" rx=\"10\" fill=\"#eef2ff\" stroke=\"{borderCol}\" stroke-width=\"{strokeW}\" {dashLeaf}/>
            <rect x=\"{pn.cx - 82}\" y=\"{pn.cy - 11}\" width=\"42\" height=\"22\" rx=\"5\" fill=\"#4338ca\"/>
            <text x=\"{pn.cx - 61}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#ffffff\" font-size=\"9.5\" font-weight=\"700\">TIME</text>
            <text x=\"{pn.cx + 22}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#1e1b4b\" font-family=\"JetBrains Mono, monospace\" font-size=\"10.4\" font-weight=\"700\">{escapeHtml rhs}</text>
          </g>"
      | .after _ d =>
          let rhs :=
            if isTemplate then "a delay"
            else if !hasFeed then "+?"
            else s!"+{formatDuration d}"
          let borderCol := if isSelected then "#4338ca" else "#818cf8"
          s!"<g {clsAttr} {clickAttr}>
            {selHalo}
            <rect x=\"{pn.cx - 92}\" y=\"{pn.cy - 22}\" width=\"184\" height=\"44\" rx=\"10\" fill=\"#eef2ff\" stroke=\"{borderCol}\" stroke-width=\"{strokeW}\" {dashLeaf}/>
            <rect x=\"{pn.cx - 82}\" y=\"{pn.cy - 11}\" width=\"44\" height=\"22\" rx=\"5\" fill=\"#4338ca\"/>
            <text x=\"{pn.cx - 60}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#ffffff\" font-size=\"9.5\" font-weight=\"700\">AFTER</text>
            <text x=\"{pn.cx + 23}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#1e1b4b\" font-family=\"JetBrains Mono, monospace\" font-size=\"10.2\" font-weight=\"700\">{escapeHtml rhs}</text>
          </g>"
      | .snark a2 a1 a0 y =>
          let rhs :=
            if isTemplate then "a private code"
            else if !hasFeed then "proof ?"
            else compactZkLabel zks a2 a1 a0 y
          let borderCol := if isSelected then "#6542ad" else "#b3a1e0"
          s!"<g {clsAttr} {clickAttr}>
            {selHalo}
            <rect x=\"{pn.cx - 92}\" y=\"{pn.cy - 22}\" width=\"184\" height=\"44\" rx=\"10\" fill=\"#f7f5fd\" stroke=\"{borderCol}\" stroke-width=\"{strokeW}\" {dashLeaf}/>
            <rect x=\"{pn.cx - 84}\" y=\"{pn.cy - 11}\" width=\"52\" height=\"22\" rx=\"5\" fill=\"#6542ad\"/>
            <text x=\"{pn.cx - 58}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#ffffff\" font-size=\"9.5\" font-weight=\"700\">PRIVATE</text>
            <text x=\"{pn.cx + 28}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#2e1f57\" font-family=\"JetBrains Mono, monospace\" font-size=\"10.2\" font-weight=\"700\">{escapeHtml rhs}</text>
          </g>"
      | .pubWitness k t =>
          let rhs :=
            if isTemplate then "a code or answer"
            else if !hasFeed then "proof ?"
            else compactPubWitnessLabel pws k t
          let borderCol := if isSelected then "#0e7490" else "#22d3ee"
          s!"<g {clsAttr} {clickAttr}>
            {selHalo}
            <rect x=\"{pn.cx - 92}\" y=\"{pn.cy - 22}\" width=\"184\" height=\"44\" rx=\"10\" fill=\"#ecfeff\" stroke=\"{borderCol}\" stroke-width=\"{strokeW}\" {dashLeaf}/>
            <rect x=\"{pn.cx - 84}\" y=\"{pn.cy - 11}\" width=\"54\" height=\"22\" rx=\"5\" fill=\"#0e7490\"/>
            <text x=\"{pn.cx - 57}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#ffffff\" font-size=\"9.5\" font-weight=\"700\">PUBLIC</text>
            <text x=\"{pn.cx + 29}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#164e63\" font-family=\"JetBrains Mono, monospace\" font-size=\"10.2\" font-weight=\"700\">{escapeHtml rhs}</text>
          </g>"
      | .kzg pid z y =>
          let rhs :=
            if isTemplate then "a hidden value"
            else if !hasFeed then "? = ?"
            else if !editedPaths.contains pn.path then
              let lhs := formatCommLhs entries pid z
              s!"{lhs} = ?"
            else
              let lhs := formatCommLhs entries pid z
              let full := s!"{lhs} = {y}"
              if full.length > 14 then s!"{lhs}={y}" else full
          let borderCol := if isSelected then "#0369a1" else "#7dd3fc"
          s!"<g {clsAttr} {clickAttr}>
            {selHalo}
            <rect x=\"{pn.cx - 92}\" y=\"{pn.cy - 22}\" width=\"184\" height=\"44\" rx=\"10\" fill=\"#f0f9ff\" stroke=\"{borderCol}\" stroke-width=\"{strokeW}\" {dashLeaf}/>
            <rect x=\"{pn.cx - 84}\" y=\"{pn.cy - 11}\" width=\"52\" height=\"22\" rx=\"5\" fill=\"#0369a1\"/>
            <text x=\"{pn.cx - 58}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#ffffff\" font-size=\"9.5\" font-weight=\"700\">COMMIT</text>
            <text x=\"{pn.cx + 28}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#0c4a6e\" font-family=\"JetBrains Mono, monospace\" font-size=\"10.2\" font-weight=\"700\">{escapeHtml rhs}</text>
          </g>"

/-- Render a left-to-right schematic SVG circuit tree ending in the `Secret` lock box. -/
def renderCanvasSvg (oracles : List ExecOracleKey) (entries : List ExecKzgEntry)
    (zks : List WitnessPolyTemplate) (pws : List PublicWitnessTemplate)
    (selectedFeeds editedPaths : List NodePath)
    (isTemplate editable showHalo : Bool)
    (selectedPath : NodePath) (node : CanvasNode) : String :=
  let layout := computeLayout (fun _ ↦ .unknown) [] node
  let rootCy := match layout.nodes.head? with | some r => r.cy | none => layout.height / 2
  let secretSvg := renderSecretLockBox (layout.width - 68) rootCy
  let wiresSvg := String.intercalate "\n" (layout.wires.map renderSvgWire)
  let nodesSvg :=
    String.intercalate "\n"
      (layout.nodes.map
        (renderSvgNode oracles entries zks pws selectedFeeds editedPaths isTemplate editable
          showHalo selectedPath))
  s!"<div class=\"svg-viewport\">
    <svg style=\"width:100%;max-width:{layout.width}px;height:auto;display:block;margin:0 auto;\" viewBox=\"0 0 {layout.width} {layout.height}\" xmlns=\"http://www.w3.org/2000/svg\">
      <defs>
        <marker id=\"vdArrow\" viewBox=\"0 0 10 10\" refX=\"7\" refY=\"5\" markerWidth=\"6\" markerHeight=\"6\" orient=\"auto\">
          <path d=\"M 0 1.5 L 8.5 5 L 0 8.5 z\" fill=\"#64748b\"/>
        </marker>
      </defs>
      {wiresSvg}
      {nodesSvg}
      {secretSvg}
    </svg>
  </div>"

/-! ## 2. Live Evaluated Policy Tree SVG (Unfolded on `Ledger`) -/

/-- Signal wire color for `TriVal`. -/
def evalSignalStroke : TriVal → String
  | .true => "#059669"
  | .false => "#dc2626"
  | .unknown => "#94a3b8"

/-- Render a live evaluated left-to-right Bezier `<path>` wire in the `Ledger` Policy Tree. -/
def renderEvalSvgWire (w : PositionedWire) : String :=
  let midX := (w.x1 + w.x2) / 2
  let col := evalSignalStroke w.signal
  let markerId :=
    match w.signal with
    | .true => "vdEvalArrowTrue"
    | .false => "vdEvalArrowFalse"
    | .unknown => "vdEvalArrowUnknown"
  let sw := if w.highlighted then "3.0" else if w.signal == TriVal.unknown then "1.8" else "2.3"
  let dash := if w.signal == TriVal.unknown then "stroke-dasharray=\"5,4\"" else ""
  let glow := if w.highlighted then "filter=\"url(#ledgerCutGlow)\"" else ""
  s!"<path d=\"M {w.x1} {w.y1} C {midX} {w.y1}, {midX} {w.y2}, {w.x2} {w.y2}\" fill=\"none\" stroke=\"{col}\" stroke-width=\"{sw}\" {dash} {glow} marker-end=\"url(#{markerId})\"/>"

/-- Render the evaluated `Secret` node on `Ledger`: a double ring around a keyhole while pending
or refuted; when unlocked the inner ring opens and the keyhole becomes a green checkmark. -/
def renderEvalSecretLockBox (leftX cy : Nat) (st : TriVal) : String :=
  let (bg, border, ink, label) :=
    match st with
    | .true => ("#dcfce7", "#34d399", "#059669", "Secret: unlocked")
    | .false => ("#fee2e2", "#fca5a5", "#dc2626", "Secret: refuted")
    | .unknown => ("#f8fafc", "#94a3b8", "#475569", "Secret: locked")
  let inner :=
    if st == .true then
      s!"<path d=\"M11.47 -8.03A14 14 0 1 0 11.47 8.03\" fill=\"none\" stroke=\"{ink}\" stroke-width=\"3.4\" stroke-linecap=\"round\"/>
    <path d=\"M-5.95 0.45L-2.35 4.05L3.95 -3.6\" fill=\"none\" stroke=\"{ink}\" stroke-width=\"2.6\" stroke-linecap=\"round\" stroke-linejoin=\"round\"/>"
    else
      s!"<circle r=\"14\" fill=\"none\" stroke=\"{ink}\" stroke-width=\"3.4\"/>
    <circle cy=\"-3.07\" r=\"3.23\" fill=\"{ink}\"/>
    <path d=\"M-1.62 -0.98L-2.76 5.86H2.76L1.62 -0.98Z\" fill=\"{ink}\"/>"
  s!"<g transform=\"translate({leftX + 23} {cy})\" data-tip=\"{escapeHtml label}\">
    <circle r=\"21\" fill=\"{bg}\" stroke=\"{border}\" stroke-width=\"1.5\"/>
    {inner}
  </g>"

/-- Render a gate or leaf inside the live `Ledger` Policy Tree. -/
def renderEvalSvgNode (oracles : List ExecOracleKey) (entries : List ExecKzgEntry)
    (zks : List WitnessPolyTemplate) (pws : List PublicWitnessTemplate)
    (revealed : List (EventAtom × Nat))
    (pn : PositionedNode) : String :=
  let (pillBg, pillBorder, symTxt, symBg, symFg) :=
    match pn.status with
    | .true => ("#dcfce7", "#34d399", "✓", "#059669", "#ffffff")
    | .false => ("#fee2e2", "#fca5a5", "✗", "#dc2626", "#ffffff")
    | .unknown => ("#f8fafc", "#cbd5e1", "◌", "#e2e8f0", "#475569")
  let strokeW := if pn.onWitnessCut then "2.5" else "1.5"
  match pn.node with
  | .gate kind cs =>
      let (gateTitle, headerCol, outerW, badgeW) :=
        match kind with
        | .andGate => ("AND", "#0f766e", 108, 58)
        | .orGate => ("OR", "#2563eb", 108, 58)
        | .notGate => ("NOT", "#7c3aed", 108, 58)
        | .afterGate d => (s!"AFTER +{formatDuration d}", "#4338ca", 128, 78)
        | .thresholdGate k => (s!"{k} of {cs.length}", "#b45309", 108, 58)
      let leftX := pn.cx - outerW / 2
      let badgeX := leftX + 8
      let badgeCenter := badgeX + badgeW / 2
      let symX := leftX + outerW - 34
      let symCenter := symX + 13
      s!"<g>
        <rect x=\"{leftX}\" y=\"{pn.cy - 20}\" width=\"{outerW}\" height=\"40\" rx=\"10\" fill=\"{pillBg}\" stroke=\"{pillBorder}\" stroke-width=\"{strokeW}\"/>
        <rect x=\"{badgeX}\" y=\"{pn.cy - 11}\" width=\"{badgeW}\" height=\"22\" rx=\"6\" fill=\"{headerCol}\"/>
        <text x=\"{badgeCenter}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#ffffff\" font-size=\"10\" font-weight=\"700\">{escapeHtml gateTitle}</text>
        <rect x=\"{symX}\" y=\"{pn.cy - 11}\" width=\"26\" height=\"22\" rx=\"6\" fill=\"{symBg}\"/>
        <text x=\"{symCenter}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"{symFg}\" font-size=\"11.5\" font-weight=\"800\">{symTxt}</text>
      </g>"
  | .leaf atom =>
      let labelTxt :=
        match atom with
        | .sig oid _ =>
            s!"Sign · {authorityCardBadge oracles oid}"
        | .time ep => s!"From {formatBeaconCompact ep}"
        | .after _ d => s!"After · +{formatDuration d}"
        | .snark a2 a1 a0 y =>
            s!"Private · {compactZkLabel zks a2 a1 a0 y}"
        | .pubWitness k t =>
            -- The revealed code or answer is shown on the row below the tree, not on the card:
            -- a code can be long, and the card is 184px wide.
            match revealed.find? (fun (a, _) ↦ a == atom) with
            | some _ =>
                let verb := if k == .hashLock then "Revealed" else "Solved"
                s!"{verb} · {compactPubWitnessLabel pws k t}"
            | none =>
                let kindWord := if k == .hashLock then "Code" else "Puzzle"
                s!"{kindWord} · {compactPubWitnessLabel pws k t}"
        | .kzg pid z y =>
            s!"Commit · {formatCommLhs entries pid z}={y}"
      s!"<g>
        <rect x=\"{pn.cx - 92}\" y=\"{pn.cy - 21}\" width=\"184\" height=\"42\" rx=\"9\" fill=\"{pillBg}\" stroke=\"{pillBorder}\" stroke-width=\"{strokeW}\"/>
        <rect x=\"{pn.cx - 84}\" y=\"{pn.cy - 11}\" width=\"22\" height=\"22\" rx=\"6\" fill=\"{symBg}\"/>
        <text x=\"{pn.cx - 73}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"{symFg}\" font-size=\"11\" font-weight=\"800\">{symTxt}</text>
        <text x=\"{pn.cx + 10}\" y=\"{pn.cy + 4}\" text-anchor=\"middle\" fill=\"#0f172a\" font-family=\"JetBrains Mono, monospace\" font-size=\"9.8\" font-weight=\"700\">{escapeHtml labelTxt}</text>
      </g>"

/-- Render the live Evaluated Policy Tree SVG showing how events feed into gates and the `Secret` lock box. -/
def renderEvaluatedPolicyTreeSvg (oracles : List ExecOracleKey) (entries : List ExecKzgEntry)
    (zks : List WitnessPolyTemplate) (pws : List PublicWitnessTemplate)
    (bulletin : List ExecAttestation)
    (revealed : List (EventAtom × Nat)) (pol : Policy) : String :=
  let activeLits := bulletin.map ExecAttestation.lit
  let env := envOf activeLits
  let mp := pol.toNNF
  let cutAtoms :=
    match mp.minimalWitness (fun l ↦ activeLits.contains l) with
    | some minLits => minLits.map SignedLit.atom
    | none => []
  let rootNode := CanvasNode.ofPolicy pol
  let layout := computeLayout env cutAtoms rootNode
  let rootCy := match layout.nodes.head? with | some r => r.cy | none => layout.height / 2
  let rootSt := match layout.nodes.head? with | some r => r.status | none => pol.eval3 env
  let secretSvg := renderEvalSecretLockBox (layout.width - 68) rootCy rootSt
  let wiresSvg := String.intercalate "\n" (layout.wires.map renderEvalSvgWire)
  let nodesSvg :=
    String.intercalate "\n"
      (layout.nodes.map (renderEvalSvgNode oracles entries zks pws revealed))
  s!"<svg style=\"width:100%;max-width:{layout.width}px;height:auto;display:block;margin:0 auto;\" viewBox=\"0 0 {layout.width} {layout.height}\" xmlns=\"http://www.w3.org/2000/svg\">
    <defs>
      <filter id=\"ledgerCutGlow\" filterUnits=\"userSpaceOnUse\" x=\"0\" y=\"0\" width=\"{layout.width}\" height=\"{layout.height}\">
        <feDropShadow dx=\"0\" dy=\"0\" stdDeviation=\"2.5\" flood-color=\"#34d399\" flood-opacity=\"0.5\"/>
      </filter>
      <marker id=\"vdEvalArrowTrue\" viewBox=\"0 0 10 10\" refX=\"7\" refY=\"5\" markerWidth=\"5.8\" markerHeight=\"5.8\" orient=\"auto\">
        <path d=\"M 0 1.5 L 8.5 5 L 0 8.5 z\" fill=\"#059669\"/>
      </marker>
      <marker id=\"vdEvalArrowFalse\" viewBox=\"0 0 10 10\" refX=\"7\" refY=\"5\" markerWidth=\"5.8\" markerHeight=\"5.8\" orient=\"auto\">
        <path d=\"M 0 1.5 L 8.5 5 L 0 8.5 z\" fill=\"#dc2626\"/>
      </marker>
      <marker id=\"vdEvalArrowUnknown\" viewBox=\"0 0 10 10\" refX=\"7\" refY=\"5\" markerWidth=\"5.8\" markerHeight=\"5.8\" orient=\"auto\">
        <path d=\"M 0 1.5 L 8.5 5 L 0 8.5 z\" fill=\"#94a3b8\"/>
      </marker>
    </defs>
    {wiresSvg}
    {nodesSvg}
    {secretSvg}
  </svg>"

/-! ## 3. Optional Structure Toolbar (`Edit Structure`) & Instance Controls (`Lock Secret`) -/

/-- Minimal gate & condition-class bar shown only when `s.structureMode = true`. -/
def renderStructureToolbar (s : EditorState) : String :=
  if !s.structureMode then ""
  else
    let pathStr := formatNodePath s.selectedPath
    let selected := (s.canvas.nodeAt? s.selectedPath).getD s.canvas
    let deleteBtn :=
      if !s.selectedPath.isEmpty then
        s!"<button type=\"button\" class=\"btn btn-danger\" onclick=\"sendAction(\{kind:'deleteNode', path:'{pathStr}'})\">Delete</button>"
      else
        match selected with
        | .gate .notGate _ =>
            s!"<button type=\"button\" class=\"btn btn-danger\" onclick=\"sendAction(\{kind:'deleteNode', path:'root'})\">Unwrap NOT</button>"
        | .gate (.afterGate _) _ =>
            s!"<button type=\"button\" class=\"btn btn-danger\" onclick=\"sendAction(\{kind:'deleteNode', path:'root'})\">Unwrap AFTER</button>"
        | _ => ""
    match selected with
    | .gate kind cs =>
        let addBtns :=
          match kind with
          | .notGate | .afterGate _ => ""
          | _ =>
              s!"<span class=\"row-label\">Add:</span>
                 <button type=\"button\" class=\"btn btn-primary\" onclick=\"sendAction(\{kind:'addChildLeaf', path:'{pathStr}'})\">+ Single Signature</button>
                 <button type=\"button\" class=\"btn btn-indigo\" onclick=\"sendAction(\{kind:'addTimeChild', path:'{pathStr}'})\">+ Elapsed Time</button>
                 <button type=\"button\" class=\"btn btn-sky\" onclick=\"sendAction(\{kind:'addKzgChild', path:'{pathStr}'})\">+ Commitment Match</button>
                 <button type=\"button\" class=\"btn btn-purple\" onclick=\"sendAction(\{kind:'addSnarkChild', path:'{pathStr}'})\">+ Private Proof</button>
                 <button type=\"button\" class=\"btn btn-cyan\" onclick=\"sendAction(\{kind:'addPubWitnessChild', path:'{pathStr}'})\">+ Public Proof</button>"
        let threshControls :=
          match kind with
          | .thresholdGate k =>
              s!"<button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'adjustThreshold', path:'{pathStr}', delta:-1})\">-</button>
                 <span class=\"pill pill-info mono\">{k} of {cs.length}</span>
                 <button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'adjustThreshold', path:'{pathStr}', delta:1})\">+</button>"
          | .afterGate d =>
              s!"<span class=\"pill pill-info mono\">AFTER +{formatDuration d}</span>
                 <button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'setGateKind', path:'{pathStr}', gate:'after', delta:60})\">+1m</button>
                 <button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'setGateKind', path:'{pathStr}', gate:'after', delta:21600})\">+6h</button>
                 <button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'setGateKind', path:'{pathStr}', gate:'after', delta:86400})\">+24h</button>"
          | _ => ""
        let switchBtns :=
          match kind with
          | .notGate | .afterGate _ => ""
          | _ =>
              s!"<span class=\"row-label\">Gate:</span>
                 <button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'setGateKind', path:'{pathStr}', gate:'and'})\">AND</button>
                 <button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'setGateKind', path:'{pathStr}', gate:'or'})\">OR</button>
                 <button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'setGateKind', path:'{pathStr}', gate:'thresh'})\">k-of-n</button>"
        -- NOT is not offered around a private code or a claim code: nothing can prove one wrong.
        let gateNotBtn :=
          if selected.containsTimeAtom ||
              selected.collectLeafPaths.any (fun (_, a) ↦ cannotBeDisproved a) then ""
          else s!"<button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'wrapNode', path:'{pathStr}', gate:'not'})\">NOT</button>"
        let gateAfterBtn :=
          match kind with
          | .afterGate _ => ""
          | _ => s!"<button type=\"button\" class=\"btn btn-indigo\" onclick=\"sendAction(\{kind:'wrapNode', path:'{pathStr}', gate:'after', delta:21600})\">+ Relative Time (+6h)</button>"
        let addRow := if addBtns.isEmpty then "" else s!"<div class=\"toolbar-row\">{addBtns}</div>"
        s!"<div class=\"editor-toolbar\">
          <div class=\"toolbar-row\" style=\"margin-top:0;\">
            {switchBtns}
            {threshControls}
            {gateAfterBtn}
            {gateNotBtn}
            {deleteBtn}
          </div>
          {addRow}
        </div>"
    | .leaf atom =>
        let underNot :=
          match if !s.selectedPath.isEmpty then s.canvas.nodeAt? s.selectedPath.dropLast else none with
          | some (.gate .notGate _) => true
          | _ => false
        let clsSig := match atom with | .sig _ _ => "class-tab active-sig" | _ => "class-tab"
        let clsTime := match atom with | .time _ | .after _ _ => "class-tab active-time" | _ => "class-tab"
        let clsKzg := match atom with | .kzg _ _ _ => "class-tab active-kzg" | _ => "class-tab"
        let clsZk := match atom with | .snark _ _ _ _ => "class-tab active-zk" | _ => "class-tab"
        let clsPub := match atom with | .pubWitness _ _ => "class-tab active-pubw" | _ => "class-tab"
        let timeTabBtn :=
          if underNot then ""
          else s!"<button type=\"button\" class=\"{clsTime}\" onclick=\"sendAction(\{kind:'updateLeafTime', path:'{pathStr}', epoch:86400})\">Elapsed Time</button>"
        -- NOT is not offered over a private code or a claim code: nothing can prove one wrong.
        let leafNotBtn :=
          if selected.containsTimeAtom || cannotBeDisproved atom then ""
          else s!"<button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'wrapNode', path:'{pathStr}', gate:'not'})\">NOT</button>"
        let leafAfterBtn :=
          match atom with
          | .time _ => ""
          | _ => s!"<button type=\"button\" class=\"btn btn-indigo\" onclick=\"sendAction(\{kind:'wrapNode', path:'{pathStr}', gate:'after', delta:21600})\">+ Relative Time (+6h)</button>"
        s!"<div class=\"editor-toolbar\">
          <div class=\"toolbar-row\" style=\"margin-top:0;\">
            <span class=\"row-label\">Type:</span>
            <div class=\"class-bar\">
              <button type=\"button\" class=\"{clsSig}\" onclick=\"sendAction(\{kind:'updateLeafSig', path:'{pathStr}', oracleId:'pk1', topic:'@blob'})\">Single Signature</button>
              {timeTabBtn}
              <button type=\"button\" class=\"{clsKzg}\" onclick=\"sendAction(\{kind:'updateLeafKzg', path:'{pathStr}', polyId:'trial', z:0, y:1})\">Commitment Match</button>
              <button type=\"button\" class=\"{clsZk}\" onclick=\"sendAction(\{kind:'updateLeafSnark', path:'{pathStr}', zkId:'__first__'})\">Private Proof</button>
              <button type=\"button\" class=\"{clsPub}\" onclick=\"sendAction(\{kind:'updateLeafPubWitness', path:'{pathStr}', pwId:'__first__'})\">Public Proof</button>
            </div>
          </div>
          <div class=\"toolbar-row\">
            <span class=\"row-label\">Combine:</span>
            <button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'wrapNode', path:'{pathStr}', gate:'and'})\">+ AND</button>
            <button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'wrapNode', path:'{pathStr}', gate:'or'})\">+ OR</button>
            {leafAfterBtn}
            <button type=\"button\" class=\"btn\" onclick=\"sendAction(\{kind:'wrapWithTime', path:'{pathStr}'})\">+ Elapsed Time</button>
            {leafNotBtn}
            {deleteBtn}
          </div>
        </div>"

/-- Live status badge for a `Private Proof`, read from the Ledger alone: proven, or not yet.
Nothing can prove a private code wrong, so there is no third state. -/
def renderPrivateProofBadge (bulletin : List ExecAttestation) (a2 a1 a0 y : Nat) : String :=
  let atom : EventAtom := .snark a2 a1 a0 y
  if bulletin.any (fun a ↦ a.lit == { atom := atom, expected := true }) then
    "<span class=\"pill pill-true\">✓ Proven</span>"
  else
    "<span class=\"pill pill-unknown\">◌ Not proven yet</span>"

/-- What a revealed public witness reads like: `Revealed “code”` for a claim code, `Solved: 43`
for a puzzle. HTML-escaped, because a claim code is text typed by a user. -/
def revealedLabel (kind : PubPredKind) (w : Nat) : String :=
  let verb := if kind == .hashLock then "Revealed" else "Solved:"
  s!"{verb} {escapeHtml (revealedText kind w)}"

/-- Live status badge for a `Public Proof`, read from the Ledger alone. "Cannot be met" needs a
certificate on the Ledger that no answer exists; an empty search proves nothing, and for a claim
code there is no search at all. -/
def renderPubWitnessBadge (bulletin : List ExecAttestation) (revealed : List (EventAtom × Nat))
    (kind : PubPredKind) (target : Nat) : String :=
  let atom : EventAtom := .pubWitness kind target
  match revealed.find? (fun (a, _) ↦ a == atom) with
  | some (_, w) =>
      s!"<span class=\"pill pill-true\">✓ {revealedLabel kind w}</span>"
  | none =>
      if bulletin.any (fun a ↦ a.lit == { atom := atom, expected := false }) then
        "<span class=\"pill pill-false\">✗ Cannot be met</span>"
      else if kind == .hashLock then
        "<span class=\"pill pill-unknown\">◌ Not revealed yet</span>"
      else
        "<span class=\"pill pill-unknown\">◌ Not solved yet</span>"

/-- Status badge of a `Commitment Match` condition `(pid, z, y)`: "Not opened yet" until index `z` is
opened on the Ledger, then the opened value and, once a value is typed, whether it meets the
condition (the empty field itself asks for the value). The commitment itself and
the proof mode (1-pt KZG, or 2-pt Bézout for "differs from") go to the math view. -/
def renderRecordMatchBadge (entries : List ExecKzgEntry) (bulletin : List ExecAttestation)
    (pid : String) (z y : Nat) (isNeg hasVal : Bool) : String :=
  let modeHint := if isNeg then "2-pt Bézout" else "1-pt KZG"
  match entries.find? (fun e ↦ e.id == pid) with
  | none => ""
  | some entry =>
      let openedOnLedger := bulletin.any (fun a ↦
        match a.lit.atom with
        | .kzg p idx _ => p == pid && idx == z
        | _ => false)
      let math := mathInline s!"Com {escapeHtml entry.commitment.shortLabel} · {modeHint}"
      if !openedOnLedger then
        s!"<span class=\"pill pill-unknown\">◌ Not opened yet</span>{math}"
      else
        let actual := evalPolyModQ entry.proverCoeffs z
        if !hasVal then
          s!"<span class=\"pill pill-info\">✓ Opened: {actual}</span>{math}"
        else
          let holds := if isNeg then actual != y else actual == y
          if holds then
            s!"<span class=\"pill pill-true\">✓ Opened: {actual}</span>{math}"
          else
            s!"<span class=\"pill pill-false\">✗ Cannot be met · opened: {actual}</span>{math}"

/-- Trigger-kind dropdown shown on leaves inside an `AFTER` subtree so any instance of
`Relative Time` can switch its trigger event across all 4 atomic classes in one click. -/
def renderTriggerKindSelector (underAfter : Bool) (pathStr : String) (idx : Nat)
    (curKind : String) : String :=
  if !underAfter then ""
  else
    let sSig := if curKind == "sig" then "selected" else ""
    let sKzg := if curKind == "kzg" then "selected" else ""
    let sZk := if curKind == "snark" then "selected" else ""
    let sPub := if curKind == "pub" then "selected" else ""
    s!"<span style=\"font-size:11.5px;color:#64748b;font-weight:700;\">Trigger:</span>
       <select aria-label=\"Kind of event\" id=\"inst-trigkind-{idx}\" class=\"select-sm\" onchange=\"onInstTriggerKindChange('{pathStr}', {idx})\">
         <option value=\"sig\" {sSig}>Single Signature</option>
         <option value=\"kzg\" {sKzg}>Commitment Match</option>
         <option value=\"snark\" {sZk}>Private Proof</option>
         <option value=\"pub\" {sPub}>Public Proof</option>
       </select>"

/-- Reusable single-blob `+ New commitment` composer (`Name` + `Committed value` → posts blinded
commitment to `Commitments Chain`). -/
def renderNewCommitmentDrawer (boxId prefixId submitJs : String) : String :=
  s!"<details id=\"{boxId}\" style=\"margin-top:7px;font-size:11.5px;color:#475569;\">
    <summary class=\"tip-text\" style=\"cursor:pointer;color:#0369a1;font-weight:600;\" data-tip=\"A hidden value that anyone can check once it is opened\">+ New commitment</summary>
    <div style=\"margin-top:7px;padding:8px 11px;background:#f8fafc;border:1px solid #cbd5e1;border-radius:8px;display:flex;gap:8px;align-items:center;flex-wrap:wrap;\">
      <span style=\"font-weight:600;color:#334155;\">Name:</span>
      <input aria-label=\"Commitment name\" id=\"{prefixId}-cname\" class=\"input-sm\" type=\"text\" placeholder=\"e.g. Auction Bid\" style=\"width:155px;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ {submitJs}; }\"/>
      <span style=\"font-weight:600;color:#334155;\">Value:</span>
      <input aria-label=\"Value to commit\" id=\"{prefixId}-cval\" class=\"input-sm mono\" type=\"number\" min=\"0\" placeholder=\"e.g. 250\" style=\"width:110px;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ {submitJs}; }\"/>
      <button type=\"button\" class=\"btn btn-sky\" onclick=\"{submitJs}\">Post to Chain</button>
    </div>
  </details>"

/-- Reusable `+ New private code` composer (`Name` + the code). The server turns the code into
the witness, publishes only the statement computed from it, and stores neither. -/
def renderNewZkConstraintDrawer (boxId prefixId submitJs : String) : String :=
  s!"<details id=\"{boxId}\" style=\"margin-top:7px;font-size:11.5px;color:#475569;\">
    <summary class=\"tip-text\" style=\"cursor:pointer;color:#6542ad;font-weight:600;\" data-tip=\"A code its holder can prove they know without showing it\">+ New private code</summary>
    <div style=\"margin-top:7px;padding:8px 11px;background:#f7f5fd;border:1px solid #c4b5ea;border-radius:8px;\">
      <div style=\"display:flex;gap:8px;align-items:center;flex-wrap:wrap;\">
        <span style=\"font-weight:600;color:#2e1f57;\">Name:</span>
        <input aria-label=\"Private code name\" id=\"{prefixId}-zname\" class=\"input-sm\" type=\"text\" placeholder=\"e.g. Backup Passcode\" style=\"width:155px;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ {submitJs}; }\"/>
        <span style=\"font-weight:600;color:#2e1f57;\">Code:</span>
        <input aria-label=\"Private code\" id=\"{prefixId}-zw\" class=\"input-sm\" type=\"text\" autocomplete=\"off\" placeholder=\"e.g. quiet-river-91\" style=\"width:170px;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ {submitJs}; }\"/>
        <button type=\"button\" class=\"btn btn-purple\" onclick=\"{submitJs}\">Post to Chain</button>
      </div>
      <div style=\"margin-top:6px;color:#2e1f57;\">Posts a lock made from the code. The code itself is never posted: its holder proves they know it.</div>
    </div>
  </details>"

/-- Reusable `+ New claim code` composer on the `Public Proofs Chain`. It creates one kind of public
proof and says which: a hash lock, from `Name` + a code. The server keeps only the SHA-256 lock of the code; the code is the
witness, and whoever knows it can later publish it. -/
def renderNewPubWitnessDrawer (boxId prefixId submitJs : String) : String :=
  s!"<details id=\"{boxId}\" style=\"margin-top:7px;font-size:11.5px;color:#475569;\">
    <summary class=\"tip-text\" style=\"cursor:pointer;color:#0e7490;font-weight:600;\" data-tip=\"A code that meets the condition once it is published\">+ New claim code</summary>
    <div style=\"margin-top:7px;padding:8px 11px;background:#ecfeff;border:1px solid #67e8f9;border-radius:8px;\">
      <div style=\"display:flex;gap:8px;align-items:center;flex-wrap:wrap;\">
        <span class=\"pill pill-wit\" data-tip=\"The relation between a lock and the code that opens it: the hash of the code equals the lock\">Hash lock</span>
        <span style=\"font-weight:600;color:#164e63;\">Name:</span>
        <input aria-label=\"Claim code name\" id=\"{prefixId}-pname\" class=\"input-sm\" type=\"text\" placeholder=\"e.g. Buyer Claim Code\" style=\"width:155px;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ {submitJs}; }\"/>
        <span style=\"font-weight:600;color:#164e63;\">Code:</span>
        <input aria-label=\"Claim code\" id=\"{prefixId}-pw\" class=\"input-sm\" type=\"text\" autocomplete=\"off\" placeholder=\"e.g. swap-claim-2026\" style=\"width:170px;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ {submitJs}; }\"/>
        <button type=\"button\" class=\"btn btn-cyan\" onclick=\"{submitJs}\">Post to Chain</button>
      </div>
      <div style=\"margin-top:6px;color:#164e63;\">Posts the hash of the code as the lock. Publishing the code later meets the condition.</div>
      {mathLine s!"Relation: SHA-256(“{escapeHtml claimCodeDomain}” ‖ code) = y. Public: y. Witness: code."}
    </div>
  </details>"

/-- `<option>` list of duration units, with `curUnit` selected. -/
def renderDurationUnitOptions (curUnit : String) : String :=
  let units := [("s", "seconds"), ("m", "minutes"), ("h", "hours"), ("w", "weeks"), ("mo", "months")]
  String.intercalate "" <| units.map fun (u, lbl) ↦
    let sel := if u == curUnit then "selected" else ""
    s!"<option value=\"{u}\" {sel}>{lbl}</option>"

/-- Reusable `+ New authority` composer (`Name` → samples a fresh BLS keypair `(sk, pk = sk·G)`
and registers the authority so policies can ask for its signature). -/
def renderNewAuthorityDrawer (boxId prefixId submitJs : String) : String :=
  s!"<details id=\"{boxId}\" style=\"margin-top:7px;font-size:11.5px;color:#475569;\">
    <summary class=\"tip-text\" style=\"cursor:pointer;color:#0f766e;font-weight:600;\" data-tip=\"Register an authority with a fresh public key that can sign or decline on the Signatures Chain\">+ New authority</summary>
    <div style=\"margin-top:7px;padding:8px 11px;background:#f0fdfa;border:1px solid #99f6e4;border-radius:8px;\">
      <div style=\"display:flex;gap:8px;align-items:center;flex-wrap:wrap;\">
        <span style=\"font-weight:600;color:#134e4a;\">Name:</span>
        <input aria-label=\"Authority name\" id=\"{prefixId}-aname\" class=\"input-sm\" type=\"text\" placeholder=\"e.g. Escrow Agent\" style=\"width:185px;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ {submitJs}; }\"/>
        <button type=\"button\" class=\"btn btn-primary\" onclick=\"{submitJs}\">Add Authority</button>
      </div>
      <div style=\"margin-top:6px;color:#134e4a;\">Generates a fresh public key for this authority. Once a secret asks for its signature, it can sign or decline on the Signatures Chain.</div>
      {mathLine "Key generation: samples secret key sk ∈ {1, …, q − 1} and sets public key pk = sk·G in E(𝔽ₚ)[q]."}
    </div>
  </details>"

/-- Render Registered Authority (`pk₁..pkₙ`) selector (signatures always sign the secret blob).
When `oid` is empty, shows a disabled placeholder so no authority is pre-selected by default. -/
def renderAuthoritySigControls (oracles : List ExecOracleKey)
    (oidId onAuthJs oid : String) : String :=
  let signers := signerOracles oracles
  let unchosen :=
    if oid.isEmpty then "<option value=\"\" selected disabled>Choose authority...</option>"
    else ""
  let authOpts := String.intercalate "" <| signers.map fun (o : ExecOracleKey) ↦
    let sel := if o.id == oid then "selected" else ""
    s!"<option value=\"{escapeHtml o.id}\" {sel}>{escapeHtml o.displayName}</option>"
  let pkMath :=
    if oid.isEmpty then ""
    else
      match signers.find? (·.id == oid) with
      | some o => mathInline s!"Public key {escapeHtml o.pubKey.shortLabel}"
      | none => ""
  s!"<span style=\"font-size:12px;color:#64748b;font-weight:600;\">Authority:</span>
     <select aria-label=\"Authority\" id=\"{oidId}\" data-prev=\"{escapeHtml oid}\" class=\"select-sm\" onchange=\"{onAuthJs}\">{unchosen}{authOpts}<option value=\"__new__\">+ New authority...</option></select>{pkMath}"

/-- Composer for `Elapsed Time` (atomic `Now + Δ`) and `Relative Time` (composed `AFTER +Δ (Event)`). -/
def renderElapsedTimeComposer (s : EditorState) (targetCanvas : CanvasNode) (suffix : String)
    (showDurationRow : Bool) : String :=
  let cleanD := EditorState.extractCanvasElapsedMinutes targetCanvas
  let (dAmt, dUnit) := splitDurationForInput cleanD
  let unitOpts := renderDurationUnitOptions dUnit
  let isAtomicTimelock := s.activePolicyId == "timelock"
  let hasDur := s.selectedFeedPaths.contains []
  let durValAttr :=
    if hasDur then s!"value=\"{dAmt}\"" else "value=\"\" placeholder=\"amount\""
  let savedNonTimeInsts := s.policyInstances.filter (fun i ↦ i.templateId != "timelock")
  let durPill := if isAtomicTimelock then "Elapsed Time" else "Relative Time"
  let durPrefix := if isAtomicTimelock then "Now +" else "After event +"
  let durationRowHtml :=
    if !showDurationRow then ""
    else
      s!"<div class=\"param-row\">
        <div class=\"param-row-top\">
          <div style=\"display:flex;gap:7px;align-items:center;flex-wrap:wrap;\">
            <span class=\"pill pill-info\">{durPill}</span>
            <span style=\"font-size:12.5px;font-weight:700;color:#4338ca;\">{durPrefix}</span>
            <input aria-label=\"Waiting time\" id=\"elapsed-amt-{suffix}\" class=\"input-sm mono\" type=\"number\" min=\"1\" {durValAttr} style=\"width:82px;\" onchange=\"submitElapsedDuration('{suffix}')\"/>
            <select aria-label=\"Unit of the waiting time\" id=\"elapsed-unit-{suffix}\" class=\"select-sm\" onchange=\"submitElapsedDuration('{suffix}')\">{unitOpts}</select>
          </div>
        </div>
      </div>"
  if isAtomicTimelock then
    durationRowHtml
  else
  let hasTrigFeed := s.selectedFeedPaths.contains [0] || s.selectedFeedPaths.contains [0, 0]
  let hasTrigVal := s.editedValuePaths.contains [0] || s.editedValuePaths.contains [0, 0]
  let eventRowHtml :=
    match targetCanvas with
    | .gate (.afterGate _) [evChild] =>
        let useSavedInst :=
          (!s.elapsedTriggerInstId.isEmpty &&
            savedNonTimeInsts.any (·.id == s.elapsedTriggerInstId)) ||
          (match evChild with
           | .leaf _ | .gate .notGate [.leaf _] => false
           | _ => true)
        let (curKind, detailHtml) :=
          if useSavedInst then
            let iOpts := String.intercalate "" <| savedNonTimeInsts.map fun inst ↦
              let sel := if inst.id == s.elapsedTriggerInstId then "selected" else ""
              s!"<option value=\"{escapeHtml inst.id}\" {sel}>{escapeHtml inst.name}</option>"
            ("saved_inst",
              s!"<select aria-label=\"Event that starts the waiting period\" id=\"elapsed-trig-inst-{suffix}\" class=\"select-sm\" onchange=\"onElapsedTrigInstChange('{suffix}')\">{iOpts}</select>")
          else
            match evChild with
            | .leaf (.sig oid _) =>
                ("single_sig",
                  renderAuthoritySigControls s.oracles
                    s!"elapsed-sig-{suffix}-oid"
                    s!"onElapsedSigAuthChange('{suffix}')"
                    (if hasTrigFeed then oid else ""))
            | .leaf (.kzg pid _ y) =>
                let selPid := if hasTrigFeed then pid else ""
                let unchosen :=
                  if selPid.isEmpty then
                    "<option value=\"\" selected disabled>Choose commitment...</option>"
                  else ""
                let polyOpts := String.intercalate "" <| s.kzgEntries.map fun e ↦
                  let sel := if e.id == selPid then "selected" else ""
                  s!"<option value=\"{escapeHtml e.id}\" {sel}>{escapeHtml e.displayName}</option>"
                let valAttr :=
                  if hasTrigVal then s!"value=\"{y}\"" else "value=\"\" placeholder=\"type a value\""
                ("data_check",
                  s!"<select aria-label=\"Commitment\" id=\"elapsed-kpid-{suffix}\" data-prev=\"{escapeHtml selPid}\" class=\"select-sm\" onchange=\"onElapsedKzgFeedChange('{suffix}')\">{unchosen}{polyOpts}<option value=\"__new__\">+ New commitment...</option></select>
                     <select aria-label=\"Comparison\" id=\"elapsed-krel-{suffix}\" class=\"select-sm mono\" onchange=\"onElapsedKzgFeedChange('{suffix}')\">
                       <option value=\"eq\" selected>=</option>
                       <option value=\"neq\">≠</option>
                     </select>
                     <input aria-label=\"Value to compare with\" id=\"elapsed-ky-{suffix}\" class=\"input-sm mono\" type=\"text\" {valAttr} style=\"width:86px;\" onchange=\"submitElapsedKzg('{suffix}')\"/>")
            | .gate .notGate [.leaf (.kzg pid _ y)] =>
                let selPid := if hasTrigFeed then pid else ""
                let unchosen :=
                  if selPid.isEmpty then
                    "<option value=\"\" selected disabled>Choose commitment...</option>"
                  else ""
                let polyOpts := String.intercalate "" <| s.kzgEntries.map fun e ↦
                  let sel := if e.id == selPid then "selected" else ""
                  s!"<option value=\"{escapeHtml e.id}\" {sel}>{escapeHtml e.displayName}</option>"
                let valAttr :=
                  if hasTrigVal then s!"value=\"{y}\"" else "value=\"\" placeholder=\"type a value\""
                ("data_check",
                  s!"<select aria-label=\"Commitment\" id=\"elapsed-kpid-{suffix}\" data-prev=\"{escapeHtml selPid}\" class=\"select-sm\" onchange=\"onElapsedKzgFeedChange('{suffix}')\">{unchosen}{polyOpts}<option value=\"__new__\">+ New commitment...</option></select>
                     <select aria-label=\"Comparison\" id=\"elapsed-krel-{suffix}\" class=\"select-sm mono\" onchange=\"onElapsedKzgFeedChange('{suffix}')\">
                       <option value=\"eq\">=</option>
                       <option value=\"neq\" selected>≠</option>
                     </select>
                     <input aria-label=\"Value to compare with\" id=\"elapsed-ky-{suffix}\" class=\"input-sm mono\" type=\"text\" {valAttr} style=\"width:86px;\" onchange=\"submitElapsedKzg('{suffix}')\"/>")
            | .leaf (.snark a2 a1 a0 y) =>
                let curId := if hasTrigFeed then zkEntryId s.zkConstraints a2 a1 a0 y else ""
                let pl := if hasTrigFeed then "(unlisted statement)" else "Choose private proof..."
                let mathHtml := if hasTrigFeed then mathInline (zkMathText a2 a1 a0 y) else ""
                ("secret_proof",
                  s!"<select aria-label=\"Private proof\" id=\"elapsed-zktpl-{suffix}\" data-prev=\"{escapeHtml curId}\" class=\"select-sm\" onchange=\"onElapsedSnarkPresetChange('{suffix}')\">{renderZkOptions s.zkConstraints curId pl}</select>
                     {mathHtml}")
            | .leaf (.pubWitness k t) =>
                let curId := if hasTrigFeed then pwEntryId s.pubWitnessEntries k t else ""
                let pl := if hasTrigFeed then k.describe t else "Choose public proof..."
                let whatTxt :=
                  if hasTrigFeed then pwPlainObject k t
                  else "claim code or puzzle · met when its answer is published"
                let mathHtml := if hasTrigFeed then mathInline (pwMathText k t) else ""
                ("pub_witness",
                  s!"<select aria-label=\"Public proof\" id=\"elapsed-pwtpl-{suffix}\" data-prev=\"{escapeHtml curId}\" class=\"select-sm\" onchange=\"onElapsedPubPresetChange('{suffix}')\">{renderPwOptions s.pubWitnessEntries curId pl}</select>
                     <span class=\"cond-what\">{escapeHtml whatTxt}</span>
                     {mathHtml}")
            | _ =>
                ("single_sig",
                  renderAuthoritySigControls s.oracles
                    s!"elapsed-sig-{suffix}-oid"
                    s!"onElapsedSigAuthChange('{suffix}')"
                    "")
        let sSig := if curKind == "single_sig" then "selected" else ""
        let sKzg := if curKind == "data_check" then "selected" else ""
        let sZk := if curKind == "secret_proof" then "selected" else ""
        let sPub := if curKind == "pub_witness" then "selected" else ""
        let sSaved := if curKind == "saved_inst" then "selected" else ""
        let savedOpt :=
          if savedNonTimeInsts.isEmpty then ""
          else s!"<option value=\"saved_inst\" {sSaved}>Saved Policy Instance</option>"
        let tplOpts :=
          s!"<option value=\"single_sig\" {sSig}>Single Signature</option>
             <option value=\"data_check\" {sKzg}>Commitment Match</option>
             <option value=\"secret_proof\" {sZk}>Private Proof</option>
             <option value=\"pub_witness\" {sPub}>Public Proof</option>
             {savedOpt}"
        let newCommDrawer :=
          if curKind == "single_sig" then
            renderNewAuthorityDrawer s!"elapsed-newauth-box-{suffix}"
              s!"elapsed-newauth-{suffix}" s!"submitElapsedNewAuthority('{suffix}')"
          else if curKind == "data_check" then
            renderNewCommitmentDrawer s!"elapsed-newkzg-box-{suffix}"
              s!"elapsed-newkzg-{suffix}" s!"submitElapsedNewCommitment('{suffix}')"
          else if curKind == "secret_proof" then
            renderNewZkConstraintDrawer s!"elapsed-newzk-box-{suffix}"
              s!"elapsed-newzk-{suffix}" s!"submitElapsedNewZkConstraint('{suffix}')"
          else if curKind == "pub_witness" then
            renderNewPubWitnessDrawer s!"elapsed-newpw-box-{suffix}"
              s!"elapsed-newpw-{suffix}" s!"submitElapsedNewPubWitness('{suffix}')"
          else ""
        s!"<div class=\"param-row\">
          <div class=\"param-row-top\">
            <div style=\"display:flex;gap:7px;align-items:center;flex-wrap:wrap;\">
              <span class=\"pill pill-info\">After Event</span>
              <select aria-label=\"Kind of event that starts the waiting period\" id=\"elapsed-trig-tpl-{suffix}\" class=\"select-sm\" onchange=\"onElapsedTrigTplChange('{suffix}')\">{tplOpts}</select>
              {detailHtml}
            </div>
          </div>
          {newCommDrawer}
        </div>"
    | _ => ""
  if durationRowHtml.isEmpty then eventRowHtml
  else if eventRowHtml.isEmpty then durationRowHtml
  else durationRowHtml ++ "\n" ++ eventRowHtml

/-- Live parameter controls for `AFTER (+Δ)` gates and leaves of the active policy draft/instance. -/
def renderInstanceLeafRows (s : EditorState) : String :=
  if s.activePolicyId == "timelock" || s.activePolicyId == "relative_time" then
    renderElapsedTimeComposer s s.canvas "pol" true
  else
  let afterRows := List.zipIdx (s.canvas.collectAfterPaths) |>.map fun ((aPath, delta, _), aIdx) ↦
    let aPathStr := formatNodePath aPath
    let (aAmt, aUnit) := splitDurationForInput delta
    let aUnitOpts := renderDurationUnitOptions aUnit
    let hasAfterDur := s.selectedFeedPaths.contains aPath
    let aValAttr :=
      if hasAfterDur then s!"value=\"{aAmt}\"" else "value=\"\" placeholder=\"amount\""
    s!"<div class=\"param-row\">
      <div class=\"param-row-top\">
        <div style=\"display:flex;gap:7px;align-items:center;flex-wrap:wrap;\">
          <span class=\"pill pill-info\">Relative Time</span>
          <span style=\"font-size:12.5px;font-weight:600;color:#4338ca;\">After event +</span>
          <input aria-label=\"Waiting time\" id=\"inst-after-amt-{aIdx}\" class=\"input-sm mono\" type=\"number\" min=\"1\" {aValAttr} style=\"width:82px;\" onchange=\"submitInstAfter('{aPathStr}', {aIdx})\"/>
          <select aria-label=\"Unit of the waiting time\" id=\"inst-after-unit-{aIdx}\" class=\"select-sm\" onchange=\"submitInstAfter('{aPathStr}', {aIdx})\">{aUnitOpts}</select>
        </div>
      </div>
    </div>"
  let leafPaths := s.canvas.collectLeafPaths
  let leafRows := List.zipIdx leafPaths |>.map fun ((path, atom), idx) ↦
    let pathStr := formatNodePath path
    let hasFeed := s.selectedFeedPaths.contains path
    let underAfter := s.canvas.isUnderAfterGate path
    let underNot :=
      match if !path.isEmpty then s.canvas.nodeAt? path.dropLast else none with
      | some (.gate .notGate _) => true
      | _ => false
    let canSwitchTrigger := underAfter && !underNot
    -- A row whose leaf sits under a NOT in the diagram says so.
    let notTag :=
      if underNot then
        "<span class=\"pill pill-not\" data-tip=\"This condition is negated: it is met by the opposite outcome\">NOT</span>"
      else ""
    match atom with
    | .sig oid _ =>
        let trigSel := renderTriggerKindSelector canSwitchTrigger pathStr idx "sig"
        let authHtml :=
          renderAuthoritySigControls s.oracles
            s!"inst-oid-{idx}"
            s!"onInstSigAuthChange('{pathStr}', {idx})"
            (if hasFeed then oid else "")
        let newAuthHtml :=
          renderNewAuthorityDrawer s!"inst-newauth-box-{idx}" s!"inst-newauth-{idx}"
            s!"submitNewAuthority('{pathStr}', {idx})"
        s!"<div class=\"param-row\">
          <div class=\"param-row-top\">
            <div style=\"display:flex;gap:7px;align-items:center;flex-wrap:wrap;\">
              {notTag}
              <span class=\"pill pill-sig\" data-tip=\"Signed or declined on the Signatures Chain once the secret is locked\">Single Signature</span>
              {trigSel}
              {authHtml}
            </div>
          </div>
          {newAuthHtml}
        </div>"
    | .time delta =>
        let (tAmt, tUnit) := splitDurationForInput delta
        let unitOpts := renderDurationUnitOptions tUnit
        let tValAttr :=
          if hasFeed then s!"value=\"{tAmt}\"" else "value=\"\" placeholder=\"amount\""
        s!"<div class=\"param-row\">
          <div class=\"param-row-top\">
            <div style=\"display:flex;gap:7px;align-items:center;flex-wrap:wrap;\">
              <span class=\"pill pill-info\" data-tip=\"Met when the clock reaches this time, counted from the moment of locking\">Elapsed Time</span>
              <span style=\"font-size:12.5px;font-weight:600;color:#334155;\">Now +</span>
              <input aria-label=\"Time from now\" id=\"inst-tamt-{idx}\" class=\"input-sm mono\" type=\"number\" min=\"1\" {tValAttr} style=\"width:82px;\" onchange=\"submitInstTimeOffset('{pathStr}', {idx})\"/>
              <select aria-label=\"Unit of time\" id=\"inst-tunit-{idx}\" class=\"select-sm\" onchange=\"submitInstTimeOffset('{pathStr}', {idx})\">{unitOpts}</select>
            </div>
          </div>
        </div>"
    | .after _ delta =>
        s!"<div class=\"param-row\">
          <div class=\"param-row-top\">
            <span class=\"pill pill-info\">Elapsed Time +{formatDuration delta}</span>
          </div>
        </div>"
    | .kzg pid z y =>
        let isNeg := underNot
        let relSym := if isNeg then "≠" else "="
        let hasVal := s.editedValuePaths.contains path
        let selPid := if hasFeed then pid else ""
        let unchosen :=
          if selPid.isEmpty then
            "<option value=\"\" selected disabled>Choose commitment...</option>"
          else ""
        let valAttr :=
          if hasVal then s!"value=\"{y}\"" else "value=\"\" placeholder=\"type a value\""
        let curEntry := (s.kzgEntries.find? (·.id == pid)).getD (s.kzgEntries.headD default)
        let polyOpts := String.intercalate "" <| s.kzgEntries.map fun (e : ExecKzgEntry) ↦
          let sel := if e.id == selPid then "selected" else ""
          s!"<option value=\"{escapeHtml e.id}\" {sel}>{escapeHtml e.displayName}</option>"
        let isAtomicCommRoot :=
          s.activePolicyId == "data_check" &&
            (path.isEmpty ||
              (path == [0] &&
                match s.canvas with
                | .gate .notGate [.leaf (.kzg _ _ _)] => true
                | _ => false))
        let badge :=
          if hasFeed then renderRecordMatchBadge s.kzgEntries s.bulletin pid z y isNeg hasVal
          else ""
        if isAtomicCommRoot then
          let eqSel := if !isNeg then "selected" else ""
          let neqSel := if isNeg then "selected" else ""
          let newCommHtml :=
            renderNewCommitmentDrawer s!"inst-newkzg-box-{idx}" s!"inst-newkzg-{idx}"
              s!"submitNewCommitment('root', {idx}, 'policy_atomic')"
          s!"<div class=\"param-row\">
            <div class=\"param-row-top\">
              <div style=\"display:flex;gap:7px;align-items:center;flex-wrap:wrap;\">
                <span class=\"pill pill-com\" data-tip=\"{escapeHtml commitmentTip}\">Commitment Match</span>
                <select aria-label=\"Commitment\" id=\"inst-kpid-{idx}\" data-prev=\"{escapeHtml selPid}\" class=\"select-sm\" onchange=\"onAtomicCommFeedChange(false, {idx})\">{unchosen}{polyOpts}<option value=\"__new__\">+ New commitment...</option></select>
                <select aria-label=\"Comparison\" id=\"inst-krel-{idx}\" class=\"select-sm mono\" onchange=\"onAtomicCommRelChange({idx})\">
                  <option value=\"eq\" {eqSel}>=</option>
                  <option value=\"neq\" {neqSel}>≠</option>
                </select>
                <input aria-label=\"Value to compare with\" id=\"inst-ky-{idx}\" class=\"input-sm mono\" type=\"text\" {valAttr} style=\"width:92px;\" onchange=\"submitAtomicCommMatch(true, {idx})\"/>
              </div>
              {badge}
            </div>
            {newCommHtml}
          </div>"
        else
          let fieldSelHtml :=
            if !hasFeed || curEntry.tableEntries.length ≤ 1 then
              s!"<input id=\"inst-kz-{idx}\" type=\"hidden\" value=\"0\"/>"
            else
              let fieldOpts := String.intercalate "" <|
                (List.range curEntry.tableEntries.length).map fun fIdx ↦
                  let sel := if fIdx == z then "selected" else ""
                  s!"<option value=\"{fIdx}\" {sel}>[#{fIdx}]</option>"
              s!"<select aria-label=\"Which value of the commitment\" id=\"inst-kz-{idx}\" class=\"select-sm mono\" onchange=\"onInstKzgFeedChange('{pathStr}', {idx})\">{fieldOpts}</select>"
          let trigSel := renderTriggerKindSelector canSwitchTrigger pathStr idx "kzg"
          let newCommHtml :=
            renderNewCommitmentDrawer s!"inst-newkzg-box-{idx}" s!"inst-newkzg-{idx}"
              s!"submitNewCommitment('{pathStr}', {idx}, 'policy')"
          s!"<div class=\"param-row\">
            <div class=\"param-row-top\">
              <div style=\"display:flex;gap:7px;align-items:center;flex-wrap:wrap;\">
                <span class=\"pill pill-com\" data-tip=\"{escapeHtml commitmentTip}\">Commitment Match</span>
                {trigSel}
                <select aria-label=\"Commitment\" id=\"inst-kpid-{idx}\" data-prev=\"{escapeHtml selPid}\" class=\"select-sm\" onchange=\"onInstKzgFeedChange('{pathStr}', {idx})\">{unchosen}{polyOpts}<option value=\"__new__\">+ New commitment...</option></select>
                {fieldSelHtml}
                <span class=\"mono\" style=\"font-weight:700;\">{relSym}</span>
                <input aria-label=\"Value to compare with\" id=\"inst-ky-{idx}\" class=\"input-sm mono\" type=\"text\" {valAttr} style=\"width:92px;\" onchange=\"submitInstKzg('{pathStr}', {idx})\"/>
              </div>
              {badge}
            </div>
            {newCommHtml}
          </div>"
    | .snark a2 a1 a0 y =>
        let curId := if hasFeed then zkEntryId s.zkConstraints a2 a1 a0 y else ""
        let pl := if hasFeed then "(unlisted statement)" else "Choose private proof..."
        let badge := if hasFeed then renderPrivateProofBadge s.bulletin a2 a1 a0 y else ""
        let mathHtml := if hasFeed then mathInline (zkMathText a2 a1 a0 y) else ""
        let trigSel := renderTriggerKindSelector canSwitchTrigger pathStr idx "snark"
        let newZkHtml :=
          renderNewZkConstraintDrawer s!"inst-newzk-box-{idx}" s!"inst-newzk-{idx}"
            s!"submitNewZkConstraint('{pathStr}', {idx})"
        s!"<div class=\"param-row\">
          <div class=\"param-row-top\">
            <div style=\"display:flex;gap:7px;align-items:center;flex-wrap:wrap;\">
              {notTag}
              <span class=\"pill pill-code\" data-tip=\"{escapeHtml privateCodeTip}\">Private Proof</span>
              {trigSel}
              <select aria-label=\"Private proof\" id=\"inst-zktpl-{idx}\" data-prev=\"{escapeHtml curId}\" class=\"select-sm\" onchange=\"onInstSnarkPresetChange('{pathStr}', {idx})\">{renderZkOptions s.zkConstraints curId pl}</select>
              {mathHtml}
            </div>
            {badge}
          </div>
          {newZkHtml}
        </div>"
    | .pubWitness k t =>
        let curId := if hasFeed then pwEntryId s.pubWitnessEntries k t else ""
        let pl := if hasFeed then k.describe t else "Choose public proof..."
        let badge :=
          if hasFeed then renderPubWitnessBadge s.bulletin s.revealedWitnesses k t else ""
        let whatTxt :=
          if hasFeed then pwPlainObject k t
          else "claim code or puzzle · met when its answer is published"
        let mathHtml := if hasFeed then mathInline (pwMathText k t) else ""
        let trigSel := renderTriggerKindSelector canSwitchTrigger pathStr idx "pub"
        let newPwHtml :=
          renderNewPubWitnessDrawer s!"inst-newpw-box-{idx}" s!"inst-newpw-{idx}"
            s!"submitNewPubWitness('{pathStr}', {idx})"
        s!"<div class=\"param-row\">
          <div class=\"param-row-top\">
            <div style=\"display:flex;gap:7px;align-items:center;flex-wrap:wrap;\">
              {notTag}
              <span class=\"pill pill-wit\" data-tip=\"{escapeHtml (publicWitnessTip k)}\">Public Proof</span>
              {trigSel}
              <select aria-label=\"Public proof\" id=\"inst-pwtpl-{idx}\" data-prev=\"{escapeHtml curId}\" class=\"select-sm\" onchange=\"onInstPubPresetChange('{pathStr}', {idx})\">{renderPwOptions s.pubWitnessEntries curId pl}</select>
              <span class=\"cond-what\">{escapeHtml whatTxt}</span>
              {mathHtml}
            </div>
            {badge}
          </div>
          {newPwHtml}
        </div>"
  String.intercalate "\n" (afterRows ++ leafRows)

/-! ## 4. Two Panels (`Lock Secret` · `Ledger`) -/

/-- Render a minimal button in the `Policy Templates` sidebar. -/
def renderPolicyDockBtn (activeId : String) (sp : SavedPolicy) : String :=
  let cls := if sp.id == activeId then "dock-item active" else "dock-item"
  let pidJs := escapeJsSingle sp.id
  s!"<button type=\"button\" class=\"{cls}\" onclick=\"sendAction(\{kind:'selectSavedPolicy', policyId:'{pidJs}'})\">
    <div class=\"dock-item-title\">
      <span>{escapeHtml sp.title}</span>
    </div>
  </button>"

/-- Render a live strip of all current `Commitments on Ledger` inside `Lock Secret` whenever the
active policy references a `Commitment Match` leaf (clicking a commitment selects it). -/
def renderPoliciesCommitmentsStrip (s : EditorState) (topPosition : Bool) : String :=
  let kzgLeaves := s.canvas.collectLeafPaths.filterMap fun (p, a) ↦
    match a with
    | .kzg pid _ _ => some (p, pid)
    | _ => none
  let targetOpt :=
    (kzgLeaves.find? (fun (p, _) ↦ !s.selectedFeedPaths.contains p)).orElse
      (fun () ↦ kzgLeaves.head?)
  match targetOpt with
  | none => ""
  | some (firstPath, activePid) =>
      let hasFeed := s.selectedFeedPaths.contains firstPath
      let pathStr := formatNodePath firstPath
      let isElapsed := s.activePolicyId == "relative_time"
      let isAtomicComm :=
        s.activePolicyId == "data_check" &&
          (firstPath.isEmpty ||
            (firstPath == [0] &&
              match s.canvas with
              | .gate .notGate [.leaf (.kzg _ _ _)] => true
              | _ => false))
      let curNegJs :=
        match s.canvas with
        | .gate .notGate [.leaf (.kzg _ _ _)] => "true"
        | _ => "false"
      let cards := String.intercalate "\n" <| s.kzgEntries.map fun e ↦
        let isSel := hasFeed && e.id == activePid
        let borderStyle :=
          if isSel then "border:1.5px solid #0284c7;background:#f0f9ff;"
          else "border:1px solid #cbd5e1;background:#ffffff;"
        let pidJs := escapeJsSingle e.id
        let clickJs :=
          if isAtomicComm then
            s!"sendAction(\{kind:'setCommitmentMatchAuto', onSecretTab:false, polyId:'{pidJs}', negated:{curNegJs}})"
          else if isElapsed then
            s!"sendAction(\{kind:'elapsedTrigKzgAuto', polyId:'{pidJs}', z:0, negated:false})"
          else
            s!"sendAction(\{kind:'instActiveKzgAuto', path:'{pathStr}', polyId:'{pidJs}', z:0})"
        let opened0 := s.bulletin.any (fun a ↦
          match a.lit.atom with
          | .kzg p idx _ => p == e.id && idx == 0
          | _ => false)
        let statusChip :=
          if opened0 then
            let val := evalPolyModQ e.proverCoeffs 0
            s!"<span class=\"chip chip-sm chip-ok\">✓ Opened: {val}</span>"
          else
            -- This strip is a picker: a commitment that is still closed carries no status word.
            ""
        s!"<button type=\"button\" onclick=\"{clickJs}\" data-tip=\"Select {escapeHtml e.displayName}\" style=\"text-align:left;padding:6px 11px;border-radius:999px;cursor:pointer;{borderStyle}display:inline-flex;align-items:center;gap:7px;\">
          <span style=\"font-size:12px;font-weight:700;color:#0f172a;\">{escapeHtml e.displayName}</span>
          {statusChip}
        </button>"
      let wrapStyle :=
        if topPosition then "margin-bottom:10px;"
        else "margin-top:10px;padding-top:10px;border-top:1px dashed #cbd5e1;"
      s!"<div style=\"{wrapStyle}\">
        <div style=\"display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;flex-wrap:wrap;gap:6px;\">
          <span class=\"row-label\" style=\"color:#0369a1;\">Commitments Chain ({s.kzgEntries.length})</span>
          <button type=\"button\" class=\"link-btn\" style=\"font-size:11.5px;\" onclick=\"sendAction(\{kind:'setTab', tab:2})\">Open on Ledger &rarr;</button>
        </div>
        <div style=\"display:flex;gap:7px;flex-wrap:wrap;\">
          {cards}
        </div>
      </div>"

/-- Render a live strip of all current `ZK Constraints` on the Ledger whenever the active policy
references a `Private Proof` leaf (symmetrical to `Commitments Chain`). -/
def renderPoliciesZkConstraintsStrip (s : EditorState) (topPosition : Bool) : String :=
  let zkLeaves := s.canvas.collectLeafPaths.filterMap fun (p, a) ↦
    match a with
    | .snark a2 a1 a0 y => some (p, a2, a1, a0, y)
    | _ => none
  let targetOpt :=
    (zkLeaves.find? (fun (p, _, _, _, _) ↦ !s.selectedFeedPaths.contains p)).orElse
      (fun () ↦ zkLeaves.head?)
  match targetOpt with
  | none => ""
  | some (firstPath, curA2, curA1, curA0, curY) =>
      let hasFeed := s.selectedFeedPaths.contains firstPath
      let pathStr := formatNodePath firstPath
      let isElapsed := s.activePolicyId == "relative_time"
      let cards := String.intercalate "\n" <| s.zkConstraints.map fun t ↦
        let isSel :=
          hasFeed && t.a2 == curA2 && t.a1 == curA1 && t.a0 == curA0 && t.sampleY == curY
        let borderStyle :=
          if isSel then "border:1.5px solid #6542ad;background:#f7f5fd;"
          else "border:1px solid #cbd5e1;background:#ffffff;"
        let clickJs :=
          if isElapsed then
            s!"sendAction(\{kind:'elapsedTrigSnark', zkId:'{escapeJsSingle t.id}'})"
          else
            s!"sendAction(\{kind:'instActiveSnark', path:'{pathStr}', zkId:'{escapeJsSingle t.id}'})"
        let proven := s.bulletin.any (fun a ↦
          a.lit == { atom := .snark t.a2 t.a1 t.a0 t.sampleY, expected := true })
        let statusChip :=
          if proven then
            "<span class=\"chip chip-sm chip-ok\">✓ Proven</span>"
          else
            -- This strip is a picker: an entry that is not proven yet carries no status word.
            ""
        s!"<button type=\"button\" onclick=\"{clickJs}\" data-tip=\"Select {escapeHtml t.title}\" style=\"text-align:left;padding:6px 11px;border-radius:999px;cursor:pointer;{borderStyle}display:inline-flex;align-items:center;gap:7px;\">
          <span style=\"font-size:12px;font-weight:700;color:#0f172a;\">{escapeHtml t.title}</span>
          {statusChip}
        </button>"
      let wrapStyle :=
        if topPosition then "margin-bottom:10px;"
        else "margin-top:10px;padding-top:10px;border-top:1px dashed #cbd5e1;"
      s!"<div style=\"{wrapStyle}\">
        <div style=\"display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;flex-wrap:wrap;gap:6px;\">
          <span class=\"row-label\" style=\"color:#6542ad;\">Private Proofs Chain ({s.zkConstraints.length})</span>
          <button type=\"button\" class=\"link-btn\" style=\"font-size:11.5px;\" onclick=\"sendAction(\{kind:'setTab', tab:2})\">Prove on Ledger &rarr;</button>
        </div>
        <div style=\"display:flex;gap:7px;flex-wrap:wrap;\">
          {cards}
        </div>
      </div>"

/-- Render a live strip of all current `Public Proofs` on the Ledger whenever the active policy
references a `Public Proof` leaf (symmetrical to `Commitments Chain` & `Private Proofs Chain`). -/
def renderPoliciesPubWitnessStrip (s : EditorState) (topPosition : Bool) : String :=
  let pwLeaves := s.canvas.collectLeafPaths.filterMap fun (p, a) ↦
    match a with
    | .pubWitness k t => some (p, k, t)
    | _ => none
  let targetOpt :=
    (pwLeaves.find? (fun (p, _, _) ↦ !s.selectedFeedPaths.contains p)).orElse
      (fun () ↦ pwLeaves.head?)
  match targetOpt with
  | none => ""
  | some (firstPath, curK, curT) =>
      let hasFeed := s.selectedFeedPaths.contains firstPath
      let pathStr := formatNodePath firstPath
      let isElapsed := s.activePolicyId == "relative_time"
      let cards := String.intercalate "\n" <| s.pubWitnessEntries.map fun p ↦
        let isSel := hasFeed && p.kind == curK && p.target == curT
        let borderStyle :=
          if isSel then "border:1.5px solid #0e7490;background:#ecfeff;"
          else "border:1px solid #cbd5e1;background:#ffffff;"
        let clickJs :=
          if isElapsed then
            s!"sendAction(\{kind:'elapsedTrigPubWitness', pwId:'{escapeJsSingle p.id}'})"
          else
            s!"sendAction(\{kind:'instActivePubWitness', path:'{pathStr}', pwId:'{escapeJsSingle p.id}'})"
        let revOpt := s.revealedWitnesses.find? (fun (a, _) ↦
          a == EventAtom.pubWitness p.kind p.target)
        let statusChip :=
          match revOpt with
          | some _ =>
              let done := if p.kind == PubPredKind.hashLock then "Revealed" else "Solved"
              s!"<span class=\"chip chip-sm chip-ok\">✓ {done}</span>"
          | none =>
              -- This strip is a picker: an entry that is still open carries no status word.
              ""
        s!"<button type=\"button\" onclick=\"{clickJs}\" data-tip=\"Select {escapeHtml p.title}\" style=\"text-align:left;padding:6px 11px;border-radius:999px;cursor:pointer;{borderStyle}display:inline-flex;align-items:center;gap:7px;\">
          <span style=\"font-size:12px;font-weight:700;color:#0f172a;\">{escapeHtml p.title}</span>
          {statusChip}
        </button>"
      let wrapStyle :=
        if topPosition then "margin-bottom:10px;"
        else "margin-top:10px;padding-top:10px;border-top:1px dashed #cbd5e1;"
      s!"<div style=\"{wrapStyle}\">
        <div style=\"display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;flex-wrap:wrap;gap:6px;\">
          <span class=\"row-label\" style=\"color:#0e7490;\">Public Proofs Chain ({s.pubWitnessEntries.length})</span>
          <button type=\"button\" class=\"link-btn\" style=\"font-size:11.5px;\" onclick=\"sendAction(\{kind:'setTab', tab:2})\">Reveal on Ledger &rarr;</button>
        </div>
        <div style=\"display:flex;gap:7px;flex-wrap:wrap;\">
          {cards}
        </div>
      </div>"

/-- Symbolic key name for an authority inside a policy formula (`"pk1"` → `"pk₁"`, `"pk4"` → `"pk₄"`). -/
def oracleMathSym (oid : OracleId) : String :=
  oraclePkSymbol oid

/-- Peel a root leaf or unary `NOT` chain down to `(leafPath, negated, atom)` when the canvas
consists of a single atomic condition. -/
def peelRootAtom : NodePath → Bool → CanvasNode → Option (NodePath × Bool × EventAtom)
  | path, neg, .leaf a => some (path, neg, a)
  | path, neg, .gate .notGate [c] => peelRootAtom (path ++ [0]) (!neg) c
  | _, _, _ => none

/-- Natural-language clause for a single design-time `EventAtom` at `path` on `Lock Secret`.
Respects `s.selectedFeedPaths` and `s.editedValuePaths` (printing generic role phrases until an
entity/entry/duration/value is chosen), treats `.time d` as a relative lock-time duration rather
than a Unix epoch, and uses role placeholders when `isSchematic` (`Edit Structure`) is active. -/
def canvasAtomClause (s : EditorState) (isSchematic : Bool) (path : NodePath)
    (negated : Bool) : EventAtom → String
  | .sig oid tag =>
      let unchosen := isSchematic || !s.selectedFeedPaths.contains path
      if unchosen then
        if !negated then "a chosen authority signs" else "a chosen authority declines"
      else
        let who := plainAuthorityOf s.oracles oid
        let topic := if tag == blobScopeTag || tag.isEmpty then "" else s!" “{tag}”"
        if !negated then s!"{who} signs{topic}" else s!"{who} declines{topic}"
  | .time d =>
      let unchosen := isSchematic || !s.selectedFeedPaths.contains path
      if unchosen then
        if !negated then "a waiting period passes" else "fewer than the waiting period have passed"
      else
        if !negated then s!"{formatDuration d} pass"
        else s!"fewer than {formatDuration d} have passed"
  | .kzg pid z y =>
      let unchosenFeed := isSchematic || !s.selectedFeedPaths.contains path
      if unchosenFeed then
        if !negated then "a chosen commitment equals a chosen value"
        else "a chosen commitment differs from a chosen value"
      else
        let name := recordDisplayName s.kzgEntries pid
        let lhs := if z == 0 then name else s!"{name} (value {z + 1})"
        let valStr := if s.editedValuePaths.contains path then toString y else "a chosen value"
        if !negated then s!"{lhs} is opened and equals {valStr}"
        else s!"{lhs} is opened and differs from {valStr}"
  | .snark a2 a1 a0 y =>
      let unchosen := isSchematic || !s.selectedFeedPaths.contains path
      if unchosen then
        if !negated then "a chosen private code is proven"
        else "a chosen private code is proved wrong"
      else
        let title := statementTitle s.zkConstraints s.pubWitnessEntries (.snark a2 a1 a0 y)
        if !negated then s!"{title} is proven" else s!"{title} is proved wrong"
  | .pubWitness k t =>
      let unchosen := isSchematic || !s.selectedFeedPaths.contains path
      if unchosen then
        if !negated then "a chosen public proof is published"
        else "a chosen puzzle has no answer"
      else
        let title := statementTitle s.zkConstraints s.pubWitnessEntries (.pubWitness k t)
        if negated then s!"{title} is shown to have no answer"
        else if k == .hashLock then s!"{title} is revealed"
        else s!"{title} is solved"
  | .after anchor d =>
      let inner := canvasAtomClause s isSchematic path negated anchor
      if isSchematic || !s.selectedFeedPaths.contains path then
        s!"{inner}, then a waiting period passes"
      else
        s!"{inner}, then {formatDuration d} pass"

mutual

/-- Recursive natural-language clause grammar over a design-time `CanvasNode`, propagating `NOT`
by De Morgan while tracking each leaf's `NodePath` for `selectedFeedPaths` and `editedValuePaths`. -/
def canvasClause (s : EditorState) (isSchematic : Bool) (path : NodePath)
    (negated nested : Bool) : CanvasNode → String
  | .leaf atom => canvasAtomClause s isSchematic path negated atom
  | .gate .notGate [c] => canvasClause s isSchematic (path ++ [0]) (!negated) nested c
  | .gate .notGate cs =>
      plainGroup nested " and " (canvasClauseList s isSchematic path (!negated) 0 cs)
  | .gate (.afterGate d) [c] =>
      let inner := canvasClause s isSchematic (path ++ [0]) negated false c
      let unchosenDur := isSchematic || !s.selectedFeedPaths.contains path
      let body :=
        if unchosenDur then s!"{inner}, then a waiting period passes"
        else s!"{inner}, then {formatDuration d} pass"
      if nested then s!"({body})" else body
  | .gate (.afterGate d) cs =>
      let inner := plainGroup false " and " (canvasClauseList s isSchematic path negated 0 cs)
      let unchosenDur := isSchematic || !s.selectedFeedPaths.contains path
      let body :=
        if unchosenDur then s!"{inner}, then a waiting period passes"
        else s!"{inner}, then {formatDuration d} pass"
      if nested then s!"({body})" else body
  | .gate .andGate cs =>
      let sep := if negated then " or " else " and "
      plainGroup nested sep (canvasClauseList s isSchematic path negated 0 cs)
  | .gate .orGate cs =>
      let sep := if negated then " and " else " or "
      plainGroup nested sep (canvasClauseList s isSchematic path negated 0 cs)
  | .gate (.thresholdGate k) cs =>
      let kEff := if negated then cs.length + 1 - k else k
      let body :=
        s!"at least {kEff} of: " ++
          String.intercalate "; " (canvasClauseList s isSchematic path negated 0 cs)
      if nested then s!"({body})" else body

/-- Structural helper mapping `canvasClause` across indexed gate children. -/
def canvasClauseList (s : EditorState) (isSchematic : Bool) (parentPath : NodePath)
    (negated : Bool) (idx : Nat) : List CanvasNode → List String
  | [] => []
  | c :: cs =>
      canvasClause s isSchematic (parentPath ++ [idx]) negated true c ::
        canvasClauseList s isSchematic parentPath negated (idx + 1) cs

end

/-- 1-2 phrase natural-language description of what the active policy on `Lock Secret` asks for:
generic sentences when parameters are unchosen (or in `Edit Structure`), concrete sentences once
selected, and the recursive `canvasClause` grammar for composed (`AND` / `OR` / `NOT` / `k-of-n`)
policies. -/
def renderPolicyHeadProse (s : EditorState) : String :=
  let isSchematic := s.structureMode
  match peelRootAtom [] false s.canvas with
  | some (leafPath, negated, atom) =>
      let unchosen := isSchematic || !s.selectedFeedPaths.contains leafPath
      match atom with
      | .sig oid tag =>
          if unchosen then
            if !negated then "Opens when a chosen authority signs for this secret."
            else "Opens when a chosen authority declines for this secret."
          else
            let who := plainAuthorityOf s.oracles oid
            let what :=
              if tag == blobScopeTag || tag.isEmpty then "for this secret" else s!"“{tag}”"
            if !negated then s!"Opens when {who} signs {what}."
            else s!"Opens when {who} declines {what}."
      | .time d =>
          if unchosen then
            "Opens once a chosen waiting period has passed since locking."
          else
            let span := formatDurationLong d
            let aux :=
              if span == "1d" || span == "1h" || span == "1m" || span == "1s" then "has"
              else "have"
            s!"Opens once {span} {aux} passed since locking."
      | .kzg pid z y =>
          let rel := if !negated then "equals" else "differs from"
          if unchosen then
            s!"Opens when a chosen commitment on the Commitments Chain is opened and {rel} a chosen value."
          else
            let name := recordDisplayName s.kzgEntries pid
            let lhs := if z == 0 then name else s!"{name} (value {z + 1})"
            let valStr :=
              if s.editedValuePaths.contains leafPath then toString y else "a chosen value"
            s!"Opens when {lhs} is opened on the Commitments Chain and {rel} {valStr}."
      | .snark a2 a1 a0 y =>
          if unchosen then
            "Opens when a holder proves knowledge of a chosen private code without revealing it."
          else
            let title := statementTitle s.zkConstraints s.pubWitnessEntries (.snark a2 a1 a0 y)
            if !negated then
              s!"Opens when a holder proves knowledge of {title} without revealing the code."
            else
              s!"Opens when {title} is proved wrong."
      | .pubWitness k t =>
          if unchosen then
            "Opens when a chosen claim code or puzzle solution is published on the Public Proofs Chain."
          else
            let title := statementTitle s.zkConstraints s.pubWitnessEntries (.pubWitness k t)
            if negated then s!"Opens when {title} is shown to have no answer."
            else if k == .hashLock then
              s!"Opens when the code for {title} is published on the Public Proofs Chain."
            else
              s!"Opens when a valid solution for {title} is published on the Public Proofs Chain."
      | .after anchor d =>
          if isSchematic then
            "Opens a chosen waiting period after the trigger condition is met."
          else
            let trig := canvasAtomClause s false leafPath negated anchor
            let span :=
              if s.selectedFeedPaths.contains leafPath then formatDurationLong d
              else "a chosen waiting period"
            s!"Opens {span} after {trig}."
  | none =>
      match s.canvas with
      | .gate (.afterGate d) [c] =>
          if isSchematic then
            "Opens a chosen waiting period after the trigger condition is met."
          else
            let trig := canvasClause s false [0] false false c
            let span :=
              if s.selectedFeedPaths.contains [] then formatDurationLong d
              else "a chosen waiting period"
            s!"Opens {span} after {trig}."
      | _ =>
          s!"Opens when {canvasClause s isSchematic [] false false s.canvas}."

/-- Symbolic formula for a single design-time `EventAtom` at `path` (shown under `Show math`). -/
def canvasAtomFormula (s : EditorState) (isSchematic : Bool) (path : NodePath) :
    EventAtom → String
  | .sig oid tag =>
      if isSchematic then "sig(pk, @blob)"
      else if !s.selectedFeedPaths.contains path then "sig(?, @blob)"
      else
        let scope := if tag == blobScopeTag || tag.isEmpty then "@blob" else s!"“{tag}”"
        s!"sig({oracleMathSym oid}, {scope})"
  | .time d =>
      if isSchematic then "time(t₀ + Δ)"
      else if !s.selectedFeedPaths.contains path then "time(t₀ + ?)"
      else s!"time(t₀ + {formatDuration d})"
  | .kzg pid z y =>
      if isSchematic then "commit(C) = y"
      else if !s.selectedFeedPaths.contains path then "commit(?) = ?"
      else
        let lhs := formatCommLhs s.kzgEntries pid z
        let rhs := if s.editedValuePaths.contains path then toString y else "?"
        s!"commit({lhs}) = {rhs}"
  | .snark a2 a1 a0 _ =>
      if isSchematic then "zkProof(P(w)·G = Y)"
      else if !s.selectedFeedPaths.contains path then "zkProof(P(w)·G = ?)"
      else s!"zkProof(({formatQuadPoly "w" a2 a1 a0})·G = Y)"
  | .pubWitness k t =>
      if isSchematic then "pubProof(R, y)"
      else if !s.selectedFeedPaths.contains path then "pubProof(R, ?)"
      else
        match k with
        | .hashLock => "hashLock(SHA-256(code) = y)"
        | .factor => s!"factor(w | {t})"
        | .discreteLog => s!"dlog(5^w ≡ {t % 65537} mod 65537)"
        | .hashMod => s!"hashTag(SHA-256(w) ≡ {t % 1000} mod 1000)"
        | .powNonce => s!"pow(SHA-256({t} ‖ w) < 2^247)"
  | .after anchor d =>
      let inner := canvasAtomFormula s isSchematic path anchor
      if isSchematic then s!"AFTER[+Δ]({inner})"
      else if !s.selectedFeedPaths.contains path then s!"AFTER[+?]({inner})"
      else s!"AFTER[+{formatDuration d}]({inner})"

mutual

/-- Recursive symbolic logical formula (`¬`, `∧`, `∨`, `AFTER`, `Thresh`) over `CanvasNode`. -/
def canvasFormulaAux (s : EditorState) (isSchematic : Bool) (path : NodePath)
    (nested : Bool) : CanvasNode → String
  | .leaf a => canvasAtomFormula s isSchematic path a
  | .gate .notGate [.leaf (.kzg pid z y)] =>
      let cPath := path ++ [0]
      if isSchematic then "commit(C) ≠ y"
      else if !s.selectedFeedPaths.contains cPath then "commit(?) ≠ ?"
      else
        let lhs := formatCommLhs s.kzgEntries pid z
        let rhs := if s.editedValuePaths.contains cPath then toString y else "?"
        s!"commit({lhs}) ≠ {rhs}"
  | .gate .notGate [.leaf a] =>
      s!"¬{canvasAtomFormula s isSchematic (path ++ [0]) a}"
  | .gate .notGate [c] =>
      s!"¬({canvasFormulaAux s isSchematic (path ++ [0]) false c})"
  | .gate .notGate cs =>
      s!"¬({plainGroup false " ∧ " (canvasFormulaList s isSchematic path 0 cs)})"
  | .gate (.afterGate d) [c] =>
      let inner := canvasFormulaAux s isSchematic (path ++ [0]) false c
      if isSchematic then s!"AFTER[+Δ]({inner})"
      else if !s.selectedFeedPaths.contains path then s!"AFTER[+?]({inner})"
      else s!"AFTER[+{formatDuration d}]({inner})"
  | .gate (.afterGate d) cs =>
      let inner := plainGroup false " ∧ " (canvasFormulaList s isSchematic path 0 cs)
      if isSchematic then s!"AFTER[+Δ]({inner})"
      else if !s.selectedFeedPaths.contains path then s!"AFTER[+?]({inner})"
      else s!"AFTER[+{formatDuration d}]({inner})"
  | .gate .andGate cs =>
      plainGroup nested " ∧ " (canvasFormulaList s isSchematic path 0 cs)
  | .gate .orGate cs =>
      plainGroup nested " ∨ " (canvasFormulaList s isSchematic path 0 cs)
  | .gate (.thresholdGate k) cs =>
      s!"Thresh[{k}/{cs.length}](" ++
        String.intercalate ", " (canvasFormulaList s isSchematic path 0 cs) ++ ")"

/-- Structural helper mapping `canvasFormulaAux` across indexed gate children. -/
def canvasFormulaList (s : EditorState) (isSchematic : Bool) (parentPath : NodePath)
    (idx : Nat) : List CanvasNode → List String
  | [] => []
  | c :: cs =>
      canvasFormulaAux s isSchematic (parentPath ++ [idx]) true c ::
        canvasFormulaList s isSchematic parentPath (idx + 1) cs

end

/-- Symbolic logical formula for the active policy header on `Lock Secret` (`Show math`). -/
def renderPolicyHeadFormula (s : EditorState) : String :=
  canvasFormulaAux s s.structureMode [] false s.canvas

/-- Render Panel 1: `Lock Secret` — merges `Policy Templates` + on-the-fly `Policy` editor on top
with the `Lock Secret` box directly below (no separate instance list or save-instance clutter). -/
def renderLockSecretPage (s : EditorState) : String :=
  let isAtomicPol (sp : SavedPolicy) : Bool :=
    sp.id != "relative_time" &&
      match sp.policy with
      | .atom _ | .not (.atom _) => true
      | _ => false
  let atomicPols := s.savedPolicies.filter isAtomicPol
  let composedPols := s.savedPolicies.filter (fun sp ↦ !isAtomicPol sp)
  let atomicHtml := String.intercalate "\n" (atomicPols.map (renderPolicyDockBtn s.activePolicyId))
  let composedHtml :=
    String.intercalate "\n" (composedPols.map (renderPolicyDockBtn s.activePolicyId))
  let showSchematic := s.structureMode
  let structBtnLbl := if s.structureMode then "Done Editing Structure" else "Edit Structure"
  let structBtnCls := if s.structureMode then "btn btn-indigo" else "btn"
  let headHtml :=
    s!"<div class=\"card-head\">
      <div style=\"display:flex;align-items:center;gap:8px;flex-wrap:wrap;\">
        <span class=\"pill pill-unknown\">Policy</span>
        <input aria-label=\"Policy name\" id=\"pol-title-input\" class=\"input-sm\" type=\"text\" value=\"{escapeHtml s.policyNameDraft}\" style=\"font-weight:700;width:215px;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ submitRenamePolicy(); }\"/>
        <button type=\"button\" class=\"btn\" onclick=\"submitRenamePolicy()\">Rename</button>
      </div>
      <div style=\"display:flex;gap:8px;align-items:center;flex-wrap:wrap;\">
        <button type=\"button\" class=\"{structBtnCls}\" onclick=\"sendAction(\{kind:'toggleStructureMode'})\">{structBtnLbl}</button>
      </div>
      <div class=\"policy-head-desc\">
        <div>{escapeHtml (renderPolicyHeadProse s)}</div>
        {mathLine (escapeHtml (renderPolicyHeadFormula s))}
      </div>
    </div>"
  -- The chain pickers always sit below the rows they feed.
  let bottomLedgerComms := renderPoliciesCommitmentsStrip s false
  let bottomLedgerZks := renderPoliciesZkConstraintsStrip s false
  let bottomLedgerPubs := renderPoliciesPubWitnessStrip s false
  let instPanelHtml :=
    if s.structureMode then ""
    else
      s!"<div class=\"inst-panel\">
        <div class=\"param-list\" style=\"margin-top:0;\">
          {renderInstanceLeafRows s}
        </div>
        {bottomLedgerComms}
        {bottomLedgerZks}
        {bottomLedgerPubs}
      </div>"
  let livePolSummary := s.livePolicySummary
  let lockCardHtml :=
    s!"<div class=\"card\">
      <div class=\"card-head\">
        <h2>Lock Secret</h2>
        <span class=\"pill pill-info\">{escapeHtml livePolSummary}</span>
      </div>
      <div class=\"card-body\" style=\"padding:15px 18px;\">
        <div class=\"lock-inline-form\">
          <div>
            <label class=\"field-lbl\" for=\"secret-name-input\">Secret Name</label>
            <input id=\"secret-name-input\" class=\"secret-input\" type=\"text\" value=\"{escapeHtml s.secretNameDraft}\" placeholder=\"e.g. Q4 Report Key\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ submitSealSecret(); }\"/>
          </div>
          <div>
            <label class=\"field-lbl\" for=\"secret-input\">Secret Value</label>
            <input id=\"secret-input\" class=\"secret-input mono\" type=\"text\" value=\"{escapeHtml s.secretDraft}\" placeholder=\"Confidential value to lock...\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ submitSealSecret(); }\"/>
          </div>
          <button type=\"button\" class=\"btn btn-primary\" style=\"padding:10px 18px;font-size:13.5px;font-weight:700;height:40px;white-space:nowrap;\" onclick=\"submitSealSecret()\">
            Lock Secret &rarr;
          </button>
        </div>
      </div>
    </div>"
  s!"<div class=\"policies-grid\">
    <div class=\"card\">
      <div class=\"card-head\">
        <h2>Policy Templates</h2>
      </div>
      <div style=\"padding:12px 12px 4px;display:flex;gap:6px;\">
        <input aria-label=\"Name of the new policy\" id=\"new-pol-name\" class=\"input-sm\" type=\"text\" placeholder=\"New policy...\" style=\"flex:1;min-width:0;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ submitNewPolicy(); }\"/>
        <button type=\"button\" class=\"btn btn-primary\" onclick=\"submitNewPolicy()\">+ New</button>
      </div>
      <div class=\"dock-list\">
        <div class=\"dock-section-lbl\">Atomic</div>
        {atomicHtml}
        <div class=\"dock-divider\"></div>
        <div class=\"dock-section-lbl\">Composed</div>
        {composedHtml}
      </div>
    </div>

    <div style=\"display:flex;flex-direction:column;gap:16px;\">
      <div class=\"card\">
        {headHtml}
        {renderCanvasSvg s.oracles s.kzgEntries s.zkConstraints s.pubWitnessEntries s.selectedFeedPaths s.editedValuePaths showSchematic s.structureMode s.structureMode s.selectedPath s.canvas}
        {renderStructureToolbar s}
        {instPanelHtml}
      </div>
      {lockCardHtml}
    </div>
  </div>"

/-- Two chain links in the current text colour: the mark of a public chain on the Ledger. -/
def chainGlyph : String :=
  "<svg class=\"chain-glyph\" viewBox=\"0 0 22 10\" aria-hidden=\"true\"><rect x=\"1\" y=\"1.5\" width=\"12\" height=\"7\" rx=\"3.5\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"1.7\"/><rect x=\"9\" y=\"1.5\" width=\"12\" height=\"7\" rx=\"3.5\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"1.7\"/></svg>"

/-- A small picture of a piece of public data: a 5×5 grid, mirrored left to right, whose cells are
filled according to bits of the data's SHA-256 digest. The same data always gives the same
picture, and different data a different one (up to the 15 bits it shows). -/
def blobPictureSvg (data : ByteArray) : String :=
  let digest := Sha256.sha256 data
  let bit := fun (i : Nat) ↦ (digest[i / 8]!.toNat >>> (i % 8)) % 2 == 1
  let cell := fun (col row : Nat) ↦
    s!"<rect x=\"{col}\" y=\"{row}\" width=\"1\" height=\"1\"/>"
  let cells := (List.range 15).filterMap fun i ↦
    if bit i then
      let col := i / 5
      let row := i % 5
      some (if col == 2 then cell 2 row else cell col row ++ cell (4 - col) row)
    else none
  s!"<svg class=\"blob-pic\" viewBox=\"0 0 5 5\" aria-hidden=\"true\">{String.join cells}</svg>"

/-- The data an entry puts on its chain, as a small tile beside the entry's description. `kindCls`
colours it by chain, `state` is `""`, `"done"` (opened, proven, revealed, unlocked) or `"dead"`,
and `what` says in plain words what the data is. -/
def blobTile (kindCls state what : String) (data : ByteArray) : String :=
  let stateCls := if state.isEmpty then "" else s!" blob-{state}"
  s!"<span class=\"blob-tile {kindCls}{stateCls}\" data-tip=\"{escapeHtml what}\">{blobPictureSvg data}</span>"

/-- Lay out the entries of a chain: every description row with its data tile beside it, and the
tiles joined into a small chain of their own. `ids`, `tiles` and `rows` go together by position;
an entry's id is what a secret's policy links to (`showEntry`). -/
def chainWithBlobs (ids tiles rows : List String) : String :=
  if rows.isEmpty then ""
  else
    let n := rows.length
    let items := (List.zipIdx ((rows.zip tiles).zip ids)).map fun (((row, tile), id), i) ↦
      let ends :=
        (if i == 0 then " rail-first" else "") ++ (if i + 1 == n then " rail-last" else "")
      s!"<div class=\"chain-item\" id=\"{escapeHtml id}\">{row}<div class=\"blob-rail{ends}\">{tile}</div></div>"
    "<div class=\"blob-caption\">public data</div>\n" ++ String.intercalate "\n" items

/-- Public data of a private-proof entry: its statement. -/
def zkBlobData (t : WitnessPolyTemplate) : ByteArray :=
  (s!"zk|{t.a2}|{t.a1}|{t.a0}|{t.sampleY}").toUTF8

/-- Public data of a public-witness entry: its lock or puzzle. -/
def pwBlobData (p : PublicWitnessTemplate) : ByteArray :=
  (s!"pw|{p.kind.slug}|{p.target}").toUTF8

/-- Public data of a signature entry: which authority is asked, and about what. -/
def sigBlobData (oid : OracleId) (tag : String) : ByteArray :=
  (s!"sig|{oid}|{tag}").toUTF8

/-- Page id of the chain entry (or of the clock) on which the event `atom` happens: what a
secret's policy links to. `none` for a statement that is not listed on a chain. -/
def entryAnchor (s : EditorState) : EventAtom → Option String
  | .kzg pid _ _ => some s!"entry-com-{pid}"
  | .snark a2 a1 a0 y => (findZkEntry? s.zkConstraints a2 a1 a0 y).map fun t ↦ s!"entry-zk-{t.id}"
  | .pubWitness k t => (findPwEntry? s.pubWitnessEntries k t).map fun p ↦ s!"entry-pw-{p.id}"
  | .sig oid tag => some s!"entry-sig-{oid}-{tag}"
  | .time _ => some "world-clock"
  | .after anchor _ => entryAnchor s anchor

/-- `onclick` that shows the entry with page id `anchor` on its chain. -/
def showEntryJs (anchor : String) : String :=
  s!"showEntry('{escapeHtml (escapeJsSingle anchor)}')"

/-- `"done"` when `atom` is attested as met, `"dead"` when its opposite is, `""` otherwise. -/
def blobStateOf (s : EditorState) (atom : EventAtom) : String :=
  if s.bulletin.any (fun a ↦ a.lit == { atom := atom, expected := true }) then "done"
  else if s.bulletin.any (fun a ↦ a.lit == { atom := atom, expected := false }) then "dead"
  else ""

/-- Chain colour class (`blob-commitment`, `blob-zk`, `blob-pw`, `blob-sig`), live tile state
(`"done"`, `"dead"`, or `""`), and 5×5 `blobPictureSvg` of the chain entry behind `atom`, matching
its tile on the chains below. -/
def entryTileVisual (s : EditorState) : EventAtom → String × String × String
  | .kzg pid z _ =>
      let entry? := s.kzgEntries.find? (·.id == pid)
      let opened := s.bulletin.any fun a ↦
        match a.lit.atom with
        | .kzg p z' _ => p == pid && z' == z
        | _ => false
      ("blob-commitment",
        if opened then "done" else "",
        (entry?.map fun e ↦ blobPictureSvg e.commitment.toBytes).getD "")
  | .snark a2 a1 a0 y =>
      ("blob-zk",
        blobStateOf s (.snark a2 a1 a0 y),
        ((findZkEntry? s.zkConstraints a2 a1 a0 y).map fun t ↦
          blobPictureSvg (zkBlobData t)).getD "")
  | .pubWitness k t =>
      ("blob-pw",
        blobStateOf s (.pubWitness k t),
        ((findPwEntry? s.pubWitnessEntries k t).map fun p ↦
          blobPictureSvg (pwBlobData p)).getD "")
  | .sig oid tag =>
      ("blob-sig", blobStateOf s (.sig oid tag), blobPictureSvg (sigBlobData oid tag))
  | .time _ => ("", "", "")
  | .after anchor _ => entryTileVisual s anchor

/-- Render a chain entry referenced inside a secret's sentence as a rich inline chain chip:
its chain-coloured 5×5 `blobPictureSvg` mini-tile, its live resolved/declined state, and its bold
name, linking to that entry on its chain (`showEntry`). -/
def renderBlobLink (s : EditorState) (atom : EventAtom) (name : String) : String :=
  let (kindCls, state, picture) := entryTileVisual s atom
  let stateCls := if state.isEmpty then "" else s!" blob-link-{state}"
  let picHtml :=
    if picture.isEmpty then ""
    else s!"<span class=\"blob-link-tile {kindCls}\">{picture}</span>"
  let inner := s!"{picHtml}<span class=\"blob-link-name\">{escapeHtml name}</span>"
  match entryAnchor s atom with
  | some anchor =>
      s!"<button type=\"button\" class=\"blob-link{stateCls}\" onclick=\"{showEntryJs anchor}\" data-tip=\"Show this entry on its chain\">{inner}</button>"
  | none =>
      s!"<span class=\"blob-link{stateCls}\">{inner}</span>"

/-- What a policy waits for, as one plain phrase in which every name is rendered as a rich inline
chain chip linking to its entry on a chain (`policySentence` with rich entry chips). -/
def policySentenceHtml (s : EditorState) (pol : Policy) : String :=
  let named := fun (atom : EventAtom) (name : String) ↦ renderBlobLink s atom name
  plainMonotone
    (fun l ↦
      plainAtomWith named s.oracles s.kzgEntries s.zkConstraints s.pubWitnessEntries l.expected
        l.atom)
    false pol.toNNF

/-- Whether every value of commitment `e` has been opened on the Ledger. -/
def commitmentFullyOpened (s : EditorState) (e : ExecKzgEntry) : Bool :=
  (List.range e.tableEntries.length).all fun z ↦
    s.bulletin.any fun a ↦
      match a.lit.atom with
      | .kzg p fIdx _ => p == e.id && fIdx == z
      | _ => false

/-- Render the `Commitments Chain` card on `Ledger` (single-blob KZG commitments with 1-click
`Open`). -/
def renderLedgerCommitmentsChain (s : EditorState) : String :=
  let tiles := s.kzgEntries.map fun e ↦
    blobTile "blob-commitment" (if commitmentFullyOpened s e then "done" else "")
      "On this chain: the sealed commitment to the value. The pattern is drawn from its bytes."
      e.commitment.toBytes
  let ids := s.kzgEntries.map fun e ↦ s!"entry-com-{e.id}"
  let rows := chainWithBlobs ids tiles <| (List.zipIdx s.kzgEntries).map fun (e, idx) ↦
    let pidJs := escapeJsSingle e.id
    let indices := List.range e.tableEntries.length
    let allOpened := indices.all fun z ↦
      s.bulletin.any (fun a ↦
        match a.lit.atom with
        | .kzg p fIdx _ => p == e.id && fIdx == z
        | _ => false)
    let rowCls := if allOpened then "chain-row resolved" else "chain-row"
    let comLines := mathLine s!"Com {escapeHtml e.commitment.shortLabel} · blinded KZG commitment"
    if e.tableEntries.length ≤ 1 then
      let actionHtml :=
        if allOpened then
          let val := evalPolyModQ e.proverCoeffs 0
          s!"<span class=\"chip chip-ok\">✓ Opened: {val}</span>"
        else
          s!"<button type=\"button\" class=\"btn btn-sky\" style=\"padding:4px 11px;font-size:12px;\" onclick=\"sendAction(\{kind:'openCommitment', polyId:'{pidJs}'})\">Open</button>"
      s!"<div class=\"{rowCls}\">
        <div style=\"display:flex;align-items:center;gap:9px;min-width:0;\">
          <span class=\"chain-idx mono\">#{idx + 1}</span>
          <div>
            <div class=\"entry-name tip-text\" data-tip=\"{escapeHtml commitmentTip}\">{escapeHtml e.displayName}</div>
            {comLines}
          </div>
        </div>
        {actionHtml}
      </div>"
    else
      let openAllBtn :=
        if allOpened then
          "<span class=\"pill pill-true\" style=\"font-size:11px;\">✓ Opened</span>"
        else
          s!"<button type=\"button\" class=\"btn btn-sky\" style=\"padding:4px 9px;font-size:11.5px;\" onclick=\"sendAction(\{kind:'openCommitment', polyId:'{pidJs}'})\">Open</button>"
      let varRows := String.intercalate " " <| indices.map fun z ↦
        let opened := s.bulletin.any (fun a ↦
          match a.lit.atom with
          | .kzg p fIdx _ => p == e.id && fIdx == z
          | _ => false)
        if opened then
          let val := evalPolyModQ e.proverCoeffs z
          s!"<span class=\"chip chip-sm chip-ok\">[#{z}] = {val}</span>"
        else
          s!"<button type=\"button\" class=\"btn mono\" style=\"padding:2px 7px;font-size:11px;\" onclick=\"sendAction(\{kind:'openCommitment', polyId:'{pidJs}', z:{z}})\">[#{z}]: •••</button>"
      s!"<div class=\"{rowCls}\" style=\"flex-direction:column;align-items:stretch;gap:6px;\">
        <div style=\"display:flex;justify-content:space-between;align-items:center;gap:8px;\">
          <div style=\"display:flex;align-items:center;gap:9px;\">
            <span class=\"chain-idx mono\">#{idx + 1}</span>
            <div>
              <div class=\"entry-name tip-text\" data-tip=\"{escapeHtml commitmentTip}\">{escapeHtml e.displayName}</div>
              {comLines}
            </div>
          </div>
          {openAllBtn}
        </div>
        <div style=\"display:flex;gap:5px;flex-wrap:wrap;\">{varRows}</div>
      </div>"
  let newCommHtml :=
    renderNewCommitmentDrawer "ledger-newkzg-box" "ledger-newkzg" "submitLedgerNewCommitment()"
  s!"<div class=\"card\">
    <div class=\"card-head\">
      <div>
        <h2 class=\"chain-heading\">{chainGlyph}<span class=\"tip-text\" data-tip=\"Hidden values, posted sealed. Open shows a value to everyone.\">Commitments Chain</span></h2>
        {mathLine "Blinded KZG commitments <code>C = F(τ)·G</code>"}
      </div>
      <span class=\"pill pill-unknown\">{s.kzgEntries.length}</span>
    </div>
    <div class=\"card-body\" style=\"padding:14px 16px;\">
      <div class=\"chain-list\">
        {rows}
      </div>
      {newCommHtml}
    </div>
  </div>"

/-- Render the `Private Proofs Chain` card on `Ledger` (public points `Y = P(w)·G`; `Prove` takes
the code and publishes a zero-knowledge proof while keeping `w` hidden). -/
def renderLedgerZkConstraintsChain (s : EditorState) : String :=
  let tiles := s.zkConstraints.map fun t ↦
    blobTile "blob-zk" (blobStateOf s (.snark t.a2 t.a1 t.a0 t.sampleY))
      "On this chain: the lock made from the code, never the code. The pattern is drawn from the lock."
      (zkBlobData t)
  let ids := s.zkConstraints.map fun t ↦ s!"entry-zk-{t.id}"
  let rows := chainWithBlobs ids tiles <| (List.zipIdx s.zkConstraints).map fun (t, idx) ↦
    let posLit : SignedLit := { atom := .snark t.a2 t.a1 t.a0 t.sampleY, expected := true }
    let isProven := s.bulletin.any (fun a ↦ a.lit == posLit)
    let rowCls := if isProven then "chain-row resolved" else "chain-row"
    let zidJs := escapeJsSingle t.id
    let phraseId := s!"ledger-zk-phrase-{idx}"
    -- A starter entry shows its public demo phrase as a hint; a user's phrase is never stored.
    let phraseHint := if t.demoSecret.isEmpty then "code" else s!"demo: {t.demoSecret}"
    let actionHtml :=
      if isProven then
        "<span class=\"chip chip-ok\">✓ Proven</span>"
      else
        s!"<div class=\"chain-actions\">
          <input aria-label=\"Code for {escapeHtml t.title}\" id=\"{phraseId}\" class=\"input-sm\" type=\"text\" autocomplete=\"off\" placeholder=\"{escapeHtml phraseHint}\" data-tip=\"The private code this entry was made from. A starter entry uses its demo code when this is left empty.\" style=\"width:150px;padding:4px 7px;font-size:12px;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ submitProve('{zidJs}', '{phraseId}'); }\"/>
          <button type=\"button\" class=\"btn btn-purple\" style=\"padding:4px 11px;font-size:12px;\" onclick=\"submitProve('{zidJs}', '{phraseId}')\">Prove</button>
        </div>"
    s!"<div class=\"{rowCls}\">
      <div style=\"display:flex;align-items:center;gap:9px;min-width:0;\">
        <span class=\"chain-idx mono\">#{idx + 1}</span>
        <div>
          <div class=\"entry-name tip-text\" data-tip=\"{escapeHtml privateCodeTip}\">{escapeHtml t.title}</div>
          {mathLine (zkMathText t.a2 t.a1 t.a0 t.sampleY)}
        </div>
      </div>
      {actionHtml}
    </div>"
  let newZkHtml :=
    renderNewZkConstraintDrawer "ledger-newzk-box" "ledger-newzk" "submitLedgerNewZkConstraint()"
  s!"<div class=\"card\">
    <div class=\"card-head\">
      <div>
        <h2 class=\"chain-heading\">{chainGlyph}<span class=\"tip-text\" data-tip=\"Locks made from private codes. Prove needs the code and never shows it.\">Private Proofs Chain</span></h2>
        {mathLine "Public points <code>Y = P(w)·G</code> · a NIZK is verified, <code>w</code> is never revealed"}
      </div>
      <span class=\"pill pill-unknown\">{s.zkConstraints.length}</span>
    </div>
    <div class=\"card-body\" style=\"padding:14px 16px;\">
      <div class=\"chain-list\">
        {rows}
      </div>
      {newZkHtml}
    </div>
  </div>"

/-- Render the `Public Proofs Chain` card on `Ledger` (public statements `R(x, w)`: `Reveal` or
`Solve` publishes `w` in plaintext so anyone can check `R(x, w)`). -/
def renderLedgerPubWitnessChain (s : EditorState) : String :=
  let tiles := s.pubWitnessEntries.map fun p ↦
    blobTile "blob-pw" (blobStateOf s (.pubWitness p.kind p.target))
      (if p.kind == PubPredKind.hashLock then
        "On this chain: the lock made from the code, not the code. The pattern is drawn from the lock."
       else "On this chain: the puzzle. The pattern is drawn from it.")
      (pwBlobData p)
  let ids := s.pubWitnessEntries.map fun p ↦ s!"entry-pw-{p.id}"
  let rows := chainWithBlobs ids tiles <| (List.zipIdx s.pubWitnessEntries).map fun (p, idx) ↦
    let atom : EventAtom := .pubWitness p.kind p.target
    let posLit : SignedLit := { atom := atom, expected := true }
    let negLit : SignedLit := { atom := atom, expected := false }
    let revOpt := s.revealedWitnesses.find? (fun (a, _) ↦ a == atom)
    let isProven := s.bulletin.any (fun a ↦ a.lit == posLit)
    let isRefuted := s.bulletin.any (fun a ↦ a.lit == negLit)
    let rowCls := if isProven then "chain-row resolved" else "chain-row"
    let pidJs := escapeJsSingle p.id
    let inputId := s!"ledger-pw-w-{idx}"
    let actionHtml :=
      match revOpt with
      | some (_, w) =>
          s!"<span class=\"chip chip-ok\">✓ {revealedLabel p.kind w}</span>"
      | none =>
          if isRefuted then
            "<span class=\"chip chip-err\">✗ Cannot be met</span>"
          else if p.kind == PubPredKind.hashLock then
            -- A claim code: only someone who knows it can reveal it. A starter entry shows its
            -- public demo code as a hint and uses it when the field is left empty.
            let codeHint := if p.demoSecret.isEmpty then "code" else s!"demo: {p.demoSecret}"
            s!"<div class=\"chain-actions\">
              <input aria-label=\"Code for {escapeHtml p.title}\" id=\"{inputId}\" class=\"input-sm\" type=\"text\" autocomplete=\"off\" placeholder=\"{escapeHtml codeHint}\" data-tip=\"The claim code that opens this lock\" style=\"width:150px;padding:4px 7px;font-size:12px;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ submitReveal('{pidJs}', '{inputId}'); }\"/>
              <button type=\"button\" class=\"btn btn-cyan\" style=\"padding:4px 10px;font-size:12px;\" onclick=\"submitReveal('{pidJs}', '{inputId}')\">Reveal</button>
            </div>"
          else
            -- An open puzzle: with no answer typed, the simulated solver computes one.
            s!"<div class=\"chain-actions\">
              <input aria-label=\"Answer for {escapeHtml p.title}\" id=\"{inputId}\" class=\"input-sm\" type=\"text\" autocomplete=\"off\" placeholder=\"answer (optional)\" data-tip=\"Type an answer to check it, or leave empty and let the studio solve the puzzle\" style=\"width:130px;padding:4px 7px;font-size:12px;\" onkeydown=\"if (event.key === 'Enter' &amp;&amp; !event.isComposing) \{ submitReveal('{pidJs}', '{inputId}'); }\"/>
              <button type=\"button\" class=\"btn btn-cyan\" style=\"padding:4px 10px;font-size:12px;\" onclick=\"submitReveal('{pidJs}', '{inputId}')\">Solve</button>
            </div>"
    s!"<div class=\"{rowCls}\">
      <div style=\"display:flex;align-items:center;gap:9px;min-width:0;\">
        <span class=\"chain-idx mono\">#{idx + 1}</span>
        <div>
          <div class=\"entry-name tip-text\" data-tip=\"{escapeHtml (publicWitnessTip p.kind)}\">{escapeHtml p.title}</div>
          {mathLine (pwMathText p.kind p.target)}
        </div>
      </div>
      {actionHtml}
    </div>"
  let newPwHtml :=
    renderNewPubWitnessDrawer "ledger-newpw-box" "ledger-newpw" "submitLedgerNewPubWitness()"
  s!"<div class=\"card\">
    <div class=\"card-head\">
      <div>
        <h2 class=\"chain-heading\">{chainGlyph}<span class=\"tip-text\" data-tip=\"Locks and puzzles. Reveal or Solve publishes the code or the answer.\">Public Proofs Chain</span></h2>
        {mathLine "Public statements <code>R(x, w)</code>, checked on the revealed <code>w</code>"}
      </div>
      <span class=\"pill pill-unknown\">{s.pubWitnessEntries.length}</span>
    </div>
    <div class=\"card-body\" style=\"padding:14px 16px;\">
      <div class=\"chain-list\">
        {rows}
      </div>
      {newPwHtml}
    </div>
  </div>"

/-- Render the `Signatures Chain` card on `Ledger`: one entry per signature that a secret asks for
(`signatureRequests`), with `Sign` and `Decline`. Signing is an event of its own, like opening a
commitment or proving, so it happens here and not on the secret that waits for it. -/
def renderLedgerSignaturesChain (s : EditorState) : String :=
  let requests := signatureRequests s
  let ids := requests.map fun (oid, tag) ↦ s!"entry-sig-{oid}-{tag}"
  let tiles := requests.map fun (oid, tag) ↦
    blobTile "blob-sig" (if (blobStateOf s (.sig oid tag)).isEmpty then "" else "done")
      "On this chain: the authority's signed statement about this secret, once it signs or declines. The pattern is drawn from the request."
      (sigBlobData oid tag)
  let rows := chainWithBlobs ids tiles <| (List.zipIdx requests).map fun ((oid, tag), idx) ↦
    let who := plainAuthorityOf s.oracles oid
    let secretName := ((s.ledger.find? (·.blob.blobId == tag)).map (·.secretName)).getD ""
    let forWhat := if secretName.isEmpty then s!"“{tag}”" else s!"for {secretName}"
    let state := blobStateOf s (.sig oid tag)
    let rowCls := if state == "done" then "chain-row resolved" else "chain-row"
    let oidJs := escapeHtml (escapeJsSingle oid)
    let tagJs := escapeHtml (escapeJsSingle tag)
    let keyLabel := ((s.oracles.find? (·.id == oid)).map (·.pubKey.shortLabel)).getD oid
    let actionHtml :=
      if state == "done" then
        "<span class=\"chip chip-ok\">✓ Signed</span>"
      else if state == "dead" then
        "<span class=\"chip chip-wait\">✗ Declined</span>"
      else
        s!"<div class=\"chain-actions\">
          <button type=\"button\" class=\"btn btn-primary\" style=\"padding:4px 11px;font-size:12px;\" onclick=\"sendAction(\{kind:'triggerSigNow', oracleId:'{oidJs}', tag:'{tagJs}', expected:true})\">Sign</button>
          <button type=\"button\" class=\"btn\" style=\"padding:4px 11px;font-size:12px;\" onclick=\"sendAction(\{kind:'triggerSigNow', oracleId:'{oidJs}', tag:'{tagJs}', expected:false})\">Decline</button>
        </div>"
    s!"<div class=\"{rowCls}\">
      <div style=\"display:flex;align-items:center;gap:9px;min-width:0;\">
        <span class=\"chain-idx mono\">#{idx + 1}</span>
        <div>
          <div class=\"entry-name tip-text\" data-tip=\"{escapeHtml signatureTip}\">{escapeHtml who} <span class=\"entry-for\">{escapeHtml forWhat}</span></div>
          {mathLine s!"BLS signature under key {escapeHtml keyLabel}"}
        </div>
      </div>
      {actionHtml}
    </div>"
  let body :=
    if requests.isEmpty then "<div class=\"chain-empty\">No secret asks for a signature yet.</div>"
    else s!"<div class=\"chain-list\">{rows}</div>"
  s!"<div class=\"card\">
    <div class=\"card-head\">
      <div>
        <h2 class=\"chain-heading\">{chainGlyph}<span class=\"tip-text\" data-tip=\"Signatures that secrets wait for. Each authority signs or declines here.\">Signatures Chain</span></h2>
        {mathLine "BLS signatures by the registered authorities, each bound to one secret"}
      </div>
      <span class=\"pill pill-unknown\">{requests.length}</span>
    </div>
    <div class=\"card-body\" style=\"padding:14px 16px;\">
      {body}
    </div>
  </div>"

/-- Render Panel 2: `Ledger`, the shared world. A bar with the clock and the latest activity, then
the secrets (each shows its policy on demand: the diagram, and what it waits for in words, with
links to the entries it depends on), then the four event chains: signatures, commitments, private proofs,
public proofs. Events happen on their own chains, never on a secret's row. Each list is drawn
beside its descriptions as a small chain of data tiles, one per entry. -/
def renderLedgerPage (s : EditorState) : String :=
  let validLits := s.bulletin.map ExecAttestation.lit
  -- The three latest activity lines; the full list is in the Details drawer.
  let activityHtml :=
    match s.worldLog.take 3 with
    | [] =>
        "<div class=\"world-ticker\">Nothing has happened yet.</div>"
    | latest :: older =>
        s!"<div class=\"world-ticker\">{escapeHtml latest}</div>" ++
          String.join (older.map fun ln ↦ s!"<div class=\"world-ticker older\">{escapeHtml ln}</div>")
  let stepBtn := fun (label : String) (steps : Nat) ↦
    s!"<button type=\"button\" class=\"btn btn-primary\" style=\"padding:7px 11px;font-size:12.5px;\" data-tip=\"Move the clock forward. Nothing else happens by itself.\" onclick=\"sendAction(\{kind:'stepWorld', steps:{steps}})\">{label}</button>"
  let clockPill :=
    if s.clockPaused then "<span class=\"pill pill-unknown mono\">Paused</span>"
    else ""
  let pauseBtn :=
    if s.clockPaused then
      "<button type=\"button\" class=\"btn btn-indigo\" style=\"padding:7px 11px;font-size:12.5px;\" aria-pressed=\"true\" data-tip=\"Resume the UTC clock.\" onclick=\"sendAction({kind:'toggleClockPause'})\">Resume</button>"
    else
      "<button type=\"button\" class=\"btn\" style=\"padding:7px 11px;font-size:12.5px;\" aria-pressed=\"false\" data-tip=\"Pause the UTC clock.\" onclick=\"sendAction({kind:'toggleClockPause'})\">Pause</button>"
  let timeBar :=
    s!"<div class=\"time-arrow-bar\">
      <div>
        <div style=\"display:flex;align-items:center;gap:8px;flex-wrap:wrap;\">
          <span class=\"pill pill-info\">Shared World</span>
          <span class=\"clock-readout mono\" id=\"world-clock\">{formatBeaconFriendly s.currentTime}</span>
          {clockPill}
        </div>
        {activityHtml}
      </div>
      <div style=\"display:flex;gap:7px;flex-wrap:wrap;align-items:center;\">
        {pauseBtn}
        {stepBtn "+1 min" 60}
        {stepBtn "+1 hour" 3600}
        {stepBtn "+1 day" 86400}
        {stepBtn "+1 week" 604800}
        <button type=\"button\" class=\"btn\" data-tip=\"Put the clock back to the start and lock every secret again. Entries and secrets stay.\" onclick=\"sendAction(\{kind:'replayWorld'})\">Rewind</button>
        <button type=\"button\" class=\"btn\" data-tip=\"Start over: fresh commitments, starter entries only, no secrets.\" onclick=\"sendAction(\{kind:'resetWorld'})\">New world</button>
      </div>
    </div>"
  let unlockedCount := (s.ledger.filter (fun e ↦ e.unlockedProof?.isSome)).length
  let secretsBody :=
    if s.ledger.isEmpty then
      s!"<div style=\"text-align:center;padding:20px 16px;\">
        <div style=\"font-size:14px;font-weight:700;color:#334155;\">No secrets yet</div>
        <div style=\"margin-top:12px;display:inline-flex;gap:9px;flex-wrap:wrap;\">
          <button type=\"button\" class=\"btn btn-primary\" onclick=\"sendAction(\{kind:'setTab', tab:1})\">+ Lock Secret</button>
          <button type=\"button\" class=\"btn btn-indigo\" onclick=\"sendAction(\{kind:'seedDemo'})\">Seed 4 Sample Secrets</button>
        </div>
      </div>"
    else
      let rowsAndTiles := (List.zipIdx s.ledger).map fun (entry, idx) ↦
        let polEval := entry.blob.policy.eval3 (envOf validLits)
        let isUnlocked := entry.unlockedProof?.isSome
        -- Lost for good: the policy is refuted, or a condition it needs was settled the wrong way
        -- (a waiting period whose trigger can no longer happen is never attested as failed).
        let cannotOpen :=
          !isUnlocked &&
            (polEval == TriVal.false ||
              !policyCanStillOpen validLits s.inclusionLog s.currentTime entry.blob.policy)
        let isExpanded := s.expandedBlobIds.contains entry.blob.blobId
        let bidJs := escapeJsSingle entry.blob.blobId
        -- Numbers follow the order of locking and never shift (the list shows the newest first).
        let num := s.ledger.length - idx
        -- What the secret waits for, in words. Each name links to its entry on a chain; the
        -- events themselves happen there, never on the secret's row.
        let sentence := policySentenceHtml s entry.blob.policy
        -- The sentence sits in the policy panel, under the diagram it puts into words.
        let sentenceLine :=
          if isUnlocked then s!"<b>Opened when</b> {sentence}."
          else if cannotOpen then s!"It needed: {sentence}. That can no longer happen."
          else s!"<b>Opens when</b> {sentence}."
        -- Icon and text follow the same fact (`unlockedProof?`), so they cannot disagree.
        let (cardCls, symCls, symChar, symTitle) :=
          if isUnlocked then
            ("chain-secret-item unlocked", "status-symbol-sm sym-true", "✓", "Unlocked")
          else if cannotOpen then
            ("chain-secret-item refuted", "status-symbol-sm sym-false", "✗", "Cannot open")
          else
            ("chain-secret-item", "status-symbol-sm sym-unknown", "◌", "Locked")
        let shortCom := shortHex (bytesToHex entry.blob.commitment) 6
        let revInline :=
          let revs := distinctSignedLits entry.blob.policy.toNNF.leafLiterals |>.filterMap fun l ↦
            match s.revealedWitnesses.find? (fun (a, _) ↦ a == l.atom) with
            | some (.pubWitness k _, w) =>
                let verb := if k == .hashLock then "revealed" else "solved"
                some s!"{verb} {revealedText k w}"
            | _ => none
          String.intercalate ", " revs
        -- The commitment and the unlock time are exact data for the math view.
        let unlockInfo :=
          match entry.unlockedAt? with
          | some t => s!" · unlocked {formatBeaconFriendly t}"
          | none => ""
        let comMath := mathInline s!"Com 0x{shortCom}{unlockInfo}"
        let secretZone :=
          match entry.unlockedProof? with
          | some proof =>
              let plain := String.fromUTF8? proof.secret |>.getD ("0x" ++ bytesToHex proof.secret)
              let revChip :=
                if revInline.isEmpty then ""
                else
                  s!"<span class=\"pill pill-true\" style=\"font-size:11px;\">{escapeHtml revInline}</span>"
              s!"<div class=\"unlocked-secret-inline mono\">
                <span>Unlocked: {escapeHtml plain}</span>
                {revChip}
              </div>
              {comMath}"
          | none =>
              if cannotOpen then
                s!"<span style=\"font-size:12.5px;color:#991b1b;font-weight:700;\">Cannot open</span>
                {comMath}"
              else
                s!"<span style=\"font-size:12.5px;color:#64748b;font-weight:600;\">Locked</span>
                {comMath}"
        let polBtnCls := if isExpanded then "policy-toggle-btn open" else "policy-toggle-btn"
        let caret := if isExpanded then "▾" else "▸"
        let polBtn :=
          s!"<button type=\"button\" class=\"{polBtnCls}\" onclick=\"sendAction(\{kind:'toggleLedgerPolicy', blobId:'{bidJs}'})\" data-tip=\"Show or hide the policy: what this secret waits for\">{caret} Policy: {escapeHtml entry.policyName}</button>"
        let treeDrawer :=
          if !isExpanded then ""
          else
            s!"<div class=\"ledger-tree-panel\">
              <div style=\"display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;\">
                <span style=\"font-size:11.5px;font-weight:700;color:#4338ca;text-transform:uppercase;\">Policy Tree · {escapeHtml entry.policyName}</span>
                <button type=\"button\" class=\"link-btn\" onclick=\"sendAction(\{kind:'toggleLedgerPolicy', blobId:'{bidJs}'})\">Close</button>
              </div>
              {renderEvaluatedPolicyTreeSvg s.oracles s.kzgEntries s.zkConstraints s.pubWitnessEntries s.bulletin s.revealedWitnesses entry.blob.policy}
              <div class=\"secret-sentence\">{sentenceLine}</div>
            </div>"
        let tile :=
          blobTile "blob-secret" (if isUnlocked then "done" else if cannotOpen then "dead" else "")
            "On this chain: the locked box, which is the encrypted secret and its policy. The pattern is drawn from the box's commitment to the secret."
            entry.blob.commitment
        let rowHtml :=
          s!"<div class=\"{cardCls}\">
          <div class=\"chain-secret-head\">
            <div style=\"display:flex;align-items:center;gap:10px;flex-wrap:wrap;min-width:0;\">
              <div class=\"{symCls}\" role=\"img\" aria-label=\"{symTitle}\" data-tip=\"{symTitle}\">{symChar}</div>
              <span class=\"chain-idx mono\">#{num}</span>
              <span style=\"font-size:14px;font-weight:800;color:#0f172a;\">{escapeHtml entry.secretName}</span>
              {polBtn}
            </div>
            {secretZone}
          </div>
          {treeDrawer}
        </div>"
        (rowHtml, tile)
      let rowsHtml :=
        chainWithBlobs (s.ledger.map fun e ↦ s!"entry-secret-{e.blob.blobId}")
          (rowsAndTiles.map Prod.snd) (rowsAndTiles.map Prod.fst)
      s!"<div class=\"chain-list\">{rowsHtml}</div>"
  let secretsChainCard :=
    s!"<div class=\"card\">
      <div class=\"card-head\">
        <div>
          <h2 class=\"chain-heading\">{chainGlyph}<span class=\"tip-text\" data-tip=\"Secrets posted as locked boxes. Each opens by itself once its conditions are met.\">Secrets Chain</span></h2>
          {mathLine "Threshold and witness encryption over each secret's policy tree"}
        </div>
        <div style=\"display:flex;gap:8px;align-items:center;\">
          <span class=\"pill pill-unknown\">{unlockedCount} of {s.ledger.length} unlocked</span>
          <button type=\"button\" class=\"btn btn-primary\" style=\"padding:5px 11px;font-size:12px;\" onclick=\"sendAction(\{kind:'setTab', tab:1})\">+ Lock Secret</button>
        </div>
      </div>
      <div class=\"card-body\" style=\"padding:14px 16px;\">
        {secretsBody}
      </div>
    </div>"
  s!"{timeBar}
  {secretsChainCard}
  <div class=\"chains-grid\">
    {renderLedgerSignaturesChain s}
    {renderLedgerCommitmentsChain s}
    {renderLedgerZkConstraintsChain s}
    {renderLedgerPubWitnessChain s}
  </div>"

/-- On-demand `Details` drawer, in four blocks: how each condition works, what is machine-checked,
recent activity, and "under the hood" (the exact statement and key behind every entry). -/
def renderDetailsDrawer (s : EditorState) : String :=
  let cell := "padding:3px 12px 3px 0;vertical-align:top;"
  let wide := cell ++ "overflow-wrap:anywhere;"
  let keyRows := String.intercalate "" <| s.oracles.map fun o ↦
    s!"<tr><td style=\"{cell}\">{escapeHtml o.displayName}</td><td class=\"mono\" style=\"{wide}\">{escapeHtml o.pubKey.shortLabel}</td></tr>"
  let commRows := String.intercalate "" <| s.kzgEntries.map fun e ↦
    s!"<tr><td style=\"{cell}\">{escapeHtml e.displayName}</td><td class=\"mono\" style=\"{wide}\">Com {escapeHtml e.commitment.shortLabel} · {e.tableEntries.length} value(s), blinded</td></tr>"
  let zkRows := String.intercalate "" <| s.zkConstraints.map fun t ↦
    s!"<tr><td style=\"{cell}\">{escapeHtml t.title}</td><td class=\"mono\" style=\"{wide}\">{zkMathText t.a2 t.a1 t.a0 t.sampleY true}</td></tr>"
  let pwRows := String.intercalate "" <| s.pubWitnessEntries.map fun p ↦
    s!"<tr><td style=\"{cell}\">{escapeHtml p.title}</td><td class=\"mono\" style=\"{wide}\">{pwMathText p.kind p.target}</td></tr>"
  let logLines :=
    if s.worldLog.isEmpty then "<div style=\"color:#64748b;\">Nothing has happened yet.</div>"
    else
      String.intercalate "" <| s.worldLog.map fun ln ↦
        s!"<div style=\"padding:2px 0;font-size:11.5px;\">{escapeHtml ln}</div>"
  let head := "font-size:12.5px;"
  let sub := "font-weight:700;color:#334155;margin-bottom:3px;"
  s!"<details class=\"tech-drawer\" id=\"details-drawer\">
    <summary>
      <span>Details · Cryptography &amp; Lean 4 Verification</span>
      <span class=\"pill pill-unknown mono\">Show on demand</span>
    </summary>
    <div class=\"drawer-body\">
      <div>
        <strong style=\"{head}\">How each condition works</strong>
        <div style=\"display:flex;flex-direction:column;gap:5px;margin-top:7px;color:#334155;\">
          <div><b>Single Signature</b> — Boneh–Franklin BLS IBE share under registered authority <code>pkᵢ</code>, cryptographically bound to the secret's unique <code>blobId</code>.</div>
          <div><b>Elapsed Time (<code>Now + Δ</code>)</b> — Resolves at lock time to an oblivious <code>drand</code>/<code>tlock</code> UTC beacon timestamp <code>T = Now + Δ</code>.</div>
          <div><b>Relative Time (<code>AFTER +Δ (Event)</code>)</b> — Unlocks <code>+Δ</code> after an event is included on the Ledger (Timestamp Log receipt <code>τ(E, t₀)</code> + beacon <code>σ(t₁)</code> with <code>t₁ ≥ t₀ + Δ</code>).</div>
          <div><b>Commitment Match</b> — Blinded KZG commitments <code>C = F(τ)•G</code>: 1-pt opening for <code>C = v</code>, 2-pt Bézout opening for <code>C ≠ v</code> (0 signers).</div>
          <div><b>Private Proof</b> — Zero-knowledge proof that its holder knows a number <code>w</code> with <code>P(w)·G = Y</code>: <code>P</code> is the entry's quadratic, <code>G</code> the curve's base point, <code>Y</code> the entry's public point. <code>w</code> is never shown; it is made from the code and the entry's coefficients through SHA-256. Only a curve point computed from the code is published. Recovering the code means guessing it (guesses can be tested offline, so a short or common code is not protected) or solving a discrete logarithm on this demo's 512-bit pairing curve, which gives roughly 80-bit security at best, below today's 128-bit standard. Exactly, the proof shows knowledge of <code>w</code> and <code>β</code> with <code>Y = P(w)·G + β·H</code>; nobody knows how <code>H</code> relates to <code>G</code>, so for a <code>Y</code> the studio computed, <code>β = 0</code> and <code>w</code> is the code's number or the other root of the same quadratic. Proving runs on this demo's server, which sees the code when it is typed, and its arithmetic is not constant-time. One proof opens every secret that names the entry.</div>
          <div><b>Public Proof</b> — The Public Proofs Chain holds relations <code>R(x, w)</code> by their public part <code>x</code>; publishing a witness <code>w</code> that satisfies one meets the condition. A claim code is locked by its full SHA-256 digest and is revealed as text; the open puzzles (factoring, proof of work) have small domains that anyone can search. A short or guessable code can be found by trying candidates against the public statement.</div>
          <div><b>The four chains</b> — the Ledger's public lists: secrets (as locked boxes), commitments, private-proof locks and public-witness locks. Each is an ordered list that only grows while a world lasts. This demo does not hash-link the entries.</div>
        </div>
      </div>
      <div>
        <strong style=\"{head}\">What is machine-checked</strong>
        <div style=\"display:flex;flex-direction:column;gap:5px;margin-top:7px;color:#334155;\">
          <div><b>Proved in Lean 4</b> (with <code>VCVio</code>), every proof complete: the policy logic and its normal form (<code>Policy/Proofs.lean</code>); secret sharing, correct and private (<code>SecretSharing/Correctness.lean</code>, <code>Privacy.lean</code>); the wire format (<code>Wire/Proofs.lean</code>); this studio's state updates and the meaning of its diagrams (<code>UI/Proofs.lean</code>); and the end-to-end disclosure and confidentiality theorems (<code>EndToEnd.lean</code>), which depend only on Lean's three standard axioms.</div>
          <div><b>What those theorems are about</b>: an abstract model of the cryptography (<code>Crypto/</code>): a pairing, a commitment scheme and an encryption scheme taken as parameters.</div>
          <div><b>Not proved</b>: that the cryptography this page actually runs (pairings, KZG, the zero-knowledge proof and SHA-256 in <code>Exec/</code>) matches that model. One exception: its random scalar sampler is proved unbiased. The rest is exercised by the test suite, not verified.</div>
        </div>
        <strong style=\"{head}display:block;margin-top:14px;\">Recent activity</strong>
        <div style=\"margin-top:6px;padding:8px 10px;background:#f8fafc;border:1px solid #e2e8f0;border-radius:8px;max-height:140px;overflow-y:auto;\">
          {logLines}
        </div>
      </div>
      <div style=\"grid-column:1 / -1;\">
        <strong style=\"{head}\">Under the hood</strong>
        <div style=\"color:#475569;margin-top:3px;\">The exact statement or key behind every entry. Arithmetic is modulo the prime <code>q = 2^255 + 95</code>.</div>
        <div style=\"display:grid;grid-template-columns:repeat(auto-fit,minmax(320px,1fr));gap:16px;margin-top:10px;font-size:11.5px;\">
          <div><div style=\"{sub}\">Private proofs</div><table>{zkRows}</table></div>
          <div><div style=\"{sub}\">Public proofs</div><table>{pwRows}</table></div>
          <div><div style=\"{sub}\">Commitments</div><div class=\"mono\" style=\"color:#0369a1;margin-bottom:3px;\">SRS₂ = {escapeHtml s.kzgParams.srsG2.shortLabel}</div><table>{commRows}</table></div>
          <div><div style=\"{sub}\">Authorities and verifiers (public keys)</div><table>{keyRows}</table></div>
        </div>
      </div>
    </div>
  </details>"

/-- Inline SVG of the ConDiS wordmark shown in the top bar: bold letters over thin
construction lines. Letters take `currentColor`, the construction lines `--text-2`, and the
checkmark over the `i` the stylesheet's `--ok` green. A thin `∃` sits inside the `C` and a
thin `∀` inside the `O`. -/
def brandLogoSvg : String := r#"<svg class="brand-logo" viewBox="-32 -26 359.4 112" role="img" aria-label="ConDiS" fill="none" stroke="currentColor" stroke-width="5.5" stroke-linecap="round" stroke-linejoin="round">
        <g stroke-width="2.4" stroke-linecap="butt" style="stroke:var(--text-2)">
          <path d="M-30 0H325.4M-30 60H325.4M61.2 -24V84M124.4 -24V84M163.4 -24V84M195.4 -24V84M242.4 -24V0M242.4 60V84"/>
          <circle cx="30" cy="30" r="30"/>
          <circle cx="92.4" cy="30" r="30"/>
          <circle cx="195.4" cy="30" r="30"/>
          <circle cx="282.4" cy="15" r="15"/>
          <circle cx="272.4" cy="45" r="15"/>
        </g>
        <path d="M30 0A30 30 0 0 0 30 60"/>
        <circle cx="92.4" cy="30" r="24"/>
        <path d="M127.9 54V6L159.9 54V6"/>
        <path d="M195.4 0V60A30 30 0 0 0 195.4 0"/>
        <path d="M242.4 27V60"/>
        <path d="M282.4 0A15 15 0 0 0 273.4 27L281.4 33A15 15 0 0 1 272.4 60"/>
        <path stroke-width="4.4" style="stroke:var(--ok)" d="M235.9 13L240.4 17.5L248.9 7.5"/>
        <g stroke-width="2.6" stroke-linecap="butt" stroke-linejoin="miter">
          <path d="M23 18H38V42H23M23 30H38"/>
          <path d="M81.4 20L92.4 42L103.4 20M85.9 29H98.9"/>
        </g>
      </svg>"#

/-- Render the inner `#studio-root` HTML for `s : EditorState`. -/
def renderStudioInner (s : EditorState) : String :=
  let tab1Cls := if s.activeTab == 1 then "nav-tab active" else "nav-tab"
  let tab2Cls := if s.activeTab != 1 then "nav-tab active" else "nav-tab"
  let tab1Cur := if s.activeTab == 1 then " aria-current=\"page\"" else ""
  let tab2Cur := if s.activeTab != 1 then " aria-current=\"page\"" else ""
  let unlockedCount := (s.ledger.filter (fun e ↦ e.unlockedProof?.isSome)).length
  let ledgerBadge :=
    if s.ledger.isEmpty then "0"
    else s!"{unlockedCount}/{s.ledger.length}"
  let pageBody :=
    if s.activeTab == 1 then renderLockSecretPage s
    else renderLedgerPage s
  let noticeHtml :=
    if s.notice.isEmpty then ""
    else
      let cls := if s.noticeIsError then "notice notice-error" else "notice notice-info"
      s!"<div id=\"notice\" class=\"{cls}\" role=\"status\">{escapeHtml s.notice}</div>"
  -- The browser keeps typed-but-unsent text and open drawers across a redraw only while this
  -- context (page, policy, mode) is unchanged.
  let uiCtx := s!"{s.activeTab}:{s.activePolicyId}:{if s.structureMode then "edit" else "view"}"
  let clockRun := if !s.clockPaused then "true" else "false"
  s!"<div class=\"topbar\">
    <div class=\"brand-block\">
      {brandLogoSvg}
    </div>
    <div class=\"nav-tabs\">
      <button type=\"button\" class=\"{tab1Cls}\"{tab1Cur} onclick=\"sendAction(\{kind:'setTab', tab:1})\">Lock Secret</button>
      <button type=\"button\" class=\"{tab2Cls}\"{tab2Cur} onclick=\"sendAction(\{kind:'setTab', tab:2})\">
        Ledger <span class=\"tab-count mono\">{ledgerBadge}</span>
      </button>
    </div>
    <button id=\"math-toggle\" class=\"math-toggle\" type=\"button\" aria-pressed=\"false\" onclick=\"toggleMath()\" data-tip=\"Show or hide the exact formulas and hex tags under each row\">Show math</button>
  </div>
  <span id=\"ui-ctx\" data-ctx=\"{escapeHtml uiCtx}\" data-clock-run=\"{clockRun}\" hidden></span>
  {noticeHtml}

  {pageBody}

  {renderDetailsDrawer s}"

/-- Render the full standalone HTML5 document served at `GET /` and `GET /studio`. -/
def renderFullStudioPage (s : EditorState) : String :=
  s!"<!DOCTYPE html>
<html lang=\"en\">
<head>
  <meta charset=\"UTF-8\"/>
  <meta name=\"viewport\" content=\"width=device-width, initial-scale=1.0\"/>
  <title>ConDiS</title>
  <link rel=\"preconnect\" href=\"https://fonts.googleapis.com\"/>
  <link href=\"https://fonts.googleapis.com/css2?family=Inter:wght@400;500;600;700;800&family=JetBrains+Mono:wght@400;500;600;700&display=swap\" rel=\"stylesheet\"/>
  <style>{studioCss}</style>
</head>
<body>
  <div id=\"studio-root\" class=\"studio-shell\">
    {renderStudioInner s}
  </div>
  <script>{studioClientJs}</script>
</body>
</html>"

end VeriDisclose.UI
