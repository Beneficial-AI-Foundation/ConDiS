/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

/-!
# Visual Policy Studio, Public Record Tables & Live Ledger Stylesheet and Browser Shim

Provides clean styling for:
- Left-grouped top bar (`Policies`, `Lock Secret`, `Ledger`);
- `Policy List` separated into `Atomic` and `Composed` sections;
- Class-first condition inspector + data-table `Record Match` browser;
- `Ledger` cards with named secrets, clickable policy buttons, and expandable live evaluated
  Policy Trees placing event pills directly onto the circuit leaves.
-/

@[expose] public section

namespace ConDiS.UI

/-- Complete CSS stylesheet for `ConDiS`. -/
def studioCss : String := r#"
:root {
  --bg: #f4f6fa;
  --surface: #ffffff;
  --surface-alt: #f8fafc;
  --border: #e2e8f0;
  --border-strong: #cbd5e1;
  --text: #0f172a;
  --text-2: #475569;
  --muted: #64748b;
  --accent: #0f766e;
  --accent-hover: #0d9488;
  --indigo: #4338ca;
  --indigo-soft: #eef2ff;
  --purple: #6542ad;
  --purple-soft: #ede9fa;
  --cyan: #0e7490;
  --cyan-soft: #cffafe;
  --sky: #0369a1;
  --sky-soft: #e0f2fe;
  --teal-soft: #ccfbf1;
  /* One green and one red, each with fixed roles: strong, text on soft, soft fill, faint fill,
     outline. */
  --ok: #059669;
  --ok-ink: #065f46;
  --ok-soft: #dcfce7;
  --ok-faint: #f0fdf4;
  --ok-line: #34d399;
  --err: #dc2626;
  --err-ink: #991b1b;
  --err-soft: #fee2e2;
  --err-faint: #fffafa;
  --err-line: #fca5a5;
  --radius: 14px;
  --radius-sm: 9px;
}
* { box-sizing: border-box; margin: 0; padding: 0; }
body {
  font-family: 'Inter', -apple-system, BlinkMacSystemFont, sans-serif;
  background: var(--bg);
  color: var(--text);
  font-size: 14px;
  line-height: 1.5;
  -webkit-font-smoothing: antialiased;
}
code, .mono {
  font-family: 'JetBrains Mono', ui-monospace, SFMono-Regular, monospace;
}
.studio-shell {
  max-width: 1360px;
  margin: 0 auto;
  padding: 20px 26px 56px;
}
.topbar {
  display: flex;
  align-items: center;
  justify-content: flex-start;
  gap: 22px;
  flex-wrap: wrap;
  margin-bottom: 18px;
}
.brand-block { display: flex; align-items: center; gap: 11px; }
.brand-logo { display: block; height: 48px; width: auto; margin: -4px 0; color: var(--text); }

.nav-tabs {
  display: inline-flex;
  background: #e2e8f0;
  padding: 4px;
  border-radius: 11px;
  gap: 4px;
}
.nav-tab {
  border: none;
  background: transparent;
  color: var(--text-2);
  padding: 8px 16px;
  border-radius: 8px;
  font-size: 13px;
  font-weight: 700;
  cursor: pointer;
  display: inline-flex;
  align-items: center;
  gap: 7px;
  transition: all 0.14s ease;
}
.nav-tab:hover { color: var(--text); }
.nav-tab.active {
  background: var(--surface);
  color: var(--text);
  box-shadow: 0 1px 4px rgba(15, 23, 42, 0.08);
}
.tab-count {
  background: #cbd5e1;
  color: #1e293b;
  font-size: 11px;
  padding: 1px 7px;
  border-radius: 999px;
}
.nav-tab.active .tab-count {
  background: var(--accent);
  color: #fff;
}
/* Right end of the top bar: the pink `Work in progress` capsule (the whole project is one),
   then the two reading switches, `Show math` and `Show proofs`. The second is a link to the
   manual, drawn like the first. */
.top-tools {
  margin-left: auto;
  display: inline-flex;
  align-items: center;
  gap: 8px;
}
.top-tools .math-toggle { margin-left: 0; line-height: 1.3; }
.wip-mark {
  margin-right: 4px;
  padding: 5px 12px;
  border: 1px solid #ead0d8;
  border-radius: 999px;
  background: #fbf4f6;
  color: #8f5568;
  font-size: 11px;
  font-weight: 700;
  letter-spacing: 0.06em;
  line-height: 1.3;
  text-transform: uppercase;
  white-space: nowrap;
  cursor: default;
}
a.math-toggle { display: inline-block; text-decoration: none; }

/* Layouts */
.policies-grid {
  display: grid;
  grid-template-columns: 300px minmax(0, 1fr);
  gap: 18px;
  align-items: start;
}
.card {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius);
  box-shadow: 0 2px 8px rgba(15, 23, 42, 0.03);
  overflow: hidden;
}
.card-head {
  padding: 13px 18px;
  border-bottom: 1px solid var(--border);
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
  flex-wrap: wrap;
}
.card-head h2 {
  font-size: 14.5px;
  font-weight: 700;
  letter-spacing: -0.2px;
}
.policy-head { align-items: flex-start; }
.policy-head-desc {
  flex: 1 1 0;
  min-width: 0;
  font-size: 12.5px;
  line-height: 1.45;
  color: var(--text-2);
  padding-top: 2px;
}
.card-body { padding: 18px; }

/* Policy List (Atomic vs Composed) */
.dock-list {
  display: flex;
  flex-direction: column;
  gap: 5px;
  padding: 10px 12px 14px;
}
.dock-section-lbl {
  font-size: 11px;
  font-weight: 800;
  color: var(--muted);
  text-transform: uppercase;
  letter-spacing: 0.6px;
  padding: 4px 4px 2px;
}
.dock-divider {
  height: 1px;
  background: var(--border);
  margin: 7px 2px 5px;
}
/* `+ New` at the end of the Custom group. */
.dock-new {
  display: flex;
  gap: 6px;
  margin-top: 2px;
}
.dock-item {
  width: 100%;
  text-align: left;
  border: 1px solid var(--border);
  background: var(--surface-alt);
  border-radius: 9px;
  padding: 8px 12px;
  cursor: pointer;
  transition: all 0.12s ease;
}
.dock-item:hover { border-color: #94a3b8; background: #f1f5f9; }
.dock-item.active {
  border-color: var(--accent);
  background: #f0fdfa;
  box-shadow: 0 2px 6px rgba(15, 118, 110, 0.08);
}
/* The open policy's name, edited in place in the template list (Edit mode). */
.dock-item.editing,
.dock-item.editing:hover {
  cursor: text;
  padding: 4px 6px;
  border-color: var(--accent);
  background: #f0fdfa;
}
.dock-name-input {
  width: 100%;
  box-sizing: border-box;
  font: inherit;
  font-size: 13px;
  font-weight: 700;
  color: var(--text);
  background: #fff;
  border: 1px dashed var(--accent);
  border-radius: 6px;
  padding: 4px 6px;
}
.dock-item-title {
  font-size: 13px;
  font-weight: 700;
  color: var(--text);
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 6px;
}

/* Pills & Buttons */
.pill {
  display: inline-flex;
  align-items: center;
  gap: 4px;
  padding: 3px 9px;
  border-radius: 999px;
  font-size: 11.5px;
  font-weight: 700;
}
.pill-true { background: var(--ok-soft); color: var(--ok-ink); }
.pill-false { background: var(--err-soft); color: var(--err-ink); }
.pill-unknown { background: #f1f5f9; color: #475569; }
.pill-info { background: var(--indigo-soft); color: #3730a3; }
/* One pill per kind of condition. */
.pill-sig { background: var(--teal-soft); color: var(--accent); }
.pill-com { background: var(--sky-soft); color: var(--sky); }
.pill-code { background: var(--purple-soft); color: var(--purple); }
.pill-wit { background: var(--cyan-soft); color: var(--cyan); }
/* Status chips: done, failed, neutral. */
.chip {
  display: inline-flex;
  align-items: center;
  font-family: 'JetBrains Mono', ui-monospace, SFMono-Regular, monospace;
  font-size: 11.5px;
  font-weight: 700;
  padding: 3px 9px;
  border-radius: 6px;
}
.chip-sm { font-size: 11px; padding: 1px 6px; border-radius: 5px; }
.chip-ok { background: var(--ok-soft); color: var(--ok-ink); }
.chip-err { background: var(--err-soft); color: var(--err-ink); }
.chip-wait { background: #f1f5f9; color: var(--text-2); }

.btn {
  border: 1px solid var(--border-strong);
  background: #fff;
  color: var(--text);
  padding: 6px 12px;
  border-radius: 8px;
  font-size: 12.5px;
  font-weight: 600;
  cursor: pointer;
  transition: all 0.12s ease;
}
.btn:hover { background: #f1f5f9; border-color: #94a3b8; }
.btn-primary { background: var(--accent); color: #fff; border-color: var(--accent); }
.btn-primary:hover { background: var(--accent-hover); border-color: var(--accent-hover); }
.btn-indigo { background: var(--indigo); color: #fff; border-color: var(--indigo); }
.btn-indigo:hover { background: #3730a3; }
.btn-purple { background: var(--purple); color: #fff; border-color: var(--purple); }
.btn-purple:hover { background: #523690; }
.btn-cyan { background: var(--cyan); color: #fff; border-color: var(--cyan); }
.btn-cyan:hover { background: #155e75; }
.btn-sky { background: var(--sky); color: #fff; border-color: var(--sky); }
.btn-sky:hover { background: #075985; }
.btn-danger { color: var(--err); border-color: var(--err-line); background: var(--err-faint); }
.btn-danger:hover { background: var(--err-soft); }
.link-btn {
  background: none; border: none; color: var(--accent);
  font-weight: 600; font-size: 12.5px; cursor: pointer;
  text-decoration: underline;
}

/* Policy Button on Ledger */
.policy-toggle-btn {
  display: inline-flex;
  align-items: center;
  gap: 5px;
  border: 1px solid #c7d2fe;
  background: #eef2ff;
  color: #3730a3;
  padding: 3px 10px;
  border-radius: 999px;
  font-size: 11.5px;
  font-weight: 700;
  cursor: pointer;
  transition: all 0.12s ease;
}
.policy-toggle-btn:hover {
  background: #e0e7ff;
  border-color: #818cf8;
}
.policy-toggle-btn.open {
  background: #4338ca;
  border-color: #4338ca;
  color: #ffffff;
}

/* Class Selector Tabs & Public Data Entry Strip */
.class-bar {
  display: inline-flex;
  background: #e2e8f0;
  padding: 3px;
  border-radius: 9px;
  gap: 3px;
  flex-wrap: wrap;
}
.class-tab {
  border: none;
  background: transparent;
  color: var(--text-2);
  padding: 5px 11px;
  border-radius: 7px;
  font-size: 12px;
  font-weight: 700;
  cursor: pointer;
}
.class-tab:hover { color: var(--text); }
.class-tab.active-sig { background: var(--accent); color: #fff; }
.class-tab.active-time { background: var(--indigo); color: #fff; }
.class-tab.active-zk { background: var(--purple); color: #fff; }
.class-tab.active-pubw { background: var(--cyan); color: #fff; }
.class-tab.active-kzg { background: var(--sky); color: #fff; }
.row-label {
  font-size: 11px;
  font-weight: 700;
  color: var(--muted);
  text-transform: uppercase;
  letter-spacing: 0.3px;
  margin-right: 4px;
}
.inst-panel {
  padding: 15px 18px 18px;
  border-top: 1px solid var(--border);
  background: #ffffff;
}

.input-sm, .select-sm {
  border: 1px solid var(--border-strong);
  border-radius: 7px;
  padding: 6px 8px;
  font-size: 12.5px;
  font-family: inherit;
  background: #fff;
  color: var(--text);
}
.field-lbl {
  display: block;
  font-size: 12px;
  font-weight: 700;
  color: var(--text-2);
  margin-bottom: 5px;
}
.secret-input {
  width: 100%;
  font-family: 'Inter', sans-serif;
  font-size: 13.5px;
  padding: 9px 12px;
  border: 1.5px solid var(--border-strong);
  border-radius: 9px;
}
.secret-input.mono {
  font-family: 'JetBrains Mono', monospace;
}
.secret-input:focus { border-color: var(--accent); }
/* Keyboard focus is always visible, on every control. */
:focus-visible { outline: 2px solid var(--indigo); outline-offset: 2px; }

/* SVG Canvas & Editor Toolbar */
.svg-viewport {
  width: 100%;
  overflow-x: auto;
  background: radial-gradient(circle, #dbe2ec 1px, transparent 1px);
  background-size: 22px 22px;
  background-color: #fcfdff;
  padding: 16px 10px;
  text-align: center;
}
.svg-node { cursor: pointer; transition: filter 0.14s ease; }
.svg-node:hover { filter: brightness(0.97); }
.editor-toolbar {
  padding: 13px 18px;
  border-top: 1px solid var(--border);
  background: var(--surface-alt);
}
.toolbar-row {
  display: flex;
  align-items: center;
  gap: 7px;
  flex-wrap: wrap;
  margin-top: 9px;
}

/* Lock Secret Parameter Rows */
.param-list {
  display: flex;
  flex-direction: column;
  gap: 9px;
  margin-top: 12px;
}
.param-row {
  border: 1px solid var(--border);
  background: var(--surface-alt);
  border-radius: 10px;
  padding: 10px 13px;
}
.param-row-top {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
  flex-wrap: wrap;
}

/* Ledger & Time Arrow */
.time-arrow-bar {
  background: linear-gradient(135deg, #eef2ff 0%, #f0fdfa 100%);
  border: 1.5px solid #c7d2fe;
  border-radius: var(--radius);
  padding: 15px 20px;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 16px;
  flex-wrap: wrap;
  margin-bottom: 16px;
}
.clock-readout {
  font-size: 20px;
  font-weight: 800;
  color: #1e1b4b;
}
.world-ticker {
  font-size: 12.5px;
  color: #334155;
  margin-top: 2px;
}
.world-ticker.older {
  font-size: 11.5px;
  color: #64748b;
  margin-top: 1px;
}
.ledger-tree-panel {
  border-top: 1px solid var(--border);
  background: #fcfdff;
  padding: 12px 16px 16px;
}
.status-symbol {
  width: 40px; height: 40px;
  border-radius: 999px;
  display: flex; align-items: center; justify-content: center;
  font-size: 18px; font-weight: 800;
}
.sym-true { background: var(--ok-soft); color: var(--ok-ink); border: 1.5px solid var(--ok-line); }
.sym-false { background: var(--err-soft); color: var(--err-ink); border: 1.5px solid var(--err-line); }
.sym-unknown { background: #f1f5f9; color: #64748b; border: 1.5px solid #cbd5e1; }

/* Unified Lock Secret Inline Form & Multi-Chain World Ledger */
.lock-inline-form {
  display: grid;
  grid-template-columns: minmax(160px, 1fr) minmax(200px, 1.3fr) auto;
  gap: 12px;
  align-items: end;
}
.chains-grid {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(310px, 1fr));
  gap: 16px;
  margin-top: 16px;
  align-items: start;
}
/* In a narrow chain card the count stays beside the heading instead of wrapping under it. */
.chains-grid .card-head {
  flex-wrap: nowrap;
  align-items: flex-start;
}
.chains-grid .card-head > .pill {
  flex-shrink: 0;
}
.chain-list {
  display: flex;
  flex-direction: column;
  gap: 8px;
}
/* Each entry of a Ledger chain has its public data beside it as a small tile. The tiles sit on
   a rail of their own, joined by a line: a second, smaller chain next to the descriptions. */
.chain-item {
  display: grid;
  grid-template-columns: minmax(0, 1fr) 34px;
  column-gap: 8px;
  align-items: stretch;
}
.blob-caption {
  text-align: right;
  font-size: 11px;
  color: #64748b;
  margin-bottom: -3px;
}
.blob-rail {
  position: relative;
  display: flex;
  align-items: center;
  justify-content: center;
}
.blob-rail::before {
  content: '';
  position: absolute;
  left: 50%;
  top: -4px;
  bottom: -4px;
  width: 2px;
  margin-left: -1px;
  background: #cbd5e1;
}
.blob-rail.rail-first::before { top: 50%; }
.blob-rail.rail-last::before { bottom: 50%; }
.blob-tile {
  position: relative;
  display: flex;
  box-sizing: border-box;
  width: 30px;
  height: 30px;
  padding: 4px;
  background: #ffffff;
  border: 1.5px solid #cbd5e1;
  border-radius: 7px;
}
.blob-pic { width: 100%; height: 100%; fill: currentColor; shape-rendering: crispEdges; }
.blob-commitment { color: #0284c7; }
.blob-zk { color: var(--purple); }
.blob-pw { color: #0891b2; }
.blob-secret { color: #334155; }
.blob-sig { color: #0f766e; }
.blob-tile.blob-done { border-color: var(--ok-line); background: var(--ok-faint); }
.blob-tile.blob-dead { border-color: var(--err-line); background: var(--err-faint); }
.chain-heading { display: flex; align-items: center; gap: 7px; }
/* An entry's name; hovering it says in one phrase what kind of entry it is. */
.entry-name { font-size: 13px; font-weight: 700; color: #0f172a; width: fit-content; }
/* Hover explanations. Every element with a data-tip attribute shows its text in one bubble (see
   the script). Text that explains itself this way is marked with a dotted underline. */
.tip-text {
  text-decoration: underline dotted #94a3b8;
  text-decoration-thickness: 1.5px;
  text-underline-offset: 3px;
}
#condis-tip {
  position: fixed;
  z-index: 1000;
  left: 0;
  top: 0;
  max-width: 280px;
  padding: 7px 10px;
  border-radius: 8px;
  background: #1e1b4b;
  color: #ffffff;
  font-size: 12px;
  font-weight: 500;
  line-height: 1.4;
  box-shadow: 0 6px 18px rgba(15, 23, 42, 0.2);
  pointer-events: none;
  opacity: 0;
  visibility: hidden;
  transition: opacity 0.12s ease;
}
#condis-tip.on { opacity: 1; visibility: visible; }
#condis-tip::before {
  content: '';
  position: absolute;
  left: var(--tip-arrow, 50%);
  top: -4px;
  width: 9px;
  height: 9px;
  margin-left: -4.5px;
  background: inherit;
  transform: rotate(45deg);
}
#condis-tip.above::before { top: auto; bottom: -4px; }
.chain-glyph { width: 20px; height: 9px; flex: none; color: #64748b; }
.chain-row {
  padding: 10px 13px;
  border: 1px solid var(--border);
  border-radius: 10px;
  background: var(--surface-alt);
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
}
.chain-row.resolved {
  border-color: var(--ok-line);
  background: var(--ok-faint);
}
.chain-idx {
  font-size: 11px;
  font-weight: 700;
  color: var(--muted);
  background: #e2e8f0;
  padding: 2px 7px;
  border-radius: 6px;
}
.chain-secret-item {
  border: 1px solid var(--border);
  border-radius: 11px;
  background: var(--surface-alt);
  overflow: hidden;
}
.chain-secret-item.unlocked {
  border-color: var(--ok-line);
  background: var(--ok-faint);
}
.chain-secret-item.refuted {
  border-color: var(--err-line);
  background: var(--err-faint);
}
.chain-secret-head {
  padding: 11px 14px;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 12px;
  flex-wrap: wrap;
}
/* What a secret waits for, in words: the last line of its policy panel, under the diagram. */
.secret-sentence {
  font-size: 13px;
  line-height: 1.85;
  color: #334155;
  margin-top: 10px;
}
.secret-sentence b {
  color: #0f172a;
}
.chain-secret-item.refuted .secret-sentence {
  color: var(--err-ink);
}
/* Rich inline chain-entry chip inside a secret's sentence, mirroring the entry's tile on its chain. */
.blob-link {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  font: inherit;
  font-size: 12.5px;
  line-height: 1.25;
  padding: 2px 8px 2px 3px;
  margin: 1px 2px;
  border-radius: 7px;
  border: 1px solid #cbd5e1;
  background: #ffffff;
  color: #0f172a;
  vertical-align: -4px;
  transition: border-color 0.12s ease, background 0.12s ease;
}
button.blob-link { cursor: pointer; }
button.blob-link:hover { border-color: #6366f1; background: #eef2ff; }
.blob-link-tile {
  display: inline-flex;
  box-sizing: border-box;
  width: 19px;
  height: 19px;
  padding: 2px;
  border-radius: 5px;
  border: 1px solid #cbd5e1;
  background: #ffffff;
  flex-shrink: 0;
}
.blob-link-name {
  font-weight: 700;
  color: #0f172a;
}
.blob-link.blob-link-done {
  border-color: var(--ok-line);
  background: var(--ok-faint);
}
.blob-link.blob-link-done .blob-link-tile {
  border-color: var(--ok-line);
  background: #ffffff;
}
.blob-link.blob-link-dead {
  border-color: var(--err-line);
  background: var(--err-faint);
}
.blob-link.blob-link-dead .blob-link-tile {
  border-color: var(--err-line);
  background: #ffffff;
}
/* The entry a link points to flashes once it is in view. */
.entry-flash { animation: entry-flash 1.8s ease-out; border-radius: 11px; }
@keyframes entry-flash {
  0% { box-shadow: 0 0 0 3px #6366f1; }
  100% { box-shadow: 0 0 0 3px rgba(99, 102, 241, 0); }
}
.entry-for { font-weight: 500; color: #475569; }
.chain-empty { font-size: 12px; color: #64748b; padding: 2px 2px 4px; }
.status-symbol-sm {
  width: 28px;
  height: 28px;
  border-radius: 999px;
  display: inline-flex;
  align-items: center;
  justify-content: center;
  font-size: 13.5px;
  font-weight: 800;
  flex-shrink: 0;
}
.unlocked-secret-inline {
  display: inline-flex;
  align-items: center;
  gap: 8px;
  background: #ffffff;
  border: 1.5px solid var(--ok-line);
  color: var(--ok-ink);
  padding: 4px 10px;
  border-radius: 8px;
  font-weight: 700;
  font-size: 12.5px;
}

@media (max-width: 920px) {
  .policies-grid, .lock-inline-form, .chains-grid {
    grid-template-columns: minmax(0, 1fr);
  }
}

/* One-line notice under the top bar: a refused action or a short confirmation */
.notice {
  margin: 0 0 14px;
  padding: 9px 14px;
  border-radius: var(--radius-sm);
  border: 1px solid var(--border-strong);
  background: var(--surface);
  color: var(--text);
  font-size: 13px;
  font-weight: 600;
}
.notice-error { border-color: var(--err-line); background: var(--err-soft); color: var(--err-ink); }
.notice-info { border-color: var(--ok-line); background: var(--ok-soft); color: var(--ok-ink); }
.studio-shell[aria-busy] { cursor: progress; }

/* Ledger chain rows: the field and buttons of an entry wrap under its title when space is short */
.chain-row { flex-wrap: wrap; }
.chain-row > .mono { margin-left: auto; }
.chain-actions {
  display: flex;
  align-items: center;
  gap: 6px;
  flex-wrap: wrap;
  margin-left: auto;
}

/* Math view: exact formulas and hex tags. Hidden until the Show math switch in the
   top bar puts the math-on class on the page. */
.math { display: none; }
.math-on .math { display: revert; }
.math {
  font-family: 'JetBrains Mono', ui-monospace, SFMono-Regular, monospace;
  font-size: 11.5px;
  font-weight: 400;
  line-height: 1.45;
  color: #334155;
  overflow-wrap: anywhere;
  margin-top: 3px;
}
span.math { flex-basis: 100%; }
/* The mark in front of every math line is a turnstile: "this is the exact statement". It is
   drawn (an upright and a crossbar) rather than typed, so it keeps its weight in any font. */
.math::before {
  content: '';
  display: inline-block;
  width: 7px;
  height: 9px;
  margin-right: 6px;
  vertical-align: -1px;
  border-left: 1.6px solid var(--purple);
  background: linear-gradient(var(--purple), var(--purple)) left center / 100% 1.6px no-repeat;
}
.math code { font-size: inherit; }
/* A policy formula: each condition's word takes the colour of its kind (the colours of the
   diagram tags), and a part not chosen yet is a dashed slot that names its role. */
.math .fk { font-weight: 600; }
.math .fk-sig { color: var(--accent); }
.math .fk-time { color: var(--indigo); }
.math .fk-commit { color: var(--sky); }
.math .fk-priv { color: var(--purple); }
.math .fk-pub { color: var(--cyan); }
/* The "exactly when" sign between open(blob) and the condition. In the monospace font it is one
   narrow cell wide, so it is drawn in the text font, larger, with room on both sides. */
.math .fk-iff {
  font-family: 'Inter', system-ui, sans-serif;
  font-size: 17px;
  font-weight: 500;
  line-height: 0;
  margin: 0 5px;
  vertical-align: -1.5px;
  color: var(--text);
}
/* The keyhole mark that stands for the blob of the secret being locked. */
.fblob { display: inline-flex; vertical-align: -2px; color: var(--text); }
.fblob svg { width: 13px; height: 13px; fill: none; stroke: currentColor; stroke-width: 1.5; }
.fblob .fblob-key { fill: currentColor; stroke: none; }
.math .fslot {
  font-style: italic;
  padding: 0 4px;
  border: 1px dashed #94a3b8;
  border-radius: 4px;
  background: var(--surface-alt);
}
/* In the math view a statement comes in two parts: what is public, and what the witness is. */
.math-part { display: block; }
.math-part:first-of-type { display: inline; }
.math-part b { font-weight: 700; }
/* Proof strip on Lock Secret: the witness, a verb with an arrow, and the public value it is checked
   against. A dashed chip with an open eye is a witness that gets published; a filled chip with a
   struck-out eye is one that stays hidden. The strip is the same in the plain and the math view. */
.pf-strip {
  display: flex;
  align-items: center;
  gap: 8px;
  flex-wrap: wrap;
  flex-basis: 100%;
  margin-top: 9px;
}
.pf-chip {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  padding: 4px 9px;
  border-radius: 8px;
  font-size: 12px;
  font-weight: 600;
  line-height: 1.4;
}
.pf-shown { border: 1.5px dashed var(--cyan); color: var(--cyan); background: var(--surface); }
.pf-hidden { border: 1.5px solid var(--purple); color: var(--purple); background: var(--purple-soft); }
.pf-pub { border: 1px solid #94a3b8; color: var(--text); background: var(--surface); }
.pf-slot {
  border: 1px dashed #94a3b8;
  color: var(--muted);
  background: var(--surface-alt);
  font-style: italic;
  font-weight: 400;
}
.pf-ico, .pf-arr {
  flex: none;
  fill: none;
  stroke: currentColor;
  stroke-linecap: round;
  stroke-linejoin: round;
}
.pf-ico { width: 15px; height: 15px; stroke-width: 1.5; }
.pf-arr { width: 22px; height: 10px; stroke-width: 1.4; }
.pf-rel {
  display: inline-flex;
  align-items: center;
  gap: 5px;
  font-size: 11.5px;
  font-weight: 600;
  color: var(--muted);
}
/* The exact statement, which the math view adds under a strip. */
.pf-strip + .math { flex-basis: 100%; margin-top: 6px; }
/* The chain a condition draws on sits inside the condition's box: its name follows the strip's
   arrow on the same line and its entries come below, drawn as on the Ledger. It is the picker: clicking an entry makes the
   condition use it. A long chain shows only the entry in use (or its latest few); a link at the
   foot shows the rest. */
.pf-has-chain { max-width: 560px; }
.pf-ctl { flex: 1 1 100%; display: flex; }
.pf-chain { display: contents; }
.pf-chain .chain-list { gap: 6px; flex: 1 1 100%; min-width: 0; }
.pf-chain .pick-foot { flex: 1 1 100%; margin-top: 0; }
.pick-head { display: flex; align-items: center; gap: 7px; flex: 1 1 auto; min-width: 0; }
.pick-head .blob-caption { margin-left: auto; margin-bottom: 0; }
.pick-title { font-size: 12px; font-weight: 700; color: var(--text-2); }
.chain-pick {
  width: 100%;
  padding: 6px 10px;
  font: inherit;
  text-align: left;
  cursor: pointer;
  background: var(--surface);
}
.chain-pick:hover { border-color: #94a3b8; }
/* An entry that cannot be picked here (an authority already used in the same group). */
.chain-pick.blocked { cursor: not-allowed; background: var(--surface-alt); }
.chain-pick.blocked:hover { border-color: var(--border-strong); }
.chain-pick.blocked .pick-name { opacity: 0.5; }
.pick-blocked { flex: none; font-size: 11px; font-style: italic; color: var(--muted); }
.pick-name { display: inline-flex; align-items: center; gap: 7px; min-width: 0; }
.pick-used { flex: none; font-size: 11px; font-weight: 700; }
.pick-sig .chain-pick.chosen { border-color: var(--accent); background: var(--teal-soft); }
.pick-com .chain-pick.chosen { border-color: var(--sky); background: var(--sky-soft); }
.pick-zk .chain-pick.chosen { border-color: var(--purple); background: var(--purple-soft); }
.pick-pw .chain-pick.chosen { border-color: var(--cyan); background: var(--cyan-soft); }
.pick-sig .pick-used { color: var(--accent); }
.pick-com .pick-used { color: var(--sky); }
.pick-zk .pick-used { color: var(--purple); }
.pick-pw .pick-used { color: var(--cyan); }
.pick-all > summary { display: none; }
.pick-all[open] + .pick-solo { display: none; }
.pick-all:not([open]) + .chain-item .blob-rail::before { top: 50%; }
.pick-foot { display: flex; flex-wrap: wrap; gap: 4px 16px; margin-top: 6px; }
.pick-more .when-open { display: none; }
.pf-chain:has(.pick-all[open]) .pick-more .when-open { display: inline; }
.pf-chain:has(.pick-all[open]) .pick-more .when-closed { display: none; }
.pick-empty { font-size: 12px; font-style: italic; color: var(--muted); }
/* The form for a new entry opens under the row, from the link at the foot of the chain. The
   form's own heading shows only while it is open. */
.pf-newbox > details:not([open]) { margin: 0 !important; }
.pf-newbox > details:not([open]) > summary { display: none; }
.pf-form {
  margin-top: 7px;
  padding: 9px 11px;
  border: 1px solid var(--border-strong);
  border-radius: 8px;
  background: var(--surface);
}
.pf-form-pub { border-color: #67e8f9; background: #ecfeff; }
.pf-form-priv { border-color: #c4b5ea; background: #f7f5fd; }
.pf-form-sig { border-color: #99f6e4; background: #f0fdfa; }
.pf-form-com { border-color: #bae6fd; background: #f0f9ff; }
/* A signature and a commitment take their own kind's colour on the witness chip. */
.pf-sig.pf-shown { border-color: var(--accent); color: var(--accent); }
.pf-com.pf-shown { border-color: var(--sky); color: var(--sky); }
.pf-sig.pf-hidden { border-color: var(--accent); color: var(--accent); background: var(--teal-soft); }
.pf-com.pf-hidden { border-color: var(--sky); color: var(--sky); background: var(--sky-soft); }
.pf-form-name { display: flex; align-items: center; gap: 8px; }
.pf-lbl { font-weight: 600; color: var(--text-2); }
/* A row whose condition sits under a NOT in the diagram. */
.pill-not { background: var(--purple); color: #ffffff; }
.math-toggle {
  margin-left: auto;
  border: 1px solid var(--border-strong);
  background: var(--surface);
  color: var(--text-2);
  border-radius: 999px;
  padding: 6px 14px;
  font-family: inherit;
  font-size: 12.5px;
  font-weight: 600;
  cursor: pointer;
}
.math-toggle:hover { border-color: var(--indigo); color: var(--indigo); }
.math-toggle[aria-pressed='true'] {
  background: var(--indigo-soft);
  border-color: var(--indigo);
  color: var(--indigo);
}
"#

/-- Client-side event forwarder talking to `/api/ui/action`. Every action redraws the whole page from
the server's answer; the code below keeps what the server does not know about across that redraw:
text typed but not yet sent, open drawers and keyboard focus. Actions run one at a time, in order,
and a redraw waits until the mouse button is up, so a click that follows a field edit still lands.
This is a raw string: it must not contain a double quote directly followed by a hash sign. -/
def studioClientJs : String := r#"
// Draft fields that survive everything until they are submitted, even a change of page.
const CONDIS_KEEP = { 'secret-name-input': true, 'secret-input': true };
// Typed-but-unsent text by input id: { ctx, value }.
const condisDrafts = {};
// Actions run one after the other, in the order they were triggered.
let condisQueue = Promise.resolve();
let condisInFlight = false;
let condisLastServerHtml = document.getElementById('studio-root')?.innerHTML || '';
// A redraw waits while a mouse button or finger is down.
let condisPointerDown = false;
let condisPointerWaiters = [];

function condisStripClock(s) {
  return s.trim().replace(/(id="world-clock">)[^<]*/, '$1');
}

function condisCtx() {
  const el = document.getElementById('ui-ctx');
  return el ? (el.dataset.ctx || '') : '';
}

// A draft input is read only when its form is submitted (it has no `onchange` of its own).
function condisIsDraft(el) {
  if (!el || !el.id || el.hasAttribute('onchange')) return false;
  if (el.tagName === 'TEXTAREA') return true;
  if (el.tagName !== 'INPUT') return false;
  const t = (el.getAttribute('type') || 'text').toLowerCase();
  return t === 'text' || t === 'number' || t === 'search' || t === 'password';
}

function condisSnapshot(root) {
  const ctx = condisCtx();
  root.querySelectorAll('input, textarea').forEach(el => {
    if (!condisIsDraft(el)) return;
    if (el.value !== el.defaultValue) {
      condisDrafts[el.id] = { ctx: CONDIS_KEEP[el.id] ? '' : ctx, value: el.value };
    } else {
      delete condisDrafts[el.id];
    }
  });
  const open = [];
  root.querySelectorAll('details[open]').forEach(d => { if (d.id) open.push(d.id); });
  const act = document.activeElement;
  const focus = (act && act.id && root.contains(act)) ? act.id : '';
  let sel = null;
  try {
    if (focus && act.selectionStart != null) sel = [act.selectionStart, act.selectionEnd];
  } catch (e) { sel = null; }
  return { ctx: ctx, open: open, focus: focus, sel: sel };
}

function condisRestore(snap, resetIds) {
  const ctx = condisCtx();
  const sameCtx = ctx === snap.ctx;
  const reset = {};
  (resetIds || []).forEach(id => { reset[id] = true; });
  Object.keys(condisDrafts).forEach(id => {
    const d = condisDrafts[id];
    if (reset[id] || (d.ctx !== '' && d.ctx !== ctx)) { delete condisDrafts[id]; return; }
    const el = document.getElementById(id);
    if (el && condisIsDraft(el)) el.value = d.value;
  });
  snap.open.forEach(id => {
    if (reset[id] || !sameCtx) return;
    const d = document.getElementById(id);
    if (d && d.tagName === 'DETAILS') d.open = true;
  });
  condisSyncMath();
  if (sameCtx && snap.focus) {
    const el = document.getElementById(snap.focus);
    if (el && typeof el.focus === 'function') {
      el.focus({ preventScroll: true });
      try {
        if (snap.sel) el.setSelectionRange(snap.sel[0], snap.sel[1]);
      } catch (e) { /* number inputs have no selection range */ }
    }
  }
}

function condisPointerIdle() {
  if (!condisPointerDown) return Promise.resolve();
  return new Promise(resolve => { condisPointerWaiters.push(resolve); });
}

function condisPointerReleased() {
  condisPointerDown = false;
  // Let the click that follows the release reach the page as it was when the press began.
  setTimeout(() => {
    const waiters = condisPointerWaiters;
    condisPointerWaiters = [];
    waiters.forEach(resolve => resolve());
  }, 0);
}

document.addEventListener('pointerdown', () => { condisPointerDown = true; }, true);
document.addEventListener('pointerup', condisPointerReleased, true);
document.addEventListener('pointercancel', condisPointerReleased, true);

// A notice raised in the browser itself (the server could not be reached, or a field is invalid).
function condisClientNotice(text) {
  const root = document.getElementById('studio-root');
  if (!root) return;
  let box = document.getElementById('notice');
  if (!box) {
    box = document.createElement('div');
    box.id = 'notice';
    box.setAttribute('role', 'status');
    const bar = root.querySelector('.topbar');
    if (bar) bar.insertAdjacentElement('afterend', box); else root.prepend(box);
  }
  box.className = 'notice notice-error';
  box.textContent = text;
}

async function condisSend(payload, resetIds) {
  const root = document.getElementById('studio-root');
  if (!root) return;
  const isTick = !!(payload && payload.kind === 'tickClock');
  condisInFlight = true;
  if (!isTick) root.setAttribute('aria-busy', 'true');
  try {
    const res = await fetch('/api/ui/action', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify(payload)
    });
    if (!res.ok) {
      if (!isTick) {
        condisClientNotice('The studio answered with an error (' + res.status + '). Nothing changed.');
      }
      return;
    }
    const html = await res.text();
    // The studio was restarted with another page script or style (`studioAssetsTag`): this tab
    // still runs the old script, so load the page again rather than draw new buttons it lacks.
    const build = (html.match(/data-build="([^"]*)"/) || [])[1];
    const pageBuild = document.documentElement.dataset.build;
    if (build && pageBuild && build !== pageBuild) {
      window.location.reload();
      return;
    }
    if (isTick && condisLastServerHtml &&
        condisStripClock(html) === condisStripClock(condisLastServerHtml)) {
      const m = html.match(/id="world-clock">([^<]*)/);
      const clk = document.getElementById('world-clock');
      if (m && clk) clk.textContent = m[1];
      condisLastServerHtml = html;
      return;
    }
    await condisPointerIdle();
    const snap = condisSnapshot(root);
    root.innerHTML = html;
    condisLastServerHtml = html;
    const refused = !!root.querySelector('.notice-error');
    condisRestore(snap, refused ? [] : resetIds);
  } catch (err) {
    console.error('ConDiS request failed:', err);
    if (!isTick) {
      condisClientNotice('Could not reach the studio. Is it still running?');
    }
  } finally {
    condisInFlight = false;
    if (!isTick) root.removeAttribute('aria-busy');
  }
}

// Send one action. `resetIds` lists the inputs and drawers to clear once the action is accepted.
function sendAction(payload, resetIds) {
  condisQueue = condisQueue.then(() => condisSend(payload, resetIds));
  return condisQueue;
}

// Show math: a reading preference kept in this browser only. It adds the `math-on` class to the
// page, which un-hides the exact formulas and hex tags under each row.
function condisSyncMath() {
  const on = document.documentElement.classList.contains('math-on');
  const btn = document.getElementById('math-toggle');
  if (btn) {
    btn.setAttribute('aria-pressed', on ? 'true' : 'false');
    btn.textContent = on ? 'Hide math' : 'Show math';
  }
}

function toggleMath() {
  const on = !document.documentElement.classList.contains('math-on');
  document.documentElement.classList.toggle('math-on', on);
  try {
    window.localStorage.setItem('condis.math', on ? '1' : '0');
  } catch (e) { /* storage can be unavailable; the switch still works for this page */ }
  condisSyncMath();
}

try {
  if (window.localStorage.getItem('condis.math') === '1') {
    document.documentElement.classList.add('math-on');
  }
} catch (e) { /* storage can be unavailable */ }
condisSyncMath();

// Ask the server for the clock every second unless it is paused. The server keeps the time: it
// gives the clock the real seconds that passed, so several open pages do not make it run faster.
setInterval(() => {
  const ctxEl = document.getElementById('ui-ctx');
  if (!ctxEl || ctxEl.dataset.clockRun !== 'true') return;
  if (document.hidden || condisInFlight || condisPointerDown) return;
  const act = document.activeElement;
  if (act && act.tagName === 'SELECT') return;
  sendAction({ kind: 'tickClock' });
}, 1000);

// Trimmed text of an input (empty when the input is missing).
function fieldText(id) {
  const el = document.getElementById(id);
  return el ? el.value.trim() : '';
}

function parseNatOr(id, fallback) {
  const v = parseInt((document.getElementById(id)?.value || '').trim(), 10);
  return isNaN(v) ? fallback : Math.max(0, v);
}

function submitNewPolicy() {
  const name = document.getElementById('new-pol-name')?.value || '';
  sendAction({ kind: 'createNewPolicy', title: name }, ['new-pol-name']);
}

function submitRenamePolicy() {
  const name = document.getElementById('pol-title-input')?.value || '';
  sendAction({ kind: 'renameActivePolicy', title: name });
}

// Edit the open policy: its name and its structure, together.
function startPolicyEdit() {
  sendAction({ kind: 'toggleStructureMode' }, ['pol-title-input']);
}

// Leave edit mode, keeping the name typed in the header.
function finishPolicyEdit() {
  const name = document.getElementById('pol-title-input')?.value || '';
  sendAction({ kind: 'toggleStructureMode', title: name }, ['pol-title-input']);
}

function submitNewInstance() {
  const name = document.getElementById('new-inst-name')?.value || '';
  sendAction({ kind: 'createPolicyInstance', name: name });
}

function submitRenameInstance() {
  const name = document.getElementById('inst-title-input')?.value || '';
  sendAction({ kind: 'renamePolicyInstance', name: name });
}

function submitSaveAsNewInstance() {
  const name = document.getElementById('inst-title-input')?.value || '';
  sendAction({ kind: 'createPolicyInstance', name: name });
}

function onInstSigAuthChange(pathStr, idx) {
  const sel = document.getElementById('inst-oid-' + idx);
  const oid = sel?.value || '';
  if (oid === '__new__') {
    if (sel) sel.value = sel.dataset.prev || '';
    const box = document.getElementById('inst-newauth-box-' + idx);
    if (box) box.open = true;
    const inp = document.getElementById('inst-newauth-' + idx + '-aname');
    if (inp) inp.focus();
    return;
  }
  if (!oid) return;
  sendAction({ kind: 'instActiveSigAuth', path: pathStr, oracleId: oid });
}

function submitNewAuthority(pathStr, idx) {
  const prefixId = 'inst-newauth-' + idx;
  const nm = fieldText(prefixId + '-aname');
  sendAction({
    kind: 'registerAuthority',
    path: pathStr,
    name: nm,
    mode: 'policy'
  }, [prefixId + '-aname', 'inst-newauth-box-' + idx]);
}

function durationMinsFromInputs(amtId, unitId, fallbackSecs) {
  const amt = Math.max(1, parseNatOr(amtId, 1));
  const unit = document.getElementById(unitId)?.value || 's';
  if (unit === 'mo') return amt * 2592000;
  if (unit === 'w') return amt * 604800;
  if (unit === 'd') return amt * 86400;
  if (unit === 'h') return amt * 3600;
  if (unit === 'm') return amt * 60;
  return amt || fallbackSecs;
}

function submitElapsedDuration(suffix) {
  const inp = document.getElementById('elapsed-amt-' + suffix);
  if (!inp || inp.value.trim() === '') return;
  const secs = durationMinsFromInputs('elapsed-amt-' + suffix, 'elapsed-unit-' + suffix, 86400);
  sendAction({ kind: 'setElapsedDuration', delta: secs });
}

function onElapsedTrigTplChange(suffix) {
  const tplId = document.getElementById('elapsed-trig-tpl-' + suffix)?.value || '';
  sendAction({ kind: 'setElapsedTriggerType', policyId: tplId });
}

function onElapsedTrigInstChange(suffix) {
  const iid = document.getElementById('elapsed-trig-inst-' + suffix)?.value || '';
  sendAction({ kind: 'setElapsedTriggerInstance', instanceId: iid });
}

function onElapsedSigAuthChange(suffix) {
  const sel = document.getElementById('elapsed-sig-' + suffix + '-oid');
  const oid = sel?.value || '';
  if (oid === '__new__') {
    if (sel) sel.value = sel.dataset.prev || '';
    const box = document.getElementById('elapsed-newauth-box-' + suffix);
    if (box) box.open = true;
    const inp = document.getElementById('elapsed-newauth-' + suffix + '-aname');
    if (inp) inp.focus();
    return;
  }
  if (!oid) return;
  sendAction({ kind: 'elapsedTrigSigAuth', oracleId: oid });
}

function submitElapsedNewAuthority(suffix) {
  const prefixId = 'elapsed-newauth-' + suffix;
  const nm = fieldText(prefixId + '-aname');
  sendAction({
    kind: 'registerAuthority',
    name: nm,
    mode: 'elapsed'
  }, [prefixId + '-aname', 'elapsed-newauth-box-' + suffix]);
}

function onElapsedKzgFeedChange(suffix) {
  const sel = document.getElementById('elapsed-kpid-' + suffix);
  const pid = sel?.value || '';
  if (pid === '__new__') {
    if (sel) sel.value = sel.dataset.prev || '';
    const box = document.getElementById('elapsed-newkzg-box-' + suffix);
    if (box) box.open = true;
    const inp = document.getElementById('elapsed-newkzg-' + suffix + '-cname');
    if (inp) inp.focus();
    return;
  }
  const neg = (document.getElementById('elapsed-krel-' + suffix)?.value || 'eq') === 'neq';
  if (!pid) return;
  sendAction({ kind: 'switchElapsedTriggerFeed', polyId: pid, z: 0, negated: neg });
}

function submitElapsedNewCommitment(suffix) {
  const prefixId = 'elapsed-newkzg-' + suffix;
  const nm = document.getElementById(prefixId + '-cname')?.value || '';
  const val = parseNatOr(prefixId + '-cval', 0);
  const neg = (document.getElementById('elapsed-krel-' + suffix)?.value || 'eq') === 'neq';
  sendAction({
    kind: 'commitValues',
    name: nm,
    values: [val],
    mode: 'elapsed',
    negated: neg
  }, [prefixId + '-cname', prefixId + '-cval', 'elapsed-newkzg-box-' + suffix]);
}

function submitElapsedKzg(suffix) {
  const inp = document.getElementById('elapsed-ky-' + suffix);
  if (!inp || inp.value.trim() === '') return;
  const pid = document.getElementById('elapsed-kpid-' + suffix)?.value || '';
  const neg = (document.getElementById('elapsed-krel-' + suffix)?.value || 'eq') === 'neq';
  sendAction({ kind: 'elapsedTrigKzg', polyId: pid, z: 0, yText: inp.value.trim(), negated: neg });
}

// Statement pickers send the chain entry id (the option value); statement numbers stay on the
// server, because large ones would be rounded here.
function onElapsedSnarkPresetChange(suffix) {
  const sel = document.getElementById('elapsed-zktpl-' + suffix);
  const zid = sel ? sel.value : '';
  if (zid === '__new__') {
    if (sel) sel.value = sel.dataset.prev || '';
    const box = document.getElementById('elapsed-newzk-box-' + suffix);
    if (box) box.open = true;
    const inp = document.getElementById('elapsed-newzk-' + suffix + '-zname');
    if (inp) inp.focus();
    return;
  }
  if (!zid) return;
  sendAction({ kind: 'elapsedTrigSnark', zkId: zid });
}

function submitElapsedNewZkConstraint(suffix) {
  const prefixId = 'elapsed-newzk-' + suffix;
  const nm = document.getElementById(prefixId + '-zname')?.value || '';
  sendAction({
    kind: 'registerZkConstraint',
    title: nm,
    secretText: fieldText(prefixId + '-zw'),
    mode: 'elapsed'
  }, [prefixId + '-zname', prefixId + '-zw', 'elapsed-newzk-box-' + suffix]);
}

function onElapsedPubPresetChange(suffix) {
  const sel = document.getElementById('elapsed-pwtpl-' + suffix);
  const pid = sel ? sel.value : '';
  if (pid === '__new__') {
    if (sel) sel.value = sel.dataset.prev || '';
    const box = document.getElementById('elapsed-newpw-box-' + suffix);
    if (box) box.open = true;
    const inp = document.getElementById('elapsed-newpw-' + suffix + '-pname');
    if (inp) inp.focus();
    return;
  }
  if (!pid) return;
  sendAction({ kind: 'elapsedTrigPubWitness', pwId: pid });
}

function submitElapsedNewPubWitness(suffix) {
  const prefixId = 'elapsed-newpw-' + suffix;
  const nm = document.getElementById(prefixId + '-pname')?.value || '';
  sendAction({
    kind: 'registerPubWitness',
    title: nm,
    secretText: fieldText(prefixId + '-pw'),
    mode: 'elapsed'
  }, [prefixId + '-pname', prefixId + '-pw', 'elapsed-newpw-box-' + suffix]);
}

function submitInstTimeOffset(pathStr, idx) {
  const inp = document.getElementById('inst-tamt-' + idx);
  if (!inp || inp.value.trim() === '') return;
  const secs = durationMinsFromInputs('inst-tamt-' + idx, 'inst-tunit-' + idx, 86400);
  sendAction({ kind: 'instActiveTime', path: pathStr, epoch: secs });
}

function submitInstAfter(pathStr, idx) {
  const inp = document.getElementById('inst-after-amt-' + idx);
  if (!inp || inp.value.trim() === '') return;
  const delta = durationMinsFromInputs('inst-after-amt-' + idx, 'inst-after-unit-' + idx, 21600);
  sendAction({ kind: 'instActiveAfter', path: pathStr, delta: delta });
}

function onInstSnarkPresetChange(pathStr, idx) {
  const sel = document.getElementById('inst-zktpl-' + idx);
  const zid = sel ? sel.value : '';
  if (zid === '__new__') {
    if (sel) sel.value = sel.dataset.prev || '';
    const box = document.getElementById('inst-newzk-box-' + idx);
    if (box) box.open = true;
    const inp = document.getElementById('inst-newzk-' + idx + '-zname');
    if (inp) inp.focus();
    return;
  }
  if (!zid) return;
  sendAction({ kind: 'instActiveSnark', path: pathStr, zkId: zid });
}

function submitNewZkConstraint(pathStr, idx) {
  const prefixId = 'inst-newzk-' + idx;
  const nm = document.getElementById(prefixId + '-zname')?.value || '';
  sendAction({
    kind: 'registerZkConstraint',
    path: pathStr,
    title: nm,
    secretText: fieldText(prefixId + '-zw'),
    mode: 'policy'
  }, [prefixId + '-zname', prefixId + '-zw', 'inst-newzk-box-' + idx]);
}

function submitLedgerNewZkConstraint() {
  const prefixId = 'ledger-newzk';
  const nm = document.getElementById(prefixId + '-zname')?.value || '';
  sendAction({
    kind: 'registerZkConstraint',
    title: nm,
    secretText: fieldText(prefixId + '-zw'),
    mode: 'ledger'
  }, [prefixId + '-zname', prefixId + '-zw', 'ledger-newzk-box']);
}

function onInstPubPresetChange(pathStr, idx) {
  const sel = document.getElementById('inst-pwtpl-' + idx);
  const pid = sel ? sel.value : '';
  if (pid === '__new__') {
    if (sel) sel.value = sel.dataset.prev || '';
    const box = document.getElementById('inst-newpw-box-' + idx);
    if (box) box.open = true;
    const inp = document.getElementById('inst-newpw-' + idx + '-pname');
    if (inp) inp.focus();
    return;
  }
  if (!pid) return;
  sendAction({ kind: 'instActivePubWitness', path: pathStr, pwId: pid });
}

function submitNewPubWitness(pathStr, idx) {
  const prefixId = 'inst-newpw-' + idx;
  const nm = document.getElementById(prefixId + '-pname')?.value || '';
  sendAction({
    kind: 'registerPubWitness',
    path: pathStr,
    title: nm,
    secretText: fieldText(prefixId + '-pw'),
    mode: 'policy'
  }, [prefixId + '-pname', prefixId + '-pw', 'inst-newpw-box-' + idx]);
}

function submitLedgerNewPubWitness() {
  const prefixId = 'ledger-newpw';
  const nm = document.getElementById(prefixId + '-pname')?.value || '';
  sendAction({
    kind: 'registerPubWitness',
    title: nm,
    secretText: fieldText(prefixId + '-pw'),
    mode: 'ledger'
  }, [prefixId + '-pname', prefixId + '-pw', 'ledger-newpw-box']);
}

// Prove on the Ledger with the phrase typed in `inputId`. The server checks that it is the phrase
// the entry was made from; phrases travel as text, never as numbers.
function submitProve(zkId, inputId) {
  sendAction({ kind: 'proveZkConstraint', zkId: zkId, secretText: fieldText(inputId) }, [inputId]);
}

// Reveal on the Ledger: a claim code, or a puzzle answer, typed in `inputId`. The server decides
// what an empty field means (a starter's demo code, or the simulated solver for a puzzle).
function submitReveal(pwId, inputId) {
  sendAction({ kind: 'triggerPubWitnessNow', pwId: pwId, secretText: fieldText(inputId) }, [inputId]);
}

// Show the entry a secret's policy depends on: scroll it into view on its chain and flash it.
function showEntry(id) {
  const el = document.getElementById(id);
  if (!el) return;
  el.scrollIntoView({ behavior: 'smooth', block: 'center' });
  el.classList.remove('entry-flash');
  void el.offsetWidth;
  el.classList.add('entry-flash');
}

function submitInstKzg(pathStr, idx) {
  const inp = document.getElementById('inst-ky-' + idx);
  if (!inp || inp.value.trim() === '') return;
  const pid = document.getElementById('inst-kpid-' + idx)?.value || '';
  const z = parseNatOr('inst-kz-' + idx, 0);
  // The value goes as typed: the server refuses anything that is not a whole number, with a
  // notice, instead of this page quietly turning it into 0.
  sendAction({
    kind: 'instActiveKzg',
    path: pathStr,
    polyId: pid,
    z: z,
    yText: inp.value.trim()
  });
}

function onInstKzgFeedChange(pathStr, idx) {
  const sel = document.getElementById('inst-kpid-' + idx);
  const pid = sel?.value || '';
  if (pid === '__new__') {
    if (sel) sel.value = sel.dataset.prev || '';
    const box = document.getElementById('inst-newkzg-box-' + idx);
    if (box) box.open = true;
    const inp = document.getElementById('inst-newkzg-' + idx + '-cname');
    if (inp) inp.focus();
    return;
  }
  if (!pid) return;
  const zSel = document.getElementById('inst-kz-' + idx);
  const z = zSel ? (parseInt(zSel.value, 10) || 0) : 0;
  sendAction({
    kind: 'switchLeafFeed',
    path: pathStr,
    polyId: pid,
    z: z
  });
}

function onAtomicCommFeedChange(onSecretTab, idx) {
  const sel = document.getElementById('inst-kpid-' + idx);
  const pid = sel?.value || '';
  if (pid === '__new__') {
    if (sel) sel.value = sel.dataset.prev || '';
    const box = document.getElementById('inst-newkzg-box-' + idx);
    if (box) box.open = true;
    const inp = document.getElementById('inst-newkzg-' + idx + '-cname');
    if (inp) inp.focus();
    return;
  }
  if (!pid) return;
  const neg = (document.getElementById('inst-krel-' + idx)?.value || 'eq') === 'neq';
  sendAction({
    kind: 'setCommitmentMatchAuto',
    onSecretTab: false,
    polyId: pid,
    hasFeed: true,
    negated: neg
  });
}

function onAtomicCommRelChange(idx) {
  const pid = document.getElementById('inst-kpid-' + idx)?.value || '';
  const neg = (document.getElementById('inst-krel-' + idx)?.value || 'eq') === 'neq';
  const inp = document.getElementById('inst-ky-' + idx);
  if (pid && inp && inp.value.trim() !== '') {
    sendAction({
      kind: 'setCommitmentMatch',
      onSecretTab: true,
      polyId: pid,
      yText: inp.value.trim(),
      negated: neg
    });
  } else {
    sendAction({
      kind: 'setCommitmentMatchAuto',
      onSecretTab: false,
      polyId: pid,
      hasFeed: pid !== '',
      negated: neg
    });
  }
}

function submitAtomicCommMatch(markEdited, idx) {
  const inp = document.getElementById('inst-ky-' + idx);
  if (!inp || inp.value.trim() === '') return;
  const pid = document.getElementById('inst-kpid-' + idx)?.value || '';
  const neg = (document.getElementById('inst-krel-' + idx)?.value || 'eq') === 'neq';
  sendAction({
    kind: 'setCommitmentMatch',
    onSecretTab: !!markEdited,
    polyId: pid,
    yText: inp.value.trim(),
    negated: neg
  });
}

function submitNewCommitment(pathStr, idx, mode) {
  const prefixId = 'inst-newkzg-' + idx;
  const nm = document.getElementById(prefixId + '-cname')?.value || '';
  const val = parseNatOr(prefixId + '-cval', 0);
  const neg = (document.getElementById('inst-krel-' + idx)?.value || 'eq') === 'neq';
  sendAction({
    kind: 'commitValues',
    path: pathStr,
    name: nm,
    values: [val],
    mode: mode || 'policy',
    negated: neg
  }, [prefixId + '-cname', prefixId + '-cval', 'inst-newkzg-box-' + idx]);
}

function submitLedgerNewCommitment() {
  const prefixId = 'ledger-newkzg';
  const nm = document.getElementById(prefixId + '-cname')?.value || '';
  const val = parseNatOr(prefixId + '-cval', 0);
  sendAction({
    kind: 'commitValues',
    name: nm,
    values: [val],
    mode: 'ledger'
  }, [prefixId + '-cname', prefixId + '-cval', 'ledger-newkzg-box']);
}

function submitSealSecret() {
  const nm = document.getElementById('secret-name-input')?.value || '';
  const sec = document.getElementById('secret-input')?.value || '';
  sendAction({ kind: 'sealSecret', secretName: nm, secret: sec },
    ['secret-name-input', 'secret-input']);
}

// One tooltip for every hover explanation. Any element with a data-tip attribute shows its text in
// the same bubble: after a short pause on hover, or at once on keyboard focus. The bubble sits
// under the element (above it when there is no room) and never takes the pointer.
(function () {
  let bubble = null;
  let shownFor = null;
  let timer = 0;
  function hideTip() {
    clearTimeout(timer);
    shownFor = null;
    if (bubble) bubble.classList.remove('on');
  }
  function showTip(target) {
    const text = target.getAttribute('data-tip');
    if (!text || !document.contains(target)) return;
    if (!bubble) {
      bubble = document.createElement('div');
      bubble.id = 'condis-tip';
      bubble.setAttribute('role', 'tooltip');
      document.body.appendChild(bubble);
    }
    bubble.textContent = text;
    const box = target.getBoundingClientRect();
    const w = bubble.offsetWidth;
    const h = bubble.offsetHeight;
    const centre = box.left + box.width / 2;
    const left = Math.max(8, Math.min(centre - w / 2, window.innerWidth - w - 8));
    const below = box.bottom + 9 + h <= window.innerHeight - 8;
    bubble.style.left = Math.round(left) + 'px';
    bubble.style.top = Math.round(below ? box.bottom + 9 : box.top - h - 9) + 'px';
    bubble.style.setProperty('--tip-arrow', Math.round(Math.max(12, Math.min(w - 12, centre - left))) + 'px');
    bubble.classList.toggle('above', !below);
    bubble.classList.add('on');
    shownFor = target;
  }
  function tipTarget(node) {
    return node && node.closest ? node.closest('[data-tip]') : null;
  }
  document.addEventListener('mouseover', e => {
    const target = tipTarget(e.target);
    if (target === shownFor) return;
    hideTip();
    if (target) timer = setTimeout(() => showTip(target), 220);
  });
  document.addEventListener('focusin', e => {
    const target = tipTarget(e.target);
    if (!target || /^(INPUT|TEXTAREA|SELECT)$/.test(target.tagName)) return;
    if (target.matches(':focus-visible')) { hideTip(); showTip(target); }
  });
  document.addEventListener('focusout', hideTip);
  document.addEventListener('mousedown', hideTip);
  document.addEventListener('keydown', e => { if (e.key === 'Escape') hideTip(); });
  document.documentElement.addEventListener('mouseleave', hideTip);
  window.addEventListener('scroll', hideTip, true);
})();
"#

end ConDiS.UI
