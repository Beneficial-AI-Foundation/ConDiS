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

namespace VeriDisclose.UI

/-- Complete CSS stylesheet for `VeriDisclose`. -/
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
  --purple: #7e22ce;
  --amber: #b45309;
  --sky: #0369a1;
  --ok: #059669;
  --ok-soft: #d1fae5;
  --err: #dc2626;
  --err-soft: #fee2e2;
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

/* Layouts */
.policies-grid {
  display: grid;
  grid-template-columns: 300px minmax(0, 1fr);
  gap: 18px;
  align-items: start;
}
.lock-grid {
  display: grid;
  grid-template-columns: minmax(0, 1.25fr) minmax(340px, 0.8fr);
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
.card-body { padding: 18px; }

/* Policy List (Atomic vs Composed) */
.dock-list {
  display: flex;
  flex-direction: column;
  gap: 5px;
  padding: 10px 12px 14px;
}
.dock-section-lbl {
  font-size: 10.5px;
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
.pill-true { background: var(--ok-soft); color: #065f46; }
.pill-false { background: var(--err-soft); color: #991b1b; }
.pill-unknown { background: #f1f5f9; color: #475569; }
.pill-info { background: var(--indigo-soft); color: #3730a3; }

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
.btn-purple:hover { background: #6b21a8; }
.btn-amber { background: var(--amber); color: #fff; border-color: var(--amber); }
.btn-amber:hover { background: #92400e; }
.btn-sky { background: var(--sky); color: #fff; border-color: var(--sky); }
.btn-sky:hover { background: #075985; }
.btn-danger { color: var(--err); border-color: #fecaca; background: #fff5f5; }
.btn-danger:hover { background: #fee2e2; }
.btn-cta {
  width: 100%;
  padding: 11px 16px;
  font-size: 13.5px;
  font-weight: 700;
  border-radius: 9px;
  margin-top: 12px;
}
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
.class-tab.active-pubw { background: var(--amber); color: #fff; }
.class-tab.active-kzg { background: var(--sky); color: #fff; }

.param-box {
  margin-top: 10px;
  padding: 11px 13px;
  background: #ffffff;
  border: 1px solid var(--border);
  border-radius: 10px;
}
.row-label {
  font-size: 11px;
  font-weight: 700;
  color: var(--muted);
  text-transform: uppercase;
  letter-spacing: 0.3px;
  margin-right: 4px;
}
.sem-bar {
  padding: 10px 18px;
  border-bottom: 1px solid var(--border);
  background: #f8fafc;
  font-size: 12.5px;
  color: var(--text-2);
  display: flex;
  flex-direction: column;
  gap: 3px;
}
.inst-panel {
  padding: 15px 18px 18px;
  border-top: 1px solid var(--border);
  background: #ffffff;
}
.inst-group-list {
  display: flex;
  flex-direction: column;
  gap: 8px;
  margin-bottom: 14px;
}
.inst-group-row {
  display: grid;
  grid-template-columns: 165px minmax(0, 1fr);
  gap: 10px;
  align-items: center;
  padding: 6px 10px;
  border: 1px solid var(--border);
  border-radius: 9px;
  background: var(--surface-alt);
}
.inst-group-title {
  font-size: 12px;
  font-weight: 700;
  color: var(--text);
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
.secret-input:focus { outline: none; border-color: var(--accent); }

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
.policy-picker {
  display: flex;
  flex-wrap: wrap;
  gap: 6px;
  margin-bottom: 12px;
}
.picker-pill {
  border: 1px solid var(--border-strong);
  background: #fff;
  color: var(--text-2);
  padding: 5px 11px;
  border-radius: 999px;
  font-size: 12px;
  font-weight: 600;
  cursor: pointer;
}
.picker-pill.active {
  background: var(--accent);
  border-color: var(--accent);
  color: #fff;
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
.ledger-list {
  display: flex;
  flex-direction: column;
  gap: 12px;
}
.ledger-card {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius);
  box-shadow: 0 1px 4px rgba(15, 23, 42, 0.03);
  overflow: hidden;
}
.ledger-card.unlocked {
  border-color: #6ee7b7;
  background: #f0fdf4;
}
.ledger-card.refuted {
  border-color: #fecaca;
  background: #fffafa;
}
.ledger-row {
  padding: 15px 18px;
  display: grid;
  grid-template-columns: 44px minmax(260px, 1fr) minmax(260px, 1.2fr);
  gap: 16px;
  align-items: center;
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
.sym-true { background: #d1fae5; color: #047857; border: 1.5px solid #34d399; }
.sym-false { background: #fee2e2; color: #b91c1c; border: 1.5px solid #f87171; }
.sym-unknown { background: #f1f5f9; color: #64748b; border: 1.5px solid #cbd5e1; }
.unlocked-secret-box {
  margin-top: 7px;
  display: inline-flex;
  align-items: center;
  gap: 8px;
  background: #ffffff;
  border: 1.5px solid #34d399;
  color: #065f46;
  padding: 6px 12px;
  border-radius: 8px;
  font-weight: 700;
  font-size: 13.5px;
}
.sealed-secret-box {
  margin-top: 6px;
  font-size: 12px;
  color: var(--muted);
}
.dep-chips {
  display: flex;
  flex-wrap: wrap;
  gap: 6px;
}
.dep-chip {
  display: inline-flex;
  align-items: center;
  gap: 5px;
  padding: 4px 10px;
  border-radius: 7px;
  font-size: 12px;
  font-weight: 600;
  border: 1px solid transparent;
}
.dep-true { background: #dcfce7; color: #166534; border-color: #86efac; }
.dep-false { background: #fee2e2; color: #991b1b; border-color: #fca5a5; }
.dep-unknown { background: #f8fafc; color: #475569; border-color: #cbd5e1; }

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
.blob-zk { color: #9333ea; }
.blob-pw { color: #d97706; }
.blob-secret { color: #334155; }
.blob-sig { color: #0f766e; }
.blob-clock { color: #4338ca; }
.blob-tile.blob-done { border-color: #34d399; background: #f0fdf4; }
.blob-tile.blob-dead { border-color: #fca5a5; background: #fffafa; }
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
  border-color: #6ee7b7;
  background: #f0fdf4;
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
  border-color: #6ee7b7;
  background: #f0fdf4;
}
.chain-secret-item.refuted {
  border-color: #fecaca;
  background: #fffafa;
}
.chain-secret-head {
  padding: 11px 14px;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 12px;
  flex-wrap: wrap;
}
/* What a locked secret waits for, and the controls that make it happen. */
.chain-secret-body {
  padding: 0 14px 12px 52px;
  display: flex;
  flex-direction: column;
  gap: 8px;
}
.secret-sentence {
  font-size: 13px;
  line-height: 1.45;
  color: #334155;
}
.secret-sentence b {
  color: #0f172a;
}
.chain-secret-item.refuted .secret-sentence {
  color: #991b1b;
}
/* A name in a secret's sentence that links to its entry on a chain. */
.blob-link {
  font: inherit;
  font-weight: 700;
  color: #0f172a;
  background: none;
  border: none;
  padding: 0;
  cursor: pointer;
  text-decoration: underline;
  text-decoration-color: #94a3b8;
  text-underline-offset: 3px;
}
.blob-link:hover { color: #4338ca; text-decoration-color: #4338ca; }
/* In a secret's policy panel: the entries the policy depends on, each a link to its chain. */
.dep-line { display: flex; align-items: center; flex-wrap: wrap; gap: 6px 7px; margin-top: 10px; }
.dep-label { font-size: 11.5px; font-weight: 700; color: #475569; margin-right: 2px; }
.dep-chip {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  font: inherit;
  font-size: 12px;
  padding: 3px 9px 3px 4px;
  border-radius: 8px;
  border: 1px solid #cbd5e1;
  background: #ffffff;
}
button.dep-chip { cursor: pointer; }
button.dep-chip:hover { border-color: #6366f1; }
.dep-pic { display: inline-flex; width: 18px; height: 18px; }
.dep-name { font-weight: 700; color: #0f172a; padding-left: 3px; }
.dep-state { color: #475569; }
/* The entry a link points to flashes once it is in view. */
.entry-flash { animation: entry-flash 1.8s ease-out; border-radius: 11px; }
@keyframes entry-flash {
  0% { box-shadow: 0 0 0 3px #6366f1; }
  100% { box-shadow: 0 0 0 3px rgba(99, 102, 241, 0); }
}
.entry-for { font-weight: 500; color: #475569; }
.chain-empty { font-size: 12px; color: #64748b; padding: 2px 2px 4px; }
@media (max-width: 640px) {
  .chain-secret-body { padding-left: 14px; }
}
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
  border: 1.5px solid #34d399;
  color: #065f46;
  padding: 4px 10px;
  border-radius: 8px;
  font-weight: 700;
  font-size: 12.5px;
}

/* On-Demand Details Drawer */
details.tech-drawer {
  margin-top: 22px;
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: var(--radius);
  overflow: hidden;
}
details.tech-drawer > summary {
  padding: 12px 18px;
  cursor: pointer;
  font-size: 13px;
  font-weight: 700;
  color: var(--text-2);
  background: var(--surface-alt);
  user-select: none;
  display: flex;
  align-items: center;
  justify-content: space-between;
}
.drawer-body {
  padding: 18px;
  border-top: 1px solid var(--border);
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 18px;
  font-size: 12px;
}
@media (max-width: 920px) {
  .policies-grid, .lock-grid, .lock-inline-form, .chains-grid, .ledger-row, .drawer-body {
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
.notice-error { border-color: #fca5a5; background: var(--err-soft); color: #991b1b; }
.notice-info { border-color: #6ee7b7; background: var(--ok-soft); color: #065f46; }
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

/* Math view: exact formulas, hex tags and round numbers. Hidden until the Show math switch in the
   top bar puts the math-on class on the page. */
.math { display: none; }
.math-on .math { display: revert; }
.math {
  font-family: 'JetBrains Mono', ui-monospace, SFMono-Regular, monospace;
  font-size: 11px;
  font-weight: 400;
  line-height: 1.45;
  color: var(--muted);
  overflow-wrap: anywhere;
  margin-top: 3px;
}
span.math { flex-basis: 100%; }
.math::before {
  content: 'ƒ';
  font-style: italic;
  font-weight: 700;
  margin-right: 6px;
  color: var(--purple);
}
.math code { font-size: inherit; }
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
// A redraw waits while a mouse button or finger is down.
let condisPointerDown = false;
let condisPointerWaiters = [];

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
    if (reset[id]) return;
    if (id !== 'details-drawer' && !sameCtx) return;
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
  root.setAttribute('aria-busy', 'true');
  try {
    const res = await fetch('/api/ui/action', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify(payload)
    });
    if (!res.ok) {
      condisClientNotice('The studio answered with an error (' + res.status + '). Nothing changed.');
      return;
    }
    const html = await res.text();
    await condisPointerIdle();
    const snap = condisSnapshot(root);
    root.innerHTML = html;
    const refused = !!root.querySelector('.notice-error');
    condisRestore(snap, refused ? [] : resetIds);
  } catch (err) {
    console.error('ConDiS request failed:', err);
    condisClientNotice('Could not reach the studio. Is it still running?');
  } finally {
    root.removeAttribute('aria-busy');
  }
}

// Send one action. `resetIds` lists the inputs and drawers to clear once the action is accepted.
function sendAction(payload, resetIds) {
  condisQueue = condisQueue.then(() => condisSend(payload, resetIds));
  return condisQueue;
}

// Show math: a reading preference kept in this browser only. It adds the `math-on` class to the
// page, which un-hides the exact formulas, hex tags and round numbers under each row.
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
  const oid = document.getElementById('inst-oid-' + idx)?.value || 'pk1';
  sendAction({ kind: 'instActiveSigAuth', path: pathStr, oracleId: oid });
}

function durationMinsFromInputs(amtId, unitId, fallbackMins) {
  const amt = Math.max(1, parseNatOr(amtId, 1));
  const unit = document.getElementById(unitId)?.value || 'm';
  if (unit === 'mo') return amt * 43200;
  if (unit === 'w') return amt * 10080;
  if (unit === 'd') return amt * 1440;
  if (unit === 'h') return amt * 60;
  return amt || fallbackMins;
}

function submitElapsedDuration(suffix) {
  const mins = durationMinsFromInputs('elapsed-amt-' + suffix, 'elapsed-unit-' + suffix, 1440);
  sendAction({ kind: 'setElapsedDuration', delta: mins });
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
  const oid = document.getElementById('elapsed-sig-' + suffix + '-oid')?.value || 'pk1';
  sendAction({ kind: 'elapsedTrigSigAuth', oracleId: oid });
}

function onElapsedKzgFeedChange(suffix) {
  const sel = document.getElementById('elapsed-kpid-' + suffix);
  const pid = sel?.value || 'trial';
  if (pid === '__new__') {
    if (sel && sel.dataset.prev) sel.value = sel.dataset.prev;
    const box = document.getElementById('elapsed-newkzg-box-' + suffix);
    if (box) box.open = true;
    const inp = document.getElementById('elapsed-newkzg-' + suffix + '-cname');
    if (inp) inp.focus();
    return;
  }
  const neg = (document.getElementById('elapsed-krel-' + suffix)?.value || 'eq') === 'neq';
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
  const pid = document.getElementById('elapsed-kpid-' + suffix)?.value || 'trial';
  const y = parseNatOr('elapsed-ky-' + suffix, 0);
  const neg = (document.getElementById('elapsed-krel-' + suffix)?.value || 'eq') === 'neq';
  sendAction({ kind: 'elapsedTrigKzg', polyId: pid, z: 0, y: y, negated: neg });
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
  const mins = durationMinsFromInputs('inst-tamt-' + idx, 'inst-tunit-' + idx, 1440);
  sendAction({ kind: 'instActiveTime', path: pathStr, epoch: mins });
}

function submitInstAfter(pathStr, idx) {
  const delta = durationMinsFromInputs('inst-after-amt-' + idx, 'inst-after-unit-' + idx, 360);
  sendAction({ kind: 'instActiveAfter', path: pathStr, delta: delta });
}

function onInstTriggerKindChange(pathStr, idx) {
  const kind = document.getElementById('inst-trigkind-' + idx)?.value || 'sig';
  if (kind === 'kzg') {
    sendAction({ kind: 'switchLeafFeed', path: pathStr, polyId: 'trial', z: 0 });
  } else if (kind === 'snark') {
    sendAction({ kind: 'instActiveSnark', path: pathStr, zkId: '__first__' });
  } else if (kind === 'pub') {
    sendAction({ kind: 'instActivePubWitness', path: pathStr, pwId: '__first__' });
  } else {
    sendAction({ kind: 'instActiveSig', path: pathStr, oracleId: 'pk1', topic: '@blob' });
  }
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
  const pid = document.getElementById('inst-kpid-' + idx)?.value || 'trial';
  const z = parseNatOr('inst-kz-' + idx, 0);
  const y = parseNatOr('inst-ky-' + idx, 0);
  sendAction({
    kind: 'instActiveKzg',
    path: pathStr,
    polyId: pid,
    z: z,
    y: y
  });
}

function onInstKzgFeedChange(pathStr, idx) {
  const sel = document.getElementById('inst-kpid-' + idx);
  const pid = sel?.value || 'trial';
  if (pid === '__new__') {
    if (sel && sel.dataset.prev) sel.value = sel.dataset.prev;
    const box = document.getElementById('inst-newkzg-box-' + idx);
    if (box) box.open = true;
    const inp = document.getElementById('inst-newkzg-' + idx + '-cname');
    if (inp) inp.focus();
    return;
  }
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
  const pid = sel?.value || 'trial';
  if (pid === '__new__') {
    if (sel && sel.dataset.prev) sel.value = sel.dataset.prev;
    const box = document.getElementById('inst-newkzg-box-' + idx);
    if (box) box.open = true;
    const inp = document.getElementById('inst-newkzg-' + idx + '-cname');
    if (inp) inp.focus();
    return;
  }
  const neg = (document.getElementById('inst-krel-' + idx)?.value || 'eq') === 'neq';
  sendAction({
    kind: 'setCommitmentMatchAuto',
    onSecretTab: false,
    polyId: pid,
    negated: neg
  });
}

function onAtomicCommRelChange(idx) {
  const pid = document.getElementById('inst-kpid-' + idx)?.value || 'trial';
  const neg = (document.getElementById('inst-krel-' + idx)?.value || 'eq') === 'neq';
  const inp = document.getElementById('inst-ky-' + idx);
  if (inp && inp.value.trim() !== '') {
    sendAction({
      kind: 'setCommitmentMatch',
      onSecretTab: true,
      polyId: pid,
      y: parseNatOr('inst-ky-' + idx, 0),
      negated: neg
    });
  } else {
    sendAction({
      kind: 'setCommitmentMatchAuto',
      onSecretTab: false,
      polyId: pid,
      negated: neg
    });
  }
}

function submitAtomicCommMatch(markEdited, idx) {
  const inp = document.getElementById('inst-ky-' + idx);
  if (!inp || inp.value.trim() === '') return;
  const pid = document.getElementById('inst-kpid-' + idx)?.value || 'trial';
  const y = parseNatOr('inst-ky-' + idx, 0);
  const neg = (document.getElementById('inst-krel-' + idx)?.value || 'eq') === 'neq';
  sendAction({
    kind: 'setCommitmentMatch',
    onSecretTab: !!markEdited,
    polyId: pid,
    y: y,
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

end VeriDisclose.UI
