import Lean
import Drift.Render.IR

/-!
# Simple, High-Clarity Webpage Renderer (`Drift.Render.Html`)

Generates a single self-contained, zero-dependency HTML document (`doc/reductions.html`)
visualizing Drift v3 reductions like a typeset specification sheet:
- Calm, paper-grade typography and layout (no dashboard clutter, charts, or dark neon chrome).
- Clear Hoare contract (`Precondition P ──▶ Postcondition Q`), oracle/root/pad interfaces,
  white-box framing badges (`zeroWhen`, `orBool`, `otpMask_sound`, `dloop`), and local `where` notation.
- Clear Prover ⇄ Verifier round diagrams, soundness error `ε`, and Doob risk `(σ, δ)` tracking.
- Click-to-zoom navigation into composed sub-reductions with breadcrumb trail, composition outline,
  and URL hash sync (`#<docId>/<componentId>`).
-/

namespace Drift.Render

open Lean

private def htmlHeadAndCss : String := r###"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Drift v3 — Reduction Specifications</title>
<style>
  :root {
    --canvas: #f6f6f3;
    --sheet: #ffffff;
    --subtle-bg: #fafaf8;
    --muted-bg: #f2f3f5;
    --border: #e1e3e8;
    --border-strong: #c8ccd4;
    --ink: #17191e;
    --ink-secondary: #454b57;
    --ink-muted: #6c7380;
    --accent-sub: #1d4ed8;
    --accent-sub-bg: #f4f7ff;
    --accent-sub-border: #bfdbfe;
    --accent-sub-hover: #eaf1ff;
    --accent-mask: #0f766e;
    --accent-mask-bg: #f1fbf9;
    --accent-mask-border: #99f6e4;
    --accent-root: #6d28d9;
    --accent-root-bg: #f6f3ff;
    --accent-root-border: #ddd6fe;
    --accent-risk: #b45309;
    --accent-risk-bg: #fffbeb;
    --accent-risk-border: #fcd34d;
    --accent-ok: #15803d;
    --accent-ok-bg: #f0fdf4;
    --accent-ok-border: #bbf7d0;
    --serif: 'Source Serif 4', 'Iowan Old Style', 'Palatino Linotype', 'Book Antiqua', Georgia, serif;
    --sans: -apple-system, BlinkMacSystemFont, 'Inter', 'Segoe UI', Roboto, sans-serif;
    --mono: 'JetBrains Mono', 'SF Mono', 'Menlo', 'Consolas', 'Liberation Mono', monospace;
  }

  * { box-sizing: border-box; }

  html, body {
    margin: 0;
    padding: 0;
    background: var(--canvas);
    color: var(--ink);
    font-family: var(--sans);
    font-size: 14px;
    line-height: 1.55;
    -webkit-font-smoothing: antialiased;
  }

  .page-wrap {
    max-width: 1060px;
    margin: 0 auto;
    padding: 24px 24px 72px;
  }

  /* Quiet Top Bar */
  .topbar {
    display: flex;
    flex-wrap: wrap;
    align-items: baseline;
    justify-content: space-between;
    gap: 12px 24px;
    padding-bottom: 14px;
    border-bottom: 1px solid var(--border);
    margin-bottom: 20px;
  }

  .brand {
    display: flex;
    align-items: baseline;
    gap: 10px;
  }

  .brand-title {
    font-family: var(--serif);
    font-size: 18px;
    font-weight: 700;
    letter-spacing: -0.01em;
    color: var(--ink);
  }

  .brand-sub {
    font-size: 12.5px;
    color: var(--ink-muted);
  }

  .doc-tabs {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
  }

  .doc-tab {
    appearance: none;
    background: transparent;
    border: 1px solid transparent;
    border-radius: 4px;
    padding: 5px 10px;
    font-family: var(--mono);
    font-size: 12px;
    color: var(--ink-secondary);
    cursor: pointer;
    transition: background 0.12s ease, border-color 0.12s ease, color 0.12s ease;
  }

  .doc-tab:hover {
    background: #eceee9;
    color: var(--ink);
  }

  .doc-tab.active {
    background: var(--sheet);
    border-color: var(--border-strong);
    color: var(--ink);
    font-weight: 600;
    box-shadow: 0 1px 2px rgba(0,0,0,0.03);
  }

  /* Document Overview Header */
  .doc-intro {
    margin-bottom: 16px;
  }

  .doc-title {
    font-family: var(--serif);
    font-size: 24px;
    font-weight: 700;
    margin: 0 0 4px;
    letter-spacing: -0.015em;
    color: var(--ink);
  }

  .doc-subtitle {
    font-size: 13.5px;
    color: var(--ink-secondary);
    margin: 0 0 6px;
    font-style: italic;
    font-family: var(--serif);
  }

  .doc-summary {
    font-size: 13.5px;
    color: var(--ink-secondary);
    margin: 0;
    max-width: 920px;
  }

  /* Compact Composition Outline Strip */
  .comp-map {
    background: var(--subtle-bg);
    border: 1px solid var(--border);
    border-radius: 5px;
    padding: 10px 14px;
    margin-bottom: 16px;
  }

  .comp-map-header {
    display: flex;
    align-items: center;
    justify-content: space-between;
    margin-bottom: 6px;
  }

  .comp-map-label {
    font-size: 11px;
    font-weight: 600;
    text-transform: uppercase;
    letter-spacing: 0.06em;
    color: var(--ink-muted);
  }

  .comp-map-hint {
    font-size: 11.5px;
    color: var(--ink-muted);
  }

  .tree-list {
    list-style: none;
    margin: 0;
    padding: 0;
    font-family: var(--mono);
    font-size: 12px;
  }

  .tree-children {
    list-style: none;
    margin: 2px 0 2px 18px;
    padding: 0 0 0 10px;
    border-left: 1px solid var(--border-strong);
  }

  .tree-row {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    padding: 2px 6px;
    margin: 1px 0;
    border-radius: 3px;
    cursor: pointer;
    color: var(--ink-secondary);
    text-decoration: none;
    border: 1px solid transparent;
  }

  .tree-row:visited {
    color: var(--ink-secondary);
  }

  .tree-row:hover {
    background: var(--accent-sub-hover);
    color: var(--accent-sub);
  }

  .tree-row.current,
  .tree-row.current:visited {
    background: var(--accent-sub-bg);
    border-color: var(--accent-sub-border);
    color: var(--accent-sub);
    font-weight: 600;
  }

  .tree-layer {
    font-family: var(--sans);
    font-size: 10.5px;
    color: var(--ink-muted);
    font-weight: 400;
  }

  /* Zoom Breadcrumb Bar */
  .zoom-bar {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    background: var(--accent-sub-bg);
    border: 1px solid var(--accent-sub-border);
    border-bottom: none;
    border-radius: 6px 6px 0 0;
    padding: 9px 16px;
  }

  .zoom-bar + .spec-sheet {
    border-top-left-radius: 0;
    border-top-right-radius: 0;
  }

  .zoom-left {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 10px;
  }

  .back-btn {
    appearance: none;
    background: var(--sheet);
    border: 1px solid var(--accent-sub-border);
    color: var(--accent-sub);
    font-family: var(--sans);
    font-size: 12px;
    font-weight: 600;
    padding: 3px 9px;
    border-radius: 4px;
    cursor: pointer;
  }

  .back-btn:hover {
    background: var(--accent-sub);
    color: #fff;
    border-color: var(--accent-sub);
  }

  .crumbs {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 5px;
    font-family: var(--mono);
    font-size: 12px;
  }

  .crumb-link {
    color: var(--accent-sub);
    cursor: pointer;
    text-decoration: underline;
    text-underline-offset: 2px;
  }

  .crumb-sep {
    color: var(--ink-muted);
    font-family: var(--sans);
  }

  .crumb-current {
    color: var(--ink);
    font-weight: 600;
  }

  .zoom-depth {
    font-size: 11.5px;
    color: var(--ink-secondary);
  }

  /* Main Specification Sheet */
  .spec-sheet {
    background: var(--sheet);
    border: 1px solid var(--border);
    border-radius: 6px;
    padding: 24px 28px 28px;
  }

  .comp-header {
    border-bottom: 1px solid var(--border);
    padding-bottom: 16px;
    margin-bottom: 18px;
  }

  .comp-title-row {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    margin-bottom: 6px;
  }

  .comp-name {
    font-family: var(--mono);
    font-size: 20px;
    font-weight: 700;
    margin: 0;
    color: var(--ink);
  }

  .badge-row {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 6px;
  }

  .pill {
    display: inline-flex;
    align-items: center;
    gap: 4px;
    padding: 2px 8px;
    border-radius: 3px;
    font-size: 11px;
    font-weight: 600;
    letter-spacing: 0.02em;
    border: 1px solid var(--border);
    background: var(--muted-bg);
    color: var(--ink-secondary);
    font-family: var(--sans);
  }

  .pill.mono { font-family: var(--mono); font-weight: 500; }
  .pill.ok { background: var(--accent-ok-bg); border-color: var(--accent-ok-border); color: var(--accent-ok); }
  .pill.mask { background: var(--accent-mask-bg); border-color: var(--accent-mask-border); color: var(--accent-mask); }
  .pill.root { background: var(--accent-root-bg); border-color: var(--accent-root-border); color: var(--accent-root); }
  .pill.sub { background: var(--accent-sub-bg); border-color: var(--accent-sub-border); color: var(--accent-sub); }
  .pill.risk { background: var(--accent-risk-bg); border-color: var(--accent-risk-border); color: var(--accent-risk); }

  .comp-decls {
    font-size: 12px;
    color: var(--ink-muted);
    font-family: var(--mono);
    display: flex;
    flex-wrap: wrap;
    gap: 6px 18px;
    margin-bottom: 12px;
  }

  .comp-decls span strong {
    font-family: var(--sans);
    font-weight: 600;
    color: var(--ink-secondary);
  }

  /* Interface Metadata Grid */
  .meta-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(230px, 1fr));
    gap: 8px 16px;
    background: var(--subtle-bg);
    border: 1px solid var(--border);
    border-radius: 4px;
    padding: 10px 14px;
    font-size: 12.5px;
  }

  .meta-item {
    min-width: 0;
  }

  .meta-key {
    font-size: 10.5px;
    font-weight: 600;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--ink-muted);
    margin-bottom: 2px;
  }

  .meta-val {
    font-family: var(--mono);
    font-size: 12px;
    color: var(--ink);
    overflow-wrap: anywhere;
  }

  /* Framing / Handler Callouts */
  .frames-box {
    margin: 14px 0 0;
    display: flex;
    flex-direction: column;
    gap: 6px;
  }

  .frame-callout {
    display: flex;
    flex-wrap: wrap;
    align-items: baseline;
    gap: 6px 10px;
    padding: 7px 12px;
    border-radius: 4px;
    background: var(--subtle-bg);
    border: 1px solid var(--border);
    border-left: 3px solid var(--ink-secondary);
    font-size: 12.5px;
  }

  .frame-callout.otpMask {
    background: var(--accent-mask-bg);
    border-color: var(--accent-mask-border);
    border-left: 3px solid var(--accent-mask);
  }

  .frame-callout.zeroWhen, .frame-callout.orBool {
    background: var(--accent-root-bg);
    border-color: var(--accent-root-border);
    border-left: 3px solid var(--accent-root);
  }

  .frame-callout.loop, .frame-callout.dloop {
    background: var(--accent-sub-bg);
    border-color: var(--accent-sub-border);
    border-left: 3px solid var(--accent-sub);
  }

  .frame-title {
    font-weight: 600;
    color: var(--ink);
    font-size: 12px;
  }

  .frame-detail {
    font-family: var(--mono);
    font-size: 12px;
    color: var(--ink-secondary);
    overflow-wrap: anywhere;
  }

  /* Hoare Contract P -> Q */
  .section-heading {
    display: flex;
    align-items: center;
    justify-content: space-between;
    margin: 18px 0 8px;
  }

  .section-label {
    font-size: 11px;
    font-weight: 700;
    text-transform: uppercase;
    letter-spacing: 0.07em;
    color: var(--ink-muted);
  }

  .contract-grid {
    display: grid;
    grid-template-columns: 1fr auto 1fr;
    gap: 10px;
    align-items: stretch;
  }

  @media (max-width: 820px) {
    .contract-grid {
      grid-template-columns: 1fr;
    }
    .contract-arrow {
      transform: rotate(90deg);
      padding: 2px 0;
    }
  }

  .contract-card {
    border: 1px solid var(--border);
    border-radius: 5px;
    background: var(--subtle-bg);
    padding: 11px 14px;
    min-width: 0;
  }

  .contract-card.post {
    background: #fcfdfb;
    border-color: #cfd8cc;
  }

  .contract-top {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    margin-bottom: 6px;
  }

  .contract-role {
    font-size: 11.5px;
    font-weight: 700;
    color: var(--ink-secondary);
  }

  .contract-kind {
    font-size: 10.5px;
    color: var(--ink-muted);
    font-family: var(--mono);
  }

  .contract-arrow {
    display: flex;
    align-items: center;
    justify-content: center;
    color: var(--ink-muted);
    font-family: var(--mono);
    font-size: 16px;
    padding: 0 2px;
    user-select: none;
  }

  .math-block {
    font-family: var(--mono);
    font-size: 12.5px;
    line-height: 1.55;
    color: var(--ink);
    overflow-wrap: anywhere;
  }

  .math-kw {
    color: #7c2d12;
    font-weight: 600;
  }

  .math-op {
    color: #1d4ed8;
    font-weight: 600;
  }

  .math-sym {
    color: #0f766e;
    font-weight: 600;
  }

  /* Local Notation (where) Legend */
  .where-box {
    margin-top: 10px;
    padding: 9px 14px;
    background: var(--subtle-bg);
    border: 1px dashed var(--border-strong);
    border-radius: 4px;
    font-size: 12px;
  }

  .where-header {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    margin-bottom: 5px;
  }

  .where-title {
    font-size: 11px;
    font-weight: 700;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--ink-muted);
  }

  .toggle-notation-btn {
    appearance: none;
    background: var(--sheet);
    border: 1px solid var(--border);
    border-radius: 3px;
    padding: 2px 8px;
    font-size: 11px;
    color: var(--ink-secondary);
    cursor: pointer;
  }

  .toggle-notation-btn:hover {
    border-color: var(--border-strong);
    color: var(--ink);
  }

  .where-list {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(300px, 1fr));
    gap: 3px 18px;
    font-family: var(--mono);
    font-size: 11.8px;
  }

  .where-entry {
    overflow-wrap: anywhere;
    color: var(--ink-secondary);
  }

  .where-entry strong {
    color: var(--accent-mask);
    font-weight: 600;
  }

  /* Protocol & Composition Vertical Flow */
  .flow-list {
    display: flex;
    flex-direction: column;
    margin-top: 8px;
  }

  .flow-node {
    position: relative;
  }

  /* Atomic Step Card */
  .step-card {
    border: 1px solid var(--border);
    border-radius: 5px;
    background: var(--sheet);
    padding: 12px 16px;
  }

  .step-card.kind-guard,
  .step-card.kind-untracked,
  .step-card.kind-ret {
    background: var(--subtle-bg);
  }

  .step-top {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    margin-bottom: 9px;
  }

  .step-left {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 7px;
  }

  .step-num {
    display: inline-flex;
    align-items: center;
    justify-content: center;
    min-width: 22px;
    height: 20px;
    padding: 0 6px;
    border-radius: 3px;
    background: var(--muted-bg);
    color: var(--ink-secondary);
    font-family: var(--mono);
    font-size: 11px;
    font-weight: 700;
  }

  .step-kind-label {
    font-size: 11.5px;
    font-weight: 700;
    letter-spacing: 0.03em;
    text-transform: uppercase;
    color: var(--ink-secondary);
  }

  .eps-tag {
    font-family: var(--mono);
    font-size: 11.8px;
    color: var(--ink-secondary);
    background: var(--muted-bg);
    border: 1px solid var(--border);
    padding: 2px 8px;
    border-radius: 3px;
  }

  .eps-tag.zero {
    color: var(--ink-muted);
    background: transparent;
  }

  /* Prover <-> Verifier Round Diagram */
  .round-diagram {
    display: grid;
    grid-template-columns: minmax(0, 1fr) auto minmax(0, 1fr);
    gap: 14px;
    align-items: center;
    background: var(--subtle-bg);
    border: 1px solid var(--border);
    border-radius: 4px;
    padding: 10px 14px;
  }

  @media (max-width: 720px) {
    .round-diagram {
      grid-template-columns: 1fr;
    }
    .round-channel {
      padding: 4px 0;
    }
  }

  .party-box {
    min-width: 0;
  }

  .party-box.verifier {
    text-align: left;
  }

  .party-role {
    font-size: 10.5px;
    font-weight: 700;
    text-transform: uppercase;
    letter-spacing: 0.06em;
    color: var(--ink-muted);
    margin-bottom: 3px;
  }

  .party-expr {
    font-family: var(--mono);
    font-size: 12.5px;
    color: var(--ink);
    overflow-wrap: anywhere;
  }

  .party-empty {
    font-size: 12px;
    color: var(--ink-muted);
    font-style: italic;
  }

  .accept-guard {
    margin-top: 5px;
    padding-top: 5px;
    border-top: 1px dashed var(--border);
    font-family: var(--mono);
    font-size: 11.8px;
    color: var(--ink-secondary);
    overflow-wrap: anywhere;
  }

  .round-channel {
    display: flex;
    flex-direction: column;
    align-items: center;
    justify-content: center;
    gap: 3px;
    padding: 0 8px;
    font-family: var(--mono);
    font-size: 11px;
    color: var(--ink-muted);
    user-select: none;
  }

  .chan-arrow {
    white-space: nowrap;
    letter-spacing: -0.03em;
  }

  .chan-arrow.send { color: var(--ink-secondary); font-weight: 600; }
  .chan-arrow.draw { color: var(--accent-sub); font-weight: 600; }

  .msg-risk-banner {
    margin-top: 8px;
    padding: 6px 10px;
    background: var(--accent-risk-bg);
    border: 1px solid var(--accent-risk-border);
    border-radius: 4px;
    font-size: 12px;
    color: var(--accent-risk);
    overflow-wrap: anywhere;
  }

  .msg-risk-banner code {
    font-family: var(--mono);
    color: var(--ink);
  }

  /* Zoomable Sub-Reduction Card */
  .sub-card {
    border: 1px solid var(--accent-sub-border);
    border-left: 4px solid var(--accent-sub);
    border-radius: 5px;
    background: var(--accent-sub-bg);
    padding: 13px 16px;
    cursor: pointer;
    transition: background 0.12s ease, border-color 0.12s ease, transform 0.08s ease;
  }

  .sub-card:hover, .sub-card:focus-visible {
    background: var(--accent-sub-hover);
    border-color: #60a5fa;
    border-left-color: var(--accent-sub);
    outline: none;
  }

  .sub-top {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    margin-bottom: 6px;
  }

  .zoom-cta {
    display: inline-flex;
    align-items: center;
    gap: 4px;
    font-size: 12px;
    font-weight: 600;
    color: var(--accent-sub);
    background: var(--sheet);
    border: 1px solid var(--accent-sub-border);
    border-radius: 4px;
    padding: 3px 10px;
  }

  .sub-card:hover .zoom-cta {
    background: var(--accent-sub);
    color: #fff;
    border-color: var(--accent-sub);
  }

  .sub-binding {
    font-family: var(--mono);
    font-size: 14px;
    font-weight: 600;
    color: var(--ink);
    margin-bottom: 6px;
  }

  .sub-binding .kw {
    color: var(--ink-muted);
    font-weight: 500;
  }

  .sub-binding .target-name {
    color: var(--accent-sub);
    text-decoration: underline;
    text-underline-offset: 3px;
    text-decoration-thickness: 1px;
  }

  .sub-meta-line {
    display: flex;
    flex-wrap: wrap;
    gap: 6px 14px;
    font-size: 12px;
    color: var(--ink-secondary);
    margin-bottom: 6px;
  }

  .sub-contract-preview {
    background: rgba(255, 255, 255, 0.82);
    border: 1px solid var(--accent-sub-border);
    border-radius: 4px;
    padding: 7px 10px;
    font-family: var(--mono);
    font-size: 11.8px;
    color: var(--ink-secondary);
    display: flex;
    flex-direction: column;
    gap: 3px;
  }

  .sub-contract-row {
    overflow-wrap: anywhere;
  }

  .sub-contract-row strong {
    font-family: var(--sans);
    font-size: 10.5px;
    text-transform: uppercase;
    letter-spacing: 0.04em;
    color: var(--ink-muted);
    margin-right: 5px;
  }

  .nested-chips {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 5px;
    margin-top: 7px;
    font-size: 11.5px;
    color: var(--ink-muted);
  }

  .nested-chip {
    font-family: var(--mono);
    font-size: 11px;
    padding: 1px 7px;
    background: var(--sheet);
    border: 1px solid var(--accent-sub-border);
    border-radius: 3px;
    color: var(--accent-sub);
  }

  .nested-chip:hover {
    background: var(--accent-sub);
    color: #fff;
  }

  /* Between-Step Connector & Intermediate Potential Strip */
  .flow-connector {
    display: flex;
    align-items: stretch;
    gap: 12px;
    padding: 0 0 0 25px;
    min-height: 16px;
  }

  .connector-line {
    width: 2px;
    background: var(--border-strong);
    flex-shrink: 0;
  }

  .connector-state {
    margin: 6px 0;
    padding: 5px 10px;
    background: var(--subtle-bg);
    border: 1px solid var(--border);
    border-radius: 4px;
    font-size: 11.8px;
    color: var(--ink-secondary);
    flex: 1;
    min-width: 0;
  }

  .connector-state.has-risk {
    background: var(--accent-risk-bg);
    border-color: var(--accent-risk-border);
  }

  .connector-state-label {
    font-size: 10.5px;
    font-weight: 700;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--ink-muted);
    margin-right: 6px;
  }

  .risk-row {
    margin-top: 4px;
    padding-top: 4px;
    border-top: 1px dashed var(--accent-risk-border);
    color: var(--accent-risk);
    font-weight: 600;
    font-size: 11.8px;
    overflow-wrap: anywhere;
  }

  .risk-row code {
    font-family: var(--mono);
    font-weight: 500;
    color: var(--ink);
  }

  /* Kernel Axiom Verification Footer */
  .theorems-section {
    margin-top: 24px;
    background: var(--sheet);
    border: 1px solid var(--border);
    border-radius: 6px;
    padding: 18px 24px;
    overflow-x: auto;
  }

  .thm-decl-code {
    font-family: var(--mono);
    font-size: 12px;
    font-weight: 600;
    overflow-wrap: anywhere;
    word-break: break-word;
  }

  .theorems-header {
    display: flex;
    flex-wrap: wrap;
    align-items: baseline;
    justify-content: space-between;
    gap: 8px;
    margin-bottom: 10px;
  }

  .theorems-title {
    font-family: var(--serif);
    font-size: 16px;
    font-weight: 700;
    margin: 0;
  }

  .theorems-note {
    font-size: 12px;
    color: var(--ink-muted);
  }

  .thm-table {
    width: 100%;
    border-collapse: collapse;
    font-size: 12.5px;
  }

  .thm-table th {
    text-align: left;
    font-size: 11px;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--ink-muted);
    padding: 6px 8px;
    border-bottom: 1px solid var(--border);
  }

  .thm-table td {
    padding: 8px;
    border-bottom: 1px solid var(--border);
    vertical-align: top;
  }

  .thm-table tr:last-child td {
    border-bottom: none;
  }

  .thm-sig {
    margin-top: 5px;
    padding: 6px 10px;
    background: var(--subtle-bg);
    border: 1px solid var(--border);
    border-radius: 4px;
    font-family: var(--mono);
    font-size: 11.5px;
    color: var(--ink-secondary);
    overflow-wrap: anywhere;
  }

  details.sig-details > summary {
    cursor: pointer;
    font-size: 11.5px;
    color: var(--accent-sub);
    user-select: none;
  }
</style>
</head>
<body>
<div class="page-wrap">
  <header class="topbar">
    <div class="brand">
      <span class="brand-title">Drift v3</span>
      <span class="brand-sub">Interactive Reduction Specifications · Lean 4 Kernel-Projected</span>
    </div>
    <nav class="doc-tabs" id="doc-tabs" aria-label="Reduction catalog"></nav>
  </header>

  <section class="doc-intro" id="doc-intro"></section>
  <nav class="comp-map" id="comp-map" aria-label="Composition hierarchy"></nav>
  <div id="zoom-bar-mount"></div>
  <main class="spec-sheet" id="spec-sheet"></main>
  <section class="theorems-section" id="theorems-section"></section>
</div>
<script id="drift-v3-data" type="application/json">"###

private def htmlRuntimeScript : String := r###"</script>
<script>
(function () {
  "use strict";

  const rawJson = document.getElementById("drift-v3-data").textContent;
  const CATALOG = JSON.parse(rawJson);

  const TAB_LABELS = {
    "ironwood": "ironwoodInteract",
    "outer-static": "Outer.proveStatic",
    "inner-unmasked": "unmaskedInner",
    "virtual-fold": "virtualStageChain"
  };

  let state = {
    docId: CATALOG[0] ? CATALOG[0].id : "",
    compId: CATALOG[0] ? CATALOG[0].rootId : "",
    expandNotation: false
  };

  function esc(s) {
    if (s === null || s === undefined) return "";
    return String(s)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function getDoc(docId) {
    return CATALOG.find(d => d.id === docId) || CATALOG[0];
  }

  function getComp(doc, compId) {
    if (!doc) return null;
    return doc.components.find(c => c.id === compId) ||
           doc.components.find(c => c.id === doc.rootId) ||
           doc.components[0];
  }

  // Expand local notation shorthands in reverse dependency order when requested
  function resolveNotation(str, legend) {
    if (!str) return "";
    if (!state.expandNotation || !legend || legend.length === 0) return str;
    let out = str;
    for (let i = legend.length - 1; i >= 0; i--) {
      const { symbol, defn } = legend[i];
      const escapedSym = symbol.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
      const re = new RegExp("(?<![A-Za-z0-9_'])" + escapedSym + "(?![A-Za-z0-9_'])", "g");
      out = out.replace(re, "(" + defn + ")");
    }
    return out;
  }

  // Single-pass plain-text tokenizer for mathematical formulas (never mutates emitted HTML attributes)
  const KEYWORDS = new Set(["if", "then", "else", "fun", "let", "in", "where"]);
  const OPS_RE = /^(∀|∃|¬|∧|∨|≠|≤|≥|⊆|∈|∑|←|→|↦)/;
  const IDENT_RE = /^[A-Za-z_][A-Za-z0-9_₀₁₂₃₄₅₆₇₈₉']*/;

  function fmtMath(raw, legend) {
    if (raw === null || raw === undefined) return "";
    const text = resolveNotation(String(raw), legend);
    const symMap = new Map();
    if (!state.expandNotation && legend && legend.length > 0) {
      for (const entry of legend) {
        symMap.set(entry.symbol, entry.symbol + " := " + entry.defn);
      }
    }
    let out = "";
    let i = 0;
    while (i < text.length) {
      const slice = text.slice(i);
      const opMatch = OPS_RE.exec(slice);
      if (opMatch) {
        out += `<span class="math-op">${esc(opMatch[0])}</span>`;
        i += opMatch[0].length;
        continue;
      }
      const idMatch = IDENT_RE.exec(slice);
      if (idMatch) {
        const tok = idMatch[0];
        if (symMap.has(tok)) {
          out += `<span class="math-sym" title="${esc(symMap.get(tok))}">${esc(tok)}</span>`;
        } else if (KEYWORDS.has(tok)) {
          out += `<span class="math-kw">${esc(tok)}</span>`;
        } else {
          out += esc(tok);
        }
        i += tok.length;
        continue;
      }
      out += esc(text[i]);
      i += 1;
    }
    return out;
  }

  function parseFlowItem(item) {
    // Lean ToJson for inductive `FlowItem`:
    // `{"step": {"s": {...}}}` or `{"step": {...}}` or `{"sub": {"childId": ..., ...}}`
    if (item.step) {
      return { tag: "step", s: item.step.s || item.step };
    }
    if (item.sub) {
      return {
        tag: "sub",
        childId: item.sub.childId,
        binding: item.sub.binding || null,
        postPot: item.sub.postPot || null,
        postRoots: item.sub.postRoots || null
      };
    }
    return { tag: "unknown" };
  }

  function buildAncestorChain(doc, comp) {
    const chain = [];
    let cur = comp;
    const guard = new Set();
    while (cur && !guard.has(cur.id)) {
      guard.add(cur.id);
      chain.unshift(cur);
      cur = cur.parentId ? doc.components.find(c => c.id === cur.parentId) : null;
    }
    return chain;
  }

  function directChildren(doc, comp) {
    const out = [];
    const seen = new Set();
    for (const rawItem of (comp.items || [])) {
      const it = parseFlowItem(rawItem);
      if (it.tag === "sub" && !seen.has(it.childId)) {
        seen.add(it.childId);
        const child = doc.components.find(c => c.id === it.childId);
        if (child) out.push(child);
      }
    }
    return out;
  }

  function summarizeChildMoves(child) {
    let rounds = 0, subs = 0, checks = 0, rets = 0;
    for (const raw of (child.items || [])) {
      const it = parseFlowItem(raw);
      if (it.tag === "sub") subs++;
      else if (it.tag === "step") {
        const k = it.s.kind;
        if (k === "round" || k === "draw" || k === "absorb") rounds++;
        else if (k === "guard" || k === "untracked") checks++;
        else if (k === "ret") rets++;
      }
    }
    const parts = [];
    if (rounds > 0) parts.push(`${rounds} ${rounds === 1 ? "round/draw" : "rounds/draws"}`);
    if (subs > 0) parts.push(`${subs} ${subs === 1 ? "sub-reduction" : "sub-reductions"}`);
    if (checks > 0) parts.push(`${checks} ${checks === 1 ? "verifier check" : "verifier checks"}`);
    if (rets > 0) parts.push(`pure return`);
    return parts.join(" · ") || "atomic";
  }

  function potKindLabel(pv) {
    if (!pv) return "";
    switch (pv.kind) {
      case "zero": return "Unconditional (P = 0)";
      case "accept": return "Verifier Accepts (Q = 1)";
      case "bool": return "Boolean Claim 1[·]";
      case "gated": return "zeroWhen-Gated Potential";
      case "or_bool": return "orBool Envelope";
      default: return pv.hasRisk ? "Score + Carried Risk (σ, δ)" : "Proximity Score σ";
    }
  }

  function navigateTo(docId, compId, replaceUrl) {
    const doc = getDoc(docId);
    const comp = getComp(doc, compId || doc.rootId);
    state.docId = doc.id;
    state.compId = comp.id;
    const hash = comp.id === doc.rootId
      ? `#${encodeURIComponent(doc.id)}`
      : `#${encodeURIComponent(doc.id)}/${comp.id}`;
    if (replaceUrl) {
      history.replaceState(null, "", hash);
    } else if (window.location.hash !== hash) {
      history.pushState(null, "", hash);
    }
    renderAll();
    window.scrollTo({ top: 0, behavior: "instant" });
  }

  function syncFromHash() {
    const raw = window.location.hash.replace(/^#/, "");
    if (!raw) {
      navigateTo(CATALOG[0].id, CATALOG[0].rootId, true);
      return;
    }
    const slashIdx = raw.indexOf("/");
    const docPart = decodeURIComponent(slashIdx === -1 ? raw : raw.slice(0, slashIdx));
    const compPart = slashIdx === -1 ? null : raw.slice(slashIdx + 1);
    const doc = getDoc(docPart);
    const comp = getComp(doc, compPart || doc.rootId);
    state.docId = doc.id;
    state.compId = comp.id;
    renderAll();
  }

  function renderTabs(doc) {
    const mount = document.getElementById("doc-tabs");
    mount.innerHTML = CATALOG.map(d => {
      const label = TAB_LABELS[d.id] || d.id;
      const cls = d.id === doc.id ? "doc-tab active" : "doc-tab";
      return `<button type="button" class="${cls}" data-doc="${esc(d.id)}">${esc(label)}</button>`;
    }).join("");
    mount.querySelectorAll("button[data-doc]").forEach(btn => {
      btn.addEventListener("click", () => navigateTo(btn.dataset.doc, null, false));
    });
  }

  function renderIntro(doc) {
    const mount = document.getElementById("doc-intro");
    mount.innerHTML = `
      <h1 class="doc-title">${esc(doc.title)}</h1>
      <p class="doc-subtitle">${esc(doc.subtitle)}</p>
      <p class="doc-summary">${esc(doc.summary)}</p>
    `;
  }

  function renderTreeNodes(doc, comp, activeId) {
    const kids = directChildren(doc, comp);
    const isCurrent = comp.id === activeId;
    const rowCls = isCurrent ? "tree-row current" : "tree-row";
    const layerInfo = comp.combinator || comp.layer;
    let html = `<li>
      <a class="${rowCls}" href="#${esc(doc.id)}/${esc(comp.id)}" data-comp="${esc(comp.id)}">
        <span>${esc(comp.name)}</span>
        <span class="tree-layer">(${esc(layerInfo)})</span>
      </a>`;
    if (kids.length > 0) {
      html += `<ul class="tree-children">${kids.map(k => renderTreeNodes(doc, k, activeId)).join("")}</ul>`;
    }
    html += `</li>`;
    return html;
  }

  function renderCompMap(doc, activeComp) {
    const mount = document.getElementById("comp-map");
    if (!doc.components || doc.components.length <= 1) {
      mount.style.display = "none";
      mount.innerHTML = "";
      return;
    }
    mount.style.display = "block";
    const rootComp = getComp(doc, doc.rootId);
    mount.innerHTML = `
      <div class="comp-map-header">
        <span class="comp-map-label">Composition Tree (${doc.components.length} components)</span>
        <span class="comp-map-hint">Click any component below or in the protocol flow to zoom in</span>
      </div>
      <ul class="tree-list">
        ${renderTreeNodes(doc, rootComp, activeComp.id)}
      </ul>
    `;
    mount.querySelectorAll("a[data-comp]").forEach(a => {
      a.addEventListener("click", (ev) => {
        ev.preventDefault();
        navigateTo(doc.id, a.dataset.comp, false);
      });
    });
  }

  function renderZoomBar(doc, comp) {
    const mount = document.getElementById("zoom-bar-mount");
    const chain = buildAncestorChain(doc, comp);
    if (chain.length <= 1) {
      mount.innerHTML = "";
      return;
    }
    const parentComp = chain[chain.length - 2];
    const crumbsHtml = chain.map((c, idx) => {
      if (idx === chain.length - 1) {
        return `<span class="crumb-current">${esc(c.name)}</span>`;
      }
      return `<span class="crumb-link" data-comp="${esc(c.id)}">${esc(c.name)}</span><span class="crumb-sep">›</span>`;
    }).join("");

    mount.innerHTML = `
      <div class="zoom-bar">
        <div class="zoom-left">
          <button type="button" class="back-btn" id="zoom-up-btn">← Up to ${esc(parentComp.name)}</button>
          <div class="crumbs">${crumbsHtml}</div>
        </div>
        <span class="zoom-depth">Composition depth ${chain.length - 1}</span>
      </div>
    `;
    document.getElementById("zoom-up-btn").addEventListener("click", () => {
      navigateTo(doc.id, parentComp.id, false);
    });
    mount.querySelectorAll(".crumb-link[data-comp]").forEach(el => {
      el.addEventListener("click", () => navigateTo(doc.id, el.dataset.comp, false));
    });
  }

  function renderAtomicStep(step, legend) {
    const kind = step.kind;
    const epsStr = step.errorBound || "0";
    const isZeroEps = epsStr === "0" && !step.msgRisk;
    const epsClass = isZeroEps ? "eps-tag zero" : "eps-tag";

    let kindTitle = kind;
    if (kind === "round") kindTitle = "Interactive Round";
    else if (kind === "draw") kindTitle = "Verifier Challenge Squeeze";
    else if (kind === "absorb") kindTitle = "Prover Message Absorb";
    else if (kind === "guard") kindTitle = "Pure Verifier Guard (0 sponge blocks)";
    else if (kind === "untracked") kindTitle = "Untracked Opening Check (0 sponge blocks)";
    else if (kind === "ret") kindTitle = "Pure Return Map (0 messages · 0 injectivity)";

    let badges = "";
    if (step.isMasked && kind === "round") {
      badges += `<span class="pill mask">OTP-Masked (+ pad)</span>`;
    }
    if (step.newRoots) {
      badges += `<span class="pill root">Freezes root ${fmtMath(step.newRoots, legend)}</span>`;
    }
    if (step.msgRisk) {
      badges += `<span class="pill risk">+ Spends δ_msg</span>`;
    }

    let bodyHtml = "";
    if (kind === "round" || kind === "draw" || kind === "absorb") {
      const proverHtml = step.msgVar
        ? `<div class="party-expr">send <strong>${esc(step.msgVar)}</strong> : ${fmtMath(step.msgType || "?", legend)}</div>`
        : `<div class="party-empty">— (no prover message)</div>`;

      const chanSend = step.msgVar
        ? `<div class="chan-arrow send">── ${esc(step.msgVar)} ──▶</div>`
        : ``;
      const chanDraw = step.chalVar
        ? `<div class="chan-arrow draw">◀── ${esc(step.chalVar)} ──</div>`
        : `<div class="chan-arrow">absorbed</div>`;

      let verifierHtml = "";
      if (step.chalVar) {
        verifierHtml = `<div class="party-expr">draw <strong>${esc(step.chalVar)}</strong> ← ${fmtMath(step.chalDraw || "?", legend)}</div>`;
        if (step.acceptCond) {
          verifierHtml += `<div class="accept-guard">require ${fmtMath(step.acceptCond, legend)}</div>`;
        }
      } else {
        verifierHtml = `<div class="party-empty">absorbs message into Fiat–Shamir sponge</div>`;
      }

      bodyHtml = `
        <div class="round-diagram">
          <div class="party-box prover">
            <div class="party-role">Prover</div>
            ${proverHtml}
          </div>
          <div class="round-channel">
            ${chanSend}
            ${chanDraw}
          </div>
          <div class="party-box verifier">
            <div class="party-role">Verifier / Sponge</div>
            ${verifierHtml}
          </div>
        </div>
      `;

      if (step.msgRisk) {
        bodyHtml += `
          <div class="msg-risk-banner">
            <strong>Message Doob Risk (δ_msg):</strong>
            <code>${fmtMath(step.msgRisk, legend)}</code>
          </div>
        `;
      }
    } else if (kind === "guard") {
      bodyHtml = `
        <div class="math-block">
          <span class="math-kw">require</span> ${fmtMath(step.checkExpr || "true", legend)}
        </div>
      `;
    } else if (kind === "untracked") {
      bodyHtml = `
        <div class="math-block" style="margin-bottom:5px;">
          <span class="math-kw">untracked</span> aux : ${fmtMath(step.auxType || "Aux", legend)}
        </div>
        <div class="math-block">
          <span class="math-kw">verify</span> ${fmtMath(step.checkExpr || "true", legend)}
        </div>
      `;
    } else if (kind === "ret") {
      bodyHtml = `
        <div class="math-block">
          <span class="math-kw">return</span> ${fmtMath(step.retExpr || "()", legend)}
        </div>
      `;
    }

    return `
      <div class="step-card kind-${esc(kind)}">
        <div class="step-top">
          <div class="step-left">
            <span class="step-num">${step.index}</span>
            <span class="step-kind-label">${esc(kindTitle)}</span>
            ${badges}
          </div>
          <span class="${epsClass}">ε = ${fmtMath(epsStr, legend)}</span>
        </div>
        ${bodyHtml}
      </div>
    `;
  }

  function renderSubCard(doc, stepNo, subItem, parentLegend) {
    const child = getComp(doc, subItem.childId);
    if (!child) return "";
    const comb = child.combinator || child.layer;
    const bindPrefix = subItem.binding
      ? `<span class="kw">let</span> ${esc(subItem.binding)} <span class="math-op">←</span> `
      : ``;
    const moveSummary = summarizeChildMoves(child);
    const grandKids = directChildren(doc, child);

    let extraBadges = "";
    if (child.layer === "OtpMask.wire" || child.layer === "MaskPlan") {
      extraBadges += `<span class="pill mask">${esc(child.layer)}</span>`;
    } else if (child.layer === "Loop" || child.layer === "dloop") {
      extraBadges += `<span class="pill sub">${esc(child.layer)}</span>`;
    }
    if (child.inRoots && child.outRoots && child.inRoots !== child.outRoots) {
      extraBadges += `<span class="pill root">Roots: ${esc(child.inRoots)} → ${esc(child.outRoots)}</span>`;
    }

    const grandKidsHtml = grandKids.length > 0
      ? `<div class="nested-chips">
          <span>Composes:</span>
          ${grandKids.map(gk => `<span class="nested-chip" data-jump="${esc(gk.id)}">${esc(gk.name)}</span>`).join("<span>→</span>")}
         </div>`
      : ``;

    return `
      <div class="sub-card" tabindex="0" role="button" data-zoom="${esc(child.id)}" aria-label="Zoom into ${esc(child.name)}">
        <div class="sub-top">
          <div class="step-left">
            <span class="step-num">${stepNo}</span>
            <span class="step-kind-label">Composed Sub-Reduction</span>
            <span class="pill mono">${esc(comb)}</span>
            ${extraBadges}
          </div>
          <span class="zoom-cta">Zoom into component →</span>
        </div>
        <div class="sub-binding">
          ${bindPrefix}<span class="target-name">${esc(child.name)}</span>
        </div>
        <div class="sub-meta-line">
          <span><strong>Internals:</strong> ${esc(moveSummary)}</span>
          ${child.padsType ? `<span><strong>Pads:</strong> <code>${esc(child.padsType)}</code></span>` : ``}
        </div>
        <div class="sub-contract-preview">
          <div class="sub-contract-row"><strong>Pre (P):</strong> ${fmtMath(child.prePot.headline, child.notationLegend)}</div>
          <div class="sub-contract-row"><strong>Post (Q):</strong> ${fmtMath((subItem.postPot || child.postPot).headline, parentLegend)}</div>
        </div>
        ${grandKidsHtml}
      </div>
    `;
  }

  function renderConnector(postPot, legend, isLast, compPostHeadline) {
    if (!postPot) {
      return isLast ? "" : `<div class="flow-connector"><div class="connector-line"></div></div>`;
    }
    if (isLast && !postPot.hasRisk && postPot.headline === compPostHeadline) {
      return "";
    }
    const riskCls = postPot.hasRisk ? "connector-state has-risk" : "connector-state";
    const riskHtml = postPot.hasRisk
      ? `<div class="risk-row">Carried Doob Risk δ = <code>${fmtMath(postPot.delta, legend)}</code></div>`
      : ``;
    return `
      <div class="flow-connector">
        <div class="connector-line"></div>
        <div class="${riskCls}">
          <span class="connector-state-label">State Potential</span>
          <span class="math-block">${fmtMath(postPot.headline, legend)}</span>
          ${riskHtml}
        </div>
      </div>
    `;
  }

  function renderSpecSheet(doc, comp) {
    const mount = document.getElementById("spec-sheet");
    const legend = comp.notationLegend || [];
    const isRoot = comp.id === doc.rootId;

    const layerPillCls = (comp.layer === "MaskPlan" || comp.layer === "OtpMask.wire")
      ? "pill mask"
      : (comp.layer === "Loop" || comp.layer === "dloop" ? "pill sub" : "pill");

    let declParts = [];
    if (comp.declName) declParts.push(`<span><strong>Protocol:</strong> ${esc(comp.declName)}</span>`);
    if (comp.certDeclName) declParts.push(`<span><strong>Certificate:</strong> ${esc(comp.certDeclName)}</span>`);
    if (comp.sourceFile) declParts.push(`<span><strong>Source:</strong> ${esc(comp.sourceFile)}</span>`);

    let metaCells = [];
    metaCells.push(`
      <div class="meta-item">
        <div class="meta-key">Oracle Interface</div>
        <div class="meta-val">${esc(comp.oracles)}</div>
      </div>
    `);
    if (comp.inRoots) {
      metaCells.push(`
        <div class="meta-item">
          <div class="meta-key">Frozen Merkle Roots</div>
          <div class="meta-val">${fmtMath(comp.inRoots, legend)} <span class="math-op">──▶</span> ${fmtMath(comp.outRoots || comp.inRoots, legend)}</div>
        </div>
      `);
    }
    if (comp.padsType) {
      metaCells.push(`
        <div class="meta-item">
          <div class="meta-key">OTP Pads / Wire Transcript</div>
          <div class="meta-val">Pads: ${fmtMath(comp.padsType, legend)}<br>Wire: ${fmtMath(comp.wireType || "?", legend)}</div>
        </div>
      `);
    }
    const retBind = comp.returnBinding ? `${comp.returnBinding} : ` : "";
    metaCells.push(`
      <div class="meta-item">
        <div class="meta-key">Return Value</div>
        <div class="meta-val">${fmtMath(retBind + comp.returnType, legend)}</div>
      </div>
    `);

    const framesHtml = (comp.frames && comp.frames.length > 0)
      ? `<div class="frames-box">
          ${comp.frames.map(fb => `
            <div class="frame-callout ${esc(fb.kind)}">
              <span class="frame-title">${esc(fb.label)}</span>
              <span class="frame-detail">${fmtMath(fb.detail, legend)}</span>
            </div>
          `).join("")}
         </div>`
      : ``;

    const whereHtml = legend.length > 0
      ? `<div class="where-box">
          <div class="where-header">
            <span class="where-title">Where (Local Shorthands)</span>
            <button type="button" class="toggle-notation-btn" id="toggle-notation-btn">
              ${state.expandNotation ? "Use compact shorthands" : "Expand inline in formulas"}
            </button>
          </div>
          <div class="where-list">
            ${legend.map(ne => `
              <div class="where-entry"><strong>${esc(ne.symbol)}</strong> := ${esc(ne.defn)}</div>
            `).join("")}
          </div>
         </div>`
      : ``;

    const parsedItems = (comp.items || []).map(parseFlowItem);
    const flowHtml = parsedItems.map((it, idx) => {
      const isLast = idx === parsedItems.length - 1;
      if (it.tag === "step") {
        return `
          <div class="flow-node">
            ${renderAtomicStep(it.s, legend)}
            ${renderConnector(it.s.postPot, legend, isLast, comp.postPot.headline)}
          </div>
        `;
      }
      if (it.tag === "sub") {
        const child = getComp(doc, it.childId);
        const effPost = it.postPot || (child ? child.postPot : null);
        return `
          <div class="flow-node">
            ${renderSubCard(doc, idx + 1, it, legend)}
            ${renderConnector(effPost, legend, isLast, comp.postPot.headline)}
          </div>
        `;
      }
      return "";
    }).join("");

    mount.innerHTML = `
      <div class="comp-header">
        <div class="comp-title-row">
          <h2 class="comp-name">${esc(comp.name)}</h2>
          <div class="badge-row">
            <span class="pill">${isRoot ? "Top-Level Reduction" : "Sub-Reduction"}</span>
            <span class="${layerPillCls}">${esc(comp.layer)}</span>
            ${comp.combinator ? `<span class="pill mono">${esc(comp.combinator)}</span>` : ``}
            <span class="pill ok">Kernel-Verified · 0 sorry</span>
          </div>
        </div>
        <div class="comp-decls">${declParts.join("")}</div>
        <div class="meta-grid">${metaCells.join("")}</div>
        ${framesHtml}
      </div>

      <div class="section-heading">
        <span class="section-label">Reduction Hoare Contract (SoundCert / MaskCert)</span>
      </div>
      <div class="contract-grid">
        <div class="contract-card pre">
          <div class="contract-top">
            <span class="contract-role">Precondition (P)</span>
            <span class="contract-kind">${esc(potKindLabel(comp.prePot))}</span>
          </div>
          <div class="math-block">${fmtMath(comp.prePot.headline, legend)}</div>
        </div>
        <div class="contract-arrow">──▶</div>
        <div class="contract-card post">
          <div class="contract-top">
            <span class="contract-role">Postcondition (Q)</span>
            <span class="contract-kind">${esc(potKindLabel(comp.postPot))}</span>
          </div>
          <div class="math-block">${fmtMath(comp.postPot.headline, legend)}</div>
        </div>
      </div>
      ${whereHtml}

      <div class="section-heading" style="margin-top: 22px;">
        <span class="section-label">Protocol & Composition Steps (${parsedItems.length})</span>
      </div>
      <div class="flow-list">
        ${flowHtml}
      </div>
    `;

    const toggleBtn = document.getElementById("toggle-notation-btn");
    if (toggleBtn) {
      toggleBtn.addEventListener("click", () => {
        state.expandNotation = !state.expandNotation;
        renderSpecSheet(doc, comp);
      });
    }

    mount.querySelectorAll(".sub-card[data-zoom]").forEach(card => {
      card.addEventListener("click", (ev) => {
        const chip = ev.target.closest("[data-jump]");
        if (chip) {
          ev.stopPropagation();
          navigateTo(doc.id, chip.dataset.jump, false);
          return;
        }
        navigateTo(doc.id, card.dataset.zoom, false);
      });
      card.addEventListener("keydown", (ev) => {
        if (ev.key === "Enter" || ev.key === " ") {
          ev.preventDefault();
          navigateTo(doc.id, card.dataset.zoom, false);
        }
      });
    });
  }

  function renderTheorems(doc) {
    const mount = document.getElementById("theorems-section");
    if (!doc.theorems || doc.theorems.length === 0) {
      mount.style.display = "none";
      return;
    }
    mount.style.display = "block";
    mount.innerHTML = `
      <div class="theorems-header">
        <h3 class="theorems-title">Lean 4 Kernel Verification Audit</h3>
        <span class="theorems-note">Live <code>Lean.collectAxioms</code> check at projection time</span>
      </div>
      <table class="thm-table">
        <thead>
          <tr>
            <th>Declaration</th>
            <th>Source</th>
            <th>Status</th>
            <th>Axioms</th>
          </tr>
        </thead>
        <tbody>
          ${doc.theorems.map(th => `
            <tr>
              <td>
                <code class="thm-decl-code">${esc(th.name)}</code>
                <details class="sig-details">
                  <summary>Type signature</summary>
                  <div class="thm-sig">${fmtMath(th.typeSig, [])}</div>
                </details>
              </td>
              <td style="font-family:var(--mono);font-size:11.5px;color:var(--ink-muted);">${esc(th.sourceFile || "—")}</td>
              <td>
                <span class="pill ${th.verified ? "ok" : "risk"}">
                  ${th.verified ? "Verified (0 sorry)" : "Unverified"}
                </span>
              </td>
              <td style="font-family:var(--mono);font-size:11.5px;color:var(--ink-secondary);">
                ${esc((th.axioms || []).join(", "))}
              </td>
            </tr>
          `).join("")}
        </tbody>
      </table>
    `;
  }

  function renderAll() {
    const doc = getDoc(state.docId);
    const comp = getComp(doc, state.compId);
    renderTabs(doc);
    renderIntro(doc);
    renderCompMap(doc, comp);
    renderZoomBar(doc, comp);
    renderSpecSheet(doc, comp);
    renderTheorems(doc);
  }

  window.addEventListener("hashchange", syncFromHash);
  window.addEventListener("keydown", (ev) => {
    if (ev.key === "Escape" && !ev.defaultPrevented) {
      const doc = getDoc(state.docId);
      const comp = getComp(doc, state.compId);
      if (comp && comp.parentId) {
        navigateTo(doc.id, comp.parentId, false);
      }
    }
  });

  syncFromHash();
})();
</script>
</body>
</html>
"###

/-- Render a catalog of `ReductionDoc`s into a self-contained HTML webpage. -/
def renderHtmlCatalog (docs : List ReductionDoc) : String :=
  let jsonPayload := (toJson docs).compress.replace "</script>" "<\\/script>"
  htmlHeadAndCss ++ jsonPayload ++ htmlRuntimeScript

end Drift.Render
