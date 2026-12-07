import Drift.Render.IR

/-!
# Clean Markdown Renderer for Drift v3 Reductions (`Drift.Render.Markdown`)

Deterministically formats any `ReductionDoc` (and its zoomable `ComponentView` hierarchy)
as crisp, human-readable GitHub-Flavored Markdown.
-/

namespace Drift.Render

private def findComp? (doc : ReductionDoc) (cid : String) : Option ComponentView :=
  doc.components.find? (·.id == cid)

private def formatStepSummaryMd (s : AtomicStep) : String :=
  match s.kind with
  | "round" =>
      let mTxt := s!"Prover sends `{s.msgVar.getD "m"} : {s.msgType.getD "?"}`" ++
        (if s.isMasked then " *(OTP-masked)*" else "") ++
        (match s.newRoots with | some r => s!" **[freezes `{r}`]**" | none => "")
      let cTxt := s!"Verifier draws `{s.chalVar.getD "c"} ← {s.chalDraw.getD "?"}`" ++
        (match s.acceptCond with | some a => s!" | `{a}`" | none => "")
      s!"{mTxt} ; {cTxt}"
  | "draw" =>
      s!"Verifier draws `{s.chalVar.getD "c"} ← {s.chalDraw.getD "?"}`" ++
        (match s.acceptCond with | some a => s!" | `{a}`" | none => "")
  | "absorb" =>
      s!"Prover sends `{s.msgVar.getD "m"} : {s.msgType.getD "?"}` *(absorbed into sponge)*" ++
        (match s.newRoots with | some r => s!" **[freezes `{r}`]**" | none => "")
  | "guard" =>
      s!"Verifier checks `{s.checkExpr.getD "true"}` *(0 sponge blocks)*"
  | "untracked" =>
      s!"Untracked `{s.auxType.getD "Aux"}` verified via `{s.checkExpr.getD "chk"}` *(0 sponge blocks)*"
  | "ret" =>
      s!"Pure return `{s.retExpr.getD "()"}` *(0 messages, 0 injectivity)*"
  | _ => s.kind

/-- Render a `ReductionDoc` to Markdown. -/
def renderMarkdownDoc (doc : ReductionDoc) : String := Id.run do
  let mut lines : Array String := #[
    s!"# {doc.title}",
    "",
    s!"_{doc.subtitle}_",
    "",
    doc.summary,
    ""
  ]
  for comp in doc.components do
    let depthTag := if comp.id == doc.rootId then "Top-Level Reduction" else "Sub-Reduction"
    lines := lines ++ #[
      s!"## {comp.name} (`{depthTag}` · `{comp.layer}`)",
      ""
    ]
    if let some d := comp.declName then
      lines := lines.push (s!"- **Protocol:** `{d}`" ++
        (match comp.sourceFile with | some sf => s!" (`{sf}`)" | none => ""))
    if let some cd := comp.certDeclName then
      lines := lines.push s!"- **Certificate:** `{cd}`"
    lines := lines.push s!"- **Oracles:** `{comp.oracles}`"
    if let some ir := comp.inRoots then
      lines := lines.push s!"- **Frozen Roots:** `{ir}` ──▶ `{comp.outRoots.getD ir}`"
    if let some pt := comp.padsType then
      lines := lines.push s!"- **OTP Pads / Wire:** `Pads = {pt}` · `Wire = {comp.wireType.getD "?"}`"
    lines := lines.push s!"- **Return Type:** `{comp.returnType}`"
    lines := lines.push (s!"- **Precondition (`P`):** `{comp.prePot.headline}`" ++
      (if comp.prePot.hasRisk then s!" *(δ = `{comp.prePot.delta}`)*" else ""))
    lines := lines.push (s!"- **Postcondition (`Q`):** `{comp.postPot.headline}`" ++
      (match comp.postPot.gateNote with | some g => s!" *[{g}]*" | none => ""))
    for fb in comp.frames do
      lines := lines.push s!"- **Frame (`{fb.label}`):** {fb.detail}"
    if !comp.notationLegend.isEmpty then
      let defs := comp.notationLegend.map (fun ne => s!"`{ne.symbol} := {ne.defn}`")
      lines := lines.push s!"- **Where:** {String.intercalate " · " defs}"
    lines := lines ++ #[
      "",
      "| # | Kind | Specification | Soundness `ε` | Post-Step State / Potential |",
      "| --- | --- | --- | --- | --- |"
    ]
    let mut rowNo := 1
    for item in comp.items do
      match item with
      | .step s =>
          let eps := s.errorBound.getD "0" ++
            (match s.msgRisk with | some mr => s!" + δ_msg(`{mr}`)" | none => "")
          let post := match s.postPot with
            | some pv =>
                s!"`{pv.headline}`" ++ (if pv.hasRisk then s!" **[Carried δ = `{pv.delta}`]**" else "")
            | none => "—"
          lines := lines.push s!"| {rowNo} | `{s.kind}` | {formatStepSummaryMd s} | `{eps}` | {post} |"
          rowNo := rowNo + 1
      | .sub cid bind? postPV? _ =>
          let cname := match findComp? doc cid with | some c => c.name | none => cid
          let bTxt := match bind? with | some b => s!"`let {b} ← `{cname}``" | none => s!"**Sub-Reduction `{cname}`**"
          let cComb := match findComp? doc cid with
            | some c => c.combinator.getD c.layer
            | none => "sub"
          let post := match postPV? with
            | some pv => s!"`{pv.headline}`"
            | none => "*(see component)*"
          lines := lines.push s!"| {rowNo} | `sub ({cComb})` | {bTxt} | *(zoom into `{cname}`)* | {post} |"
          rowNo := rowNo + 1
    lines := lines.push ""
  if !doc.theorems.isEmpty then
    lines := lines ++ #[
      "## Kernel Axiom Verification",
      "",
      "| Declaration | Status | Axioms |",
      "| --- | --- | --- |"
    ]
    for th in doc.theorems do
      let st := if th.verified then "Verified (`0 sorry`)" else "Failed"
      lines := lines.push s!"| `{th.name}` | {st} | `{String.intercalate ", " th.axioms}` |"
    lines := lines.push ""
  return String.intercalate "\n" lines.toList

def renderMarkdownCatalog (docs : List ReductionDoc) : String :=
  String.intercalate "\n\n---\n\n" (docs.map renderMarkdownDoc)

end Drift.Render
