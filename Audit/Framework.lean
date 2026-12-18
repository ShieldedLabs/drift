module

import Audit.Imports

-- Lean stores source ranges in the private module data.
import all Drift
import all Drift.Core.Accounting
import all Drift.Core.Invocation
import all Drift.Core.Knowledge
import all Drift.Core.Oracle
import all Drift.Core.Preservation
import all Drift.Core.Proofs.Invocation
import all Drift.Core.Proofs.Lemmas
import all Drift.Core.Proofs.Preservation
import all Drift.Core.Proofs.Theorems
import all Drift.Core.Reduction
import all Drift.Core.Soundness

/-! Audit the reduction framework without importing any particular protocol. -/
open Lean Elab.Command

/-- Traverse elaborated definitions, including generated helpers and constructors.
Theorem roots contribute their types. Never traverse proof terms. -/
private meta def closure (roots : List Name) : CommandElabM NameSet := do
  let env ← getEnv
  let mut pending := roots
  let mut seen : NameSet := {}
  while let n :: rest := pending do
    pending := rest
    if seen.contains n then continue
    let some idx := env.getModuleIdxFor? n | throwError "missing module for {n}"
    let m := env.header.moduleNames[idx.toNat]!
    unless (`Drift).isPrefixOf m do continue
    let some c := env.find? n | throwError "missing declaration {n}"
    seen := seen.insert n
    if c.isTheorem then
      if n ∈ roots then pending := c.type.getUsedConstantsAsSet.toList ++ pending
    else
      if (`Drift.Core.Proofs).isPrefixOf m then
        throwError "definition {n} outside framework review"
      pending := c.getUsedConstantsAsSet.toList ++ pending
  return seen

/-- Count each source line at most once. Declaration spans include field
documentation, which may cover multiple lines. -/
private meta def reportLines (interfaces : List Name) (title : String) (roots : List Name)
    (expected : Nat) : CommandElabM Unit := do
  let env ← getEnv
  let seen ← closure roots
  let some dir := (← IO.FS.realPath (← getFileName)).parent | throwError "missing audit directory"
  let mut total : Nat := 0
  for m in interfaces do
    let some idx := env.getModuleIdx? m | throwError "missing {m}"
    let mut lines : Std.HashSet Nat := {}
    for n in env.header.moduleData[idx.toNat]!.constNames do
      unless seen.contains n do continue
      let some pos ← findDeclarationRanges? n | continue
      for i in [pos.range.pos.line : pos.range.endPos.line + 1] do
        lines := lines.insert i
    let path := modToFilePath (dir / "..") m "lean"
    let mut count : Nat := 0
    let mut comment := false
    let source ← IO.FS.lines path
    for line in source, i in [1:source.size + 1] do
      let s := line.trimAscii
      if s.startsWith "/-" then comment := true
      if comment then
        if s.contains "-/" then
          unless s.endsWith "-/" do throwError "code after comment in {m} at {i}"
          comment := false
      else if lines.contains i && !s.isEmpty && !s.startsWith "--" then
        count := count + 1
    if comment then throwError "unfinished comment in {m}"
    if count > 0 then logInfo m!"{title} · {m} · {count}"
    total := total + count
  unless total == expected do
    throwError "{title} has {total} definition lines, expected {expected}. Check the review guide."
  logInfo m!"{title} · {total} definition lines"

run_cmd
  let env ← getEnv
  let modules := env.header.moduleNames.toList
  let framework := modules.filter (`Drift).isPrefixOf
  let interfaces := framework.filter fun m =>
    (`Drift.Core).isPrefixOf m && !(`Drift.Core.Proofs).isPrefixOf m
  let core := framework.filter fun m => m == `Drift || (`Drift.Core).isPrefixOf m
  checkReviewImports (core.map fun m => (m, if m ∈ interfaces then interfaces else core))
  let endpoints := [``Drift.Sound.compose, ``Drift.Sound.knowledge]
  for n in endpoints ++ [``Drift.Scope.sound, ``Drift.knowledgeBound] do
    let some (.thmInfo _) := env.find? n | throwError "missing theorem {n}"
    let signature ← liftTermElabM do PrettyPrinter.ppSignature n
    logInfo signature.fmt
    for ax in ← collectAxioms n do
      unless ax ∈ [`propext, `Classical.choice, `Quot.sound] do
        throwError "{n} uses {ax}"
  reportLines interfaces "Composition and knowledge" endpoints 78
  let mut allDefs := []
  for m in framework do
    let some idx := env.getModuleIdx? m | throwError "missing {m}"
    let before := allDefs.length
    for c in env.header.moduleData[idx.toNat]!.constants do
      -- Generated helpers have no independent span. Follow them from their callers.
      if (c.isDefinition || c.isInductive) && (← findDeclarationRanges? c.name).isSome then
        allDefs := c.name :: allDefs
    if m ∈ interfaces && allDefs.length == before then
      throwError "no source definitions for {m}, check the import all list"
  reportLines interfaces "Full framework" allDefs 158
