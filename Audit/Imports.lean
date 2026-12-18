module

public import Lean

open Lean

/-- The public equations can depend on foundations and the named prerequisites.
A new dependency on a reduction, prover or proof module must fail the build. -/
public meta def checkReviewImports (rules : List (Name × List Name)) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  for (m, allowed) in rules do
    let some idx := env.getModuleIdx? m | throwError m!"missing module {m}"
    for dep in env.header.moduleData[idx.toNat]!.imports do
      unless dep.module ∈ allowed || (`Init).isPrefixOf dep.module ||
          (`Mathlib).isPrefixOf dep.module do
        throwError m!"{m} imports {dep.module}, outside the review boundary"
