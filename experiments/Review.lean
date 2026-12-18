module

import Lean
import all examples.Proofs.Identity
import all examples.Proofs.EvalCheck
import all examples.Proofs.FiatShamir

/-! The build checks the three public claims.
    Each claim lives with its reduction. A proof must establish that exact
    knowledge soundness claim, with no added hypotheses or additional axioms. -/
open Lean

run_cmd
  let env ← getEnv
  for (m, allowed) in [
      (`library.Review.Oracle, []), (`library.Review.Compression, []),
      (`library.Core, [`library.Review.Oracle]), (`library.Interpolation, []),
      (`library.Transcript, [`library.Core]),
      (`examples.Identity, [`library.Core]),
      (`examples.EvalCheck, [`examples.Identity, `library.Interpolation, `library.Transcript]),
      (`library.FiatShamir.Blake3, [`library.Core, `library.Review.Compression]),
      (`examples.FiatShamir, [`examples.EvalCheck, `library.FiatShamir.Blake3])] do
    let some idx := env.getModuleIdx? m | throwError m!"missing module {m}"
    for dep in env.header.moduleData[idx.toNat]!.imports do
      unless dep.module ∈ allowed || (`Init).isPrefixOf dep.module ||
             (`Mathlib).isPrefixOf dep.module do
        throwError m!"{m} imports {dep.module}, outside the review boundary"
  for (claim, source, proof) in [
      (`DriftLab.Identity.Security, `examples.Identity, `DriftLab.Identity.verified),
      (`DriftLab.EvalCheck.Security, `examples.EvalCheck, `DriftLab.EvalCheck.verified),
      (`DriftLab.ChainedEvalCheck.Security, `examples.FiatShamir, `DriftLab.ChainedEvalCheck.verified)] do
    let some idx := env.getModuleIdx? source | throwError m!"missing module {source}"
    unless env.getModuleIdxFor? claim == some idx do throwError m!"wrong source for {claim}"
    let some (.defnInfo prop) := env.find? claim | throwError m!"missing definition {claim}"
    unless prop.type == mkSort .zero do throwError m!"{claim} must be a closed proposition"
    let body := prop.value.getForallBody
    unless body.isAppOf `DriftLab.KnowledgeSound do
      throwError m!"{claim} must state knowledge soundness"
    let _bound :: _extract :: verifier :: _ := body.getAppArgs.toList.reverse
      | throwError m!"missing verifier in {claim}"
    unless verifier.isAppOf `DriftLab.Reduction.verify do
      throwError m!"{claim} must use the reduction's verifier"
    let some (.thmInfo thm) := env.find? proof | throwError m!"missing theorem {proof}"
    unless thm.type == mkConst claim do throwError m!"{proof} must prove exactly {claim}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless ax ∈ [`propext, `Classical.choice, `Quot.sound] do
        throwError m!"{proof} uses {ax}"
    logInfo m!"{proof} proves {claim} using {axioms}"
