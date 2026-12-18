module

import Lean
import all examples.Proofs.Sumcheck
import all examples.Proofs.LaneSkip
import all examples.Proofs.R1CSAlgebra
import all examples.Proofs.R1CS
import all examples.Proofs.FrobeniusAlgebra
import all examples.Proofs.Frobenius
import all examples.Proofs.Inner

/-! Check the reduction bounds and knowledge claims.
The latter quantify over a sound continuation for the final claim. -/
open Lean

run_cmd
  let env ← getEnv
  for (m, allowed) in [
      (`library.Review.Binary, []),
      (`library.Review.Sumcheck, [`library.Review.Binary]),
      (`library.Review.Constraints, [`library.Review.Sumcheck]),
      (`library.Review.Frobenius, []),
      (`library.Binary, [`library.Review.Binary]),
      (`library.Agreement, [`library.Binary]),
      (`examples.BoundIdentity, [`examples.Identity]),
      (`examples.Sumcheck, [`library.Review.Sumcheck, `examples.BoundIdentity, `library.Agreement, `library.Lemmas]),
      (`examples.LaneSkip, [`examples.Sumcheck, `library.Review.Constraints]),
      (`examples.R1CS, [`examples.LaneSkip]),
      (`examples.Frobenius, [`examples.R1CS, `library.Review.Frobenius]),
      (`examples.Inner, [`examples.Frobenius])] do
    let some idx := env.getModuleIdx? m | throwError m!"missing module {m}"
    for dep in env.header.moduleData[idx.toNat]!.imports do
      unless dep.module ∈ allowed || (`Init).isPrefixOf dep.module ||
          (`Mathlib).isPrefixOf dep.module do
        throwError m!"unexpected import in {m} of {dep.module}"
  for (source, claim, proof, kind) in [
      (`examples.Sumcheck, `DriftLab.Sumcheck.Security, `DriftLab.Sumcheck.verified, `DriftLab.Sound),
      (`examples.Sumcheck, `DriftLab.Sumcheck.Knowledge, `DriftLab.Sumcheck.knowledge, `DriftLab.KnowledgeSound),
      (`examples.LaneSkip, `DriftLab.LaneSkip.Security, `DriftLab.LaneSkip.verified, `DriftLab.Sound),
      (`examples.LaneSkip, `DriftLab.LaneSkip.Knowledge, `DriftLab.LaneSkip.knowledge, `DriftLab.KnowledgeSound),
      (`examples.R1CS, `DriftLab.R1CS.Security, `DriftLab.R1CS.verified, `DriftLab.Sound),
      (`examples.R1CS, `DriftLab.R1CS.Knowledge, `DriftLab.R1CS.knowledge, `DriftLab.KnowledgeSound),
      (`examples.Frobenius, `DriftLab.Frobenius.Security, `DriftLab.Frobenius.verified, `DriftLab.Sound),
      (`examples.Inner, `DriftLab.Inner.Security, `DriftLab.Inner.verified, `DriftLab.Sound),
      (`examples.Inner, `DriftLab.Inner.Knowledge, `DriftLab.Inner.knowledge, `DriftLab.KnowledgeSound)] do
    let some idx := env.getModuleIdx? source | throwError m!"missing module {source}"
    unless env.getModuleIdxFor? claim == some idx do throwError m!"wrong source for {claim}"
    let some (.defnInfo prop) := env.find? claim | throwError m!"missing claim {claim}"
    unless prop.type == mkSort .zero do throwError m!"{claim} must be a proposition"
    let body := prop.value.getForallBody
    unless body.isAppOf kind do throwError m!"expected {kind} for {claim}"
    if kind == `DriftLab.KnowledgeSound then
      let _bound :: _extract :: verifier :: _ := body.getAppArgs.toList.reverse
        | throwError m!"missing verifier in {claim}"
      unless verifier.isAppOf `DriftLab.Reduction.verify do throwError m!"wrong verifier in {claim}"
    let some (.thmInfo thm) := env.find? proof | throwError m!"missing proof {proof}"
    unless thm.type == mkConst claim do throwError m!"{proof} must prove exactly {claim}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless ax ∈ [`propext, `Classical.choice, `Quot.sound] do
        throwError m!"{proof} uses {ax}"
    logInfo m!"{proof} proves {claim} using {axioms}"
  for proof in [`DriftLab.R1CS.public_reduction, `DriftLab.R1CS.contraction,
      `DriftLab.Frobenius.unpack_pack, `DriftLab.Frobenius.pack_unpack,
      `DriftLab.Inner.public_reduction, `DriftLab.Inner.switch_rate, `DriftLab.Inner.later_rate] do
    let some (.thmInfo _) := env.find? proof | throwError m!"missing proof {proof}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless ax ∈ [`propext, `Classical.choice, `Quot.sound] do
        throwError m!"{proof} uses {ax}"
    logInfo m!"{proof} uses {axioms}"
