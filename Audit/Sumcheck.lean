module

import Audit.Imports
import all Drift.Sumcheck.Proofs.Sumcheck
import all Drift.Sumcheck.Proofs.LaneSkip
import all Drift.Sumcheck.Proofs.R1CSAlgebra
import all Drift.Sumcheck.Proofs.R1CS
import all Drift.Sumcheck.Proofs.FrobeniusAlgebra
import all Drift.Sumcheck.Proofs.Frobenius
import all Drift.Sumcheck.Proofs.Inner

/-! Check the reduction bounds and knowledge claims.
The latter quantify over a sound continuation for the final claim. -/
open Lean

run_cmd
  let env ← getEnv
  checkReviewImports [
    (`Drift.Data.Bits, []),
    (`Drift.Binary.Tables, [`Drift.Data.Bits]),
    (`Drift.Sumcheck.Round, [`Drift.Binary.Tables]),
    (`Drift.Sumcheck.Constraints, [`Drift.Sumcheck.Round]),
    (`Drift.Sumcheck.Switch, []),
    (`Drift.Binary.Prover, [`Drift.Binary.Tables]),
    (`Drift.Binary.Agreement, [`Drift.Binary.Prover]),
    (`Drift.Sumcheck.BoundIdentity, [`Drift.Sumcheck.Identity]),
    (`Drift.Sumcheck.Sumcheck, [`Drift.Sumcheck.Round, `Drift.Sumcheck.BoundIdentity, `Drift.Binary.Agreement, `Drift.Core.Accounting]),
    (`Drift.Sumcheck.LaneSkip, [`Drift.Sumcheck.Sumcheck, `Drift.Sumcheck.Constraints]),
    (`Drift.Sumcheck.R1CS, [`Drift.Sumcheck.LaneSkip]),
    (`Drift.Sumcheck.Frobenius, [`Drift.Sumcheck.R1CS, `Drift.Sumcheck.Switch]),
    (`Drift.Sumcheck.Inner, [`Drift.Sumcheck.Frobenius])]
  for (source, claim, proof, kind) in [
      (`Drift.Sumcheck.Sumcheck, `Drift.Sumcheck.Security, `Drift.Sumcheck.verified, `Drift.Sound),
      (`Drift.Sumcheck.Sumcheck, `Drift.Sumcheck.Knowledge, `Drift.Sumcheck.knowledge, `Drift.KnowledgeSound),
      (`Drift.Sumcheck.LaneSkip, `Drift.LaneSkip.Security, `Drift.LaneSkip.verified, `Drift.Sound),
      (`Drift.Sumcheck.LaneSkip, `Drift.LaneSkip.Knowledge, `Drift.LaneSkip.knowledge, `Drift.KnowledgeSound),
      (`Drift.Sumcheck.R1CS, `Drift.R1CS.Security, `Drift.R1CS.verified, `Drift.Sound),
      (`Drift.Sumcheck.R1CS, `Drift.R1CS.Knowledge, `Drift.R1CS.knowledge, `Drift.KnowledgeSound),
      (`Drift.Sumcheck.Frobenius, `Drift.Frobenius.Security, `Drift.Frobenius.verified, `Drift.Sound),
      (`Drift.Sumcheck.Inner, `Drift.Inner.Security, `Drift.Inner.verified, `Drift.Sound),
      (`Drift.Sumcheck.Inner, `Drift.Inner.Knowledge, `Drift.Inner.knowledge, `Drift.KnowledgeSound)] do
    let some idx := env.getModuleIdx? source | throwError m!"missing module {source}"
    unless env.getModuleIdxFor? claim == some idx do throwError m!"wrong source for {claim}"
    let some (.defnInfo prop) := env.find? claim | throwError m!"missing claim {claim}"
    unless prop.type == mkSort .zero do throwError m!"{claim} must be a proposition"
    let body := prop.value.getForallBody
    unless body.isAppOf kind do throwError m!"expected {kind} for {claim}"
    if kind == `Drift.KnowledgeSound then
      let _bound :: _extract :: verifier :: _ := body.getAppArgs.toList.reverse
        | throwError m!"missing verifier in {claim}"
      unless verifier.isAppOf `Drift.Reduction.verify do throwError m!"wrong verifier in {claim}"
    let some (.thmInfo thm) := env.find? proof | throwError m!"missing proof {proof}"
    unless thm.type == mkConst claim do throwError m!"{proof} must prove exactly {claim}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless ax ∈ [`propext, `Classical.choice, `Quot.sound] do
        throwError m!"{proof} uses {ax}"
    logInfo m!"{proof} proves {claim} using {axioms}"
  for proof in [`Drift.R1CS.public_reduction, `Drift.R1CS.contraction,
      `Drift.Frobenius.unpack_pack, `Drift.Frobenius.pack_unpack,
      `Drift.Inner.public_reduction, `Drift.Inner.switch_rate, `Drift.Inner.later_rate] do
    let some (.thmInfo _) := env.find? proof | throwError m!"missing proof {proof}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless ax ∈ [`propext, `Classical.choice, `Quot.sound] do
        throwError m!"{proof} uses {ax}"
    logInfo m!"{proof} uses {axioms}"
