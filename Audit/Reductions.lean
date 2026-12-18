module

import Audit.Imports
import all Drift.Sumcheck.Proofs.Protocol
import all Drift.LaneSkip.Proofs.Protocol
import all Drift.Frobenius.Proofs.Algebra
import all Drift.Frobenius.Proofs.Protocol

/-! Check the reduction bounds and knowledge claims.
The latter quantify over a sound continuation for the final claim. -/
open Lean

run_cmd
  let env ← getEnv
  -- Include private and transitive imports of the proofs as well as the interfaces.
  for (root, forbidden) in [
      (`Drift.Sumcheck, [`Drift.LaneSkip, `Drift.Frobenius]),
      (`Drift.LaneSkip, [`Drift.Frobenius]),
      (`Drift.Frobenius, [`Drift.Sumcheck, `Drift.LaneSkip])] do
    let mut pending := env.header.moduleNames.filter root.isPrefixOf
    let mut seen : NameSet := {}
    while !pending.isEmpty do
      let m := pending.back!
      pending := pending.pop
      if seen.contains m then continue
      seen := seen.insert m
      let some idx := env.getModuleIdx? m | throwError m!"missing module {m}"
      for dep in env.header.moduleData[idx.toNat]!.imports do
        if forbidden.any (·.isPrefixOf dep.module) then
          throwError m!"{root} depends on {dep.module} through {m}"
        if (`Drift).isPrefixOf dep.module then pending := pending.push dep.module
  checkReviewImports [
    (`Drift.Data.Bits, []),
    (`Drift.Binary.Tables, [`Drift.Data.Bits]),
    (`Drift.Sumcheck.Round, [`Drift.Binary.Tables]),
    (`Drift.LaneSkip.Interpolation, []),
    (`Drift.Binary.Functional, []),
    (`Drift.Frobenius.Switch, []),
    (`Drift.Binary.Prover, [`Drift.Binary.Tables]),
    (`Drift.Binary.Agreement, [`Drift.Binary.Prover]),
    (`Drift.Sumcheck.BoundIdentity, [`Drift.Sumcheck.Identity]),
    (`Drift.Sumcheck.Protocol, [`Drift.Sumcheck.Round, `Drift.Sumcheck.BoundIdentity, `Drift.Binary.Agreement, `Drift.Core.Accounting]),
    (`Drift.LaneSkip.Protocol, [`Drift.Sumcheck.Protocol, `Drift.LaneSkip.Interpolation]),
    (`Drift.Frobenius.Protocol, [`Drift.Frobenius.Switch, `Drift.Binary.Functional,
      `Drift.Binary.Tables, `Drift.Core.Knowledge, `Drift.Core.Accounting])]
  for (source, claim, proof, kind) in [
      (`Drift.Sumcheck.Protocol, `Drift.Sumcheck.Security, `Drift.Sumcheck.verified, `Drift.Sound),
      (`Drift.Sumcheck.Protocol, `Drift.Sumcheck.Knowledge, `Drift.Sumcheck.knowledge, `Drift.KnowledgeSound),
      (`Drift.LaneSkip.Protocol, `Drift.LaneSkip.Security, `Drift.LaneSkip.verified, `Drift.Sound),
      (`Drift.LaneSkip.Protocol, `Drift.LaneSkip.Knowledge, `Drift.LaneSkip.knowledge, `Drift.KnowledgeSound),
      (`Drift.Frobenius.Protocol, `Drift.Frobenius.Security, `Drift.Frobenius.verified, `Drift.Sound)] do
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
  for proof in [`Drift.Frobenius.unpack_pack, `Drift.Frobenius.pack_unpack] do
    let some (.thmInfo _) := env.find? proof | throwError m!"missing proof {proof}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless ax ∈ [`propext, `Classical.choice, `Quot.sound] do
        throwError m!"{proof} uses {ax}"
    logInfo m!"{proof} uses {axioms}"
