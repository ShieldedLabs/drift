module

import experiments.ReviewImports
import all experiments.FourFolds
import all experiments.FourAdaptive
import all experiments.FourRecovery
import all experiments.FourLimits
import all examples.Proofs.Decoder

/-! Check the public endpoint and the supporting results on the actual
four-fold oracle, including the two examples limiting stronger claims. -/
open Lean

run_cmd
  let env ← getEnv
  checkReviewImports [
    (`library.Review.Library.Folding, [`library.Review.Library.Binary]),
    (`examples.Folding, [`library.Review.Library.Folding, `library.Core, `library.Agreement])]
  let claim := `DriftLab.Folding.Four.Knowledge
  let some idx := env.getModuleIdx? `experiments.FourFolds | throwError "missing four-fold verifier"
  unless env.getModuleIdxFor? claim == some idx do throwError "wrong claim source"
  let some (.defnInfo prop) := env.find? claim | throwError "missing knowledge claim"
  let body := prop.value.getForallBody
  unless prop.type == mkSort .zero && body.isAppOf `DriftLab.KnowledgeSound do
    throwError "expected a closed knowledge claim"
  let _ :: _ :: verifier :: _ := body.getAppArgs.toList.reverse | throwError "missing verifier"
  unless verifier.isAppOf `DriftLab.Reduction.verify do throwError "wrong verifier"
  let some (.thmInfo result) := env.find? `DriftLab.Folding.Four.knowledge
    | throwError "missing proof"
  unless result.type == mkConst claim do throwError "mismatched knowledge theorem"
  for name in [`DriftLab.Folding.Four.knowledge, `DriftLab.Folding.Four.knowledge_exists,
      `DriftLab.Folding.Four.stage_sound, `DriftLab.Folding.exists_decoder,
      `DriftLab.Folding.fixed_batch, `DriftLab.Folding.Four.two_valid] do
    let some (.thmInfo _) := env.find? name | throwError m!"missing proof {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless ax ∈ [`propext, `Classical.choice, `Quot.sound] do
        throwError m!"{name} uses {ax}"
    logInfo m!"{name} uses {axioms}"
