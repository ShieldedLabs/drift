module

import Audit.Imports
import Drift.Binary.Address
import Drift.Coding.Excess
import Drift.Coding.ListBounds
import Drift.Coding.Pairs
import Drift.Coding.Probes
import Drift.Core.Invocation
import Drift.Data.BitPath
import Drift.Data.Bytes
import Drift.Decoding.Reader
import Drift.FiatShamir.Chain
import Drift.FiatShamir.Compression
import Drift.Folding.Projection
import Drift.Merkle.Frontier
import Drift.Oracle.Allowance
import Drift.Oracle.Probe
import Drift.Oracle.Rename
import Drift.Oracle.Table
import Drift.Probability.Draw
import Drift.Frobenius.Protocol
import Drift.LaneSkip.Protocol

/-! Inspect the public definitions in isolation. Private imports count too. -/
open Lean

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.toList.filter (`Drift).isPrefixOf
  let interfaces := modules.filter fun m => !m.components.contains `Proofs && m != `Drift
  checkReviewImports (interfaces.map (·, interfaces))
  checkReviewImports [
    (`Drift.Data.Bytes, [`Drift.Data.Bits]),
    (`Drift.Binary.Index, [`Drift.Binary.Tables]),
    (`Drift.Binary.Address, [`Drift.Binary.Index]),
    (`Drift.Folding.Projection, [`Drift.Binary.Tables]),
    (`Drift.Folding.Claims, [`Drift.Binary.Tables]),
    (`Drift.FiatShamir.Compression, []),
    (`Drift.Merkle.Frontier, [])]
