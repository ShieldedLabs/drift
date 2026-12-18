# Public verifier definitions

Read these seven Lean files to review Drift’s contribution to the high-level
Recovery verifier and its security statement. They contain the definitions
that the reductions and proofs import directly. Their only dependencies
outside this folder are Lean and Mathlib.

| File | What to check | Definition lines |
| --- | --- | ---: |
| [Oracle](Oracle.lean) | A fresh key gets a uniform answer. A repeat reads the same answer. The prover and verifier can share the log. | 27 |
| [Compression](Compression.lean) | Which inputs may be queried and how wide each answer is. This is an ideal oracle domain. | 5 |
| [Binary](Binary.lean) | Coordinate order, evaluation, quadratic sums, batching, cubic interpolation and projection along a path. | 48 |
| [Sumcheck](Sumcheck.lean) | How the current target fixes the missing coefficient. A permitted challenge keeps the next scale nonzero. | 19 |
| [Constraints](Constraints.lean) | Bit parity, interpolation at 64 lanes and 63 additional nodes, and the terminal equation. | 15 |
| [Frobenius](Frobenius.lean) | How the coefficients and corrections combine when the width halves. | 14 |
| [Folding](Folding.lean) | Which values enter the batch, which stay separate and how one challenge updates all three claims. | 45 |
| **Total** | | **173** |

The counts include each reachable declaration once, excluding comments,
imports and namespace scaffolding. The security statement uses 99 of
these lines. Identifying the exact verifier adds the other 74. The split
comes from the consumer’s traversal of the elaborated result type.
A different theorem can reach a different set of declarations.

**Where to stop.** For the Recovery result, return to the caller after
these definitions. It supplies the statement, verifier, query domains,
placement and security bounds. Its standalone reader already includes
these definitions, so reading both would duplicate work.

For Drift’s own reduction theorems, follow the [reduction guide](../../REVIEW.md).
Those claims also depend on boundaries, potentials, continuations and
the particular protocol assumptions. Run `lake --wfail build` to check
the import boundaries and theorem audits.
