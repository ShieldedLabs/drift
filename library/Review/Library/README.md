# Reusable constructions

Each module below defines equations independently of any application.
The next column shows where an example uses them and what the proof
establishes. Import just the equations with, for example,
`import library.Review.Library.Sumcheck`.

| Interface | Claim and proof |
| --- | --- |
| [Binary](Binary.lean) | Check coordinate order, evaluation, batching and projection along a path. [Binary identities](../../../examples/Proofs/Binary.lean) justify the honest fold and batch. |
| [Sumcheck](Sumcheck.lean) | Two coefficients and the target determine the polynomial. The challenge keeps the scale nonzero. [Security and knowledge](../../../examples/Sumcheck.lean#L144) assume a fixed source, with a sound continuation for knowledge. [Proofs](../../../examples/Proofs/Sumcheck.lean#L164) |
| [Constraints](Constraints.lean) | Check bit parity, interpolation and the terminal mix. See the [lane skip](../../../examples/LaneSkip.lean#L94) and [R1CS](../../../examples/R1CS.lean#L163) claims and their [skip](../../../examples/Proofs/LaneSkip.lean#L95) and [constraint](../../../examples/Proofs/R1CS.lean#L271) proofs. |
| [Frobenius](Frobenius.lean) | Check how the coefficients and corrections combine as the width halves. [Security](../../../examples/Frobenius.lean#L104) bounds the reduction to a packed functional. [Proof](../../../examples/Proofs/Frobenius.lean#L140) |
| [Folding](Folding.lean) | Check which evaluations enter the batch and which stay separate. [Honest execution](../../../examples/Proofs/Folding.lean#L111) and [four-fold knowledge](../../../experiments/FourFolds.lean#L64) are distinct results. The latter needs binding and coding assumptions. [Guide](../../../REVIEW.md#one-stage-of-binary-folding) |
| [Compression](Compression.lean) | Check the query domain and answer widths. [Chained EvalCheck](../../../examples/FiatShamir.lean) uses an ideal compression oracle. Its [proof](../../../examples/Proofs/FiatShamir.lean#L158) gives no security claim for a concrete hash implementation. |

The 64-lane skip is a particular construction. Its lane interpolants
have degree at most 63, so a quadratic expression has degree at most
126. The proposal specifies 64 zeros and 63 further values at distinct
nodes. Both the [degree proof](../../../examples/Proofs/LaneSkip.lean#L33)
and the [rate](../../../examples/LaneSkip.lean#L87) use those numbers.
The field, embedding of the nodes and decision to use this variant belong
to the caller.

The equations depend only on Lean, Mathlib and other equations here.
The standalone reductions and [their proofs](../../../examples/Proofs/)
use the [framework](../Framework/README.md). No application import is needed.
