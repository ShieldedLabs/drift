# Reviewing a reduction

Start with the [framework](library/Review/Framework/README.md) for the general
composition and extraction results, or the [library](library/Review/Library/README.md)
for a particular construction. This guide covers standalone claims, including
the hypotheses imposed on each continuation.

For the [composed inner reduction](examples/Inner.md), follow the bit functional
through seven Frobenius rounds to a single packed word functional. The knowledge
theorem assumes a sound continuation extracting the packed words.

For [binary R1CS to a single bit functional](examples/R1CS.md), start with the
Boolean gate and copy constraints. This reduction includes the skip and sumcheck
and ends before witness packing.

For equality-weighted quadratic sumcheck, see [Sumcheck and the univariate skip](examples/Sumcheck.md).
It follows a fixed private witness through the reduction and states the knowledge
bound for any sound continuation checking the terminal evaluation.

For the high-level binary stage, start at [Folding.stage](examples/Folding.lean#L106).
The [folding review below](#one-stage-of-binary-folding) separates the protocol,
the local bounds, the adaptive knowledge theorem and the remaining binding issue.

Start at [EvalCheck.round](examples/EvalCheck.lean#L57). One round goes from
an EvalCheck claim to a polynomial identity and back to an EvalCheck claim
with one fewer axis.

```text
EvalCheck.boundary ── send ──▶ Identity.boundary ── Identity.test ──▶ equality at c
        ▲                                                               │
        └──────────────────────── State.next ◀──────────────────────────┘
```

1. [State and boundary](examples/EvalCheck.lean#L15) carry a polynomial,
   remaining axes, claimed value, previous challenges and pending checks.
   The parameter `D` carries the oracle state separately.
2. [The identity and send](examples/EvalCheck.lean#L30) specify what the prover
   claims. The honest prover divides the current slice and sends its remainder
   and quotient. The public reduction just records the pair.
3. [Identity.test](examples/Identity.lean#L31) asks the parent for a challenge.
   The output boundary requires the prior checks and agreement at that point.
   Identity adds no prover message.
4. [State.next](examples/EvalCheck.lean#L49) carries the degree checks and
   `t = r(B)` forward. The new claimed value is `r(c) + (c^|μ| − 1) q(c)`.
   [Iteration](examples/EvalCheck.lean#L61) repeats the round once per axis.
   With no axes left, the final check evaluates the public polynomial at the
   accumulated challenges.

## Claims, boundaries and history

A claim is what the prover asserts at a given point. The public state carries
the data for it. For example, [EvalCheck.valid](examples/EvalCheck.lean#L24)
expresses the current assertion about the value of the polynomial.

After `send`, the public state is `(u, s, m)`. The [Identity boundary](examples/Identity.lean#L28)
uses `claim s m` to interpret that state as a polynomial equality with pending checks.
The verifier gets the remainder and quotient as the message. It can carry the
new claim forward without computing the slice.

The submitted proof contains [prover messages](library/Review/Framework/Oracle.lean#L72).
The [transcript](library/Review/Framework/Transcript.lean#L10) records one branch, including the
reconstructed challenges. The [log](library/Review/Framework/Oracle.lean#L28) includes fresh queries
from every branch the adversary tried and from verification.

## What is a query?

In [Oracle](library/Review/Framework/Oracle.lean#L12), read `Q` as `Query` and `O` as `Answer`.

```lean
q : Query                 -- a complete input
Answer : Query → Type     -- which type of answer to expect
a : Answer q              -- one actual answer
oracle : (q : Query) → Answer q
```

For standalone Identity, `Query` is the claim and `Answer _` is always `F`.
[FourFolds](experiments/FourFolds.lean#L22) combines several kinds of queries.
`Query.close` names the operation. Applying it to `x a p e i` gives one
complete input. Changing just the nonce `i` gives a different key with the
same answer type. Two different keys may still get equal answers.

[Entry](library/Review/Framework/Oracle.lean#L23) stores the dependent pair of input and answer.
[Algo.expect](library/Review/Framework/Oracle.lean#L57) averages over a uniform answer the first
time it sees each key. The log implements a partially sampled function.

## Shared definitions

- [Reduction](library/Review/Framework/Reduction.lean#L15) defines boundaries, reductions and
  [composition](library/Review/Framework/Reduction.lean#L58). [Reduction.verify](library/Review/Framework/Reduction.lean#L95)
  runs `reduce` on the submitted messages and applies the final boundary predicate.
- [Interpolation](library/Interpolation.lean#L15) defines the grid, degree
  restriction, coordinate order, zero defaults, value, division pair and slice.
  These definitions determine the meaning of the claim.
- [Transcript.point](library/Review/Framework/Transcript.lean#L20) keys a challenge by the
  statement, previous messages and challenges, and current message.
  [Standalone Identity](examples/Identity.lean#L41) uses the whole claim as its key.

## Security

[KnowledgeSound](library/Review/Framework/Knowledge.lean#L14) fixes the relation, verifier, extractor
and bound before quantifying over adversaries. Failure means acceptance without
extracting a valid witness. [Identity](examples/Identity.lean#L45) and
[EvalCheck](examples/EvalCheck.lean#L69) always extract `some ()`, so failure is
exactly acceptance of a false claim.

The [experiment](library/Review/Framework/Oracle.lean#L19) lets a terminating adversary query
adaptively before choosing the statement and proof. The verifier shares the log.
Each new key gets a uniform answer. The failure bound is the expectation of
`log.length * (d − 1) / |F|` with subtraction in ℕ. The length counts each distinct key once,
including abandoned attempts and fresh verifier queries. There is no fixed cap.

The [Identity proof](examples/Proofs/Identity.lean#L60) and
[EvalCheck proof](examples/Proofs/EvalCheck.lean#L47) establish those claims.
[Composition tests](experiments/Composition.lean) cover shared and separate keys.
The files under `examples/Proofs/` and `experiments/` can be skipped when
reading the protocols.

## One stage of binary folding

Read [stage](examples/Folding.lean#L106), [round](examples/Folding.lean#L81)
and [advance](library/Review/Library/Folding.lean#L68) in that order. The stage takes a
public weighted sum claim. The honest prover also has the original table.
The stage ends with equations on a single column. The optional
[disclosure](examples/Disclosure.lean#L33) checks them against one disclosed column.

**Sharing a scalar and batching equations are different operations.** Each
fold interpolates the two halves of the *same* table at one scalar `r`.
The ordinary sumcheck advances to `g(r)`. Each anchor advances to its own
`y + (r − a) δ`. Each fresh pair gives its own `(1 − r) u + r v`.
These equations must refer to the same folded table.

[State.anchors](library/Review/Library/Folding.lean#L42) derives every point from its entry
point by dropping the coordinates already folded. The state stores just the
current values alongside the original pins.

Only [State.ready](library/Review/Library/Folding.lean#L46) batches equations. At the
start of a fold it adds the previous fresh equations, with independent
weights, to both sides of the ordinary sum. It never reads the anchors.
The prover binds the cubic and slopes before seeing the fresh points,
then the endpoints before trying a nonce. One successful close supplies
the new `r` and the weights for the next fold. Exhausting the nonce range
leaves a failed tag. At exit the weight type is `Unit`.

| [Four-fold schedule](examples/Folding.lean#L16) | Fresh equations consumed | Live anchors | New fresh equations |
|---|---:|---:|---:|
| Fold 1 | 0 | 10 | 3 |
| Fold 2 | 3 | 10 | 3 |
| Fold 3 | 3 | 10 | 3 |
| Fold 4 | 3 | 10 | 5 |

At exit the verifier checks 1 ordinary equation, 10 anchor equations and
5 fresh equations separately, along with the tags. The
[concrete example](experiments/FourFolds.lean) uses a field of size
2¹²⁸, 16 columns of 2¹⁴ entries, 65,536 positions and an optional sample
of 67 distinct positions. The encoder, received word and decoder are inputs.

[Batching.lean](experiments/Batching.lean) isolates the difference in two
folds over the field of five elements. With unit weights, false fresh
values +1 and −1 cancel on the zero table. Changing the anchor from 0 to 1
still fails. The same two false fresh values also fail at exit.

### Definitions worth reviewing

- [Binary](library/Review/Library/Binary.lean) defines multilinear evaluation and the
  concrete claim `Σ (q x² + l x) = target` with public coefficient tables.
  Three fields encode a cubic whose endpoints sum to the target. The
  implementation computes the algebra directly. It makes no performance
  claim about caching or compact representations of the weights.
- [Agreement](library/Agreement.lean) fixes a partial word before entry.
  Each position has either the whole tuple or an erasure. A single path
  acts on both the table and the word. [Boundary](examples/Folding.lean#L41)
  separates the current private table from the original witness. Its maximum
  over candidates and choice of a reference are proof definitions. Neither
  the prover nor the extractor enumerates the candidate list.
- [Corrects and recover](examples/Disclosure.lean#L18) specify the decoder
  assumption and the validation performed after decoding. The extractor
  uses all available matches to the folded column. The verifier uses only
  its sample. Earlier extractors pass the result back unchanged.

### What Lean checks

| Result | Scope |
|---|---|
| [Honest stage](examples/Proofs/Folding.lean#L111) | With a valid input, public replay of the honest run gives the projected table and all separate equations hold when the tags pass. |
| [Entry](examples/Proofs/FoldGain.lean#L112) | Entry has nonpositive drift. This alone gives no bound on ambiguous pins. |
| [Simultaneous tests](examples/Proofs/FoldTests.lean#L86) | A wrong anchor can survive at most one scalar. At most three scalars can satisfy every separate test for a false parent. |
| [Mixing](examples/Proofs/FoldTests.lean#L52) | For one fixed false candidate, at most a fraction `1/q` of weight vectors pass over a field of size `q`. |
| [Line bound](examples/Proofs/FoldGain.lean#L130) | With at most one valid pinned table, positive gains on each line sum to at most `max(3, (N − cutoff) / width)` for `N` positions. |
| [Recovery](examples/Proofs/Disclosure.lean#L56) | Under the decoder contract, failed recovery on a separately passing column already pays the ramp at twice the width. [Sampling](examples/Proofs/Disclosure.lean#L86) bounds the remainder for one fresh uniform sample. |
| [Composed extractor](examples/Proofs/Disclosure.lean#L144) | For any replayed stage the composed extractor returns the exit recovery result, including failure. |

### The local security calculation

Read the statements in [FourBounds](experiments/FourBounds.lean), starting
with `lists`, `entry_bound` and `probe_bound`. The counting proofs are separate
from the reduction. The field size is `q = 2^128`.

1. [Interleaving](library/Coding/Interleaving.lean#L94) transfers a scalar list
   bound to any number of columns by a linear projection used only in the proof.
   [lists](experiments/FourBounds.lean#L66) gives the required cap of `2^414`
   if every scalar received word admits at most `2^413` columns with 17,408
   matches and any 17,408 positions determine a column. These are assumptions
   on the encoder. A direct joint list theorem also suffices.
2. [Inherited pairs](library/Coding/Inherited.lean#L54) count distinct candidates
   on the same path agreeing at every inherited point. A single draw of entry
   points covers all paths and targets. [entry_bound](experiments/FourBounds.lean#L79)
   bounds failure of the five caps, including entry uniqueness, by `5/(32q)`.
   [Anchors](examples/Proofs/Anchors.lean) translates the pair counts to a bound
   on the number of scalar–child pairs before the fresh draw.
3. [Fresh triples](examples/Proofs/Fresh.lean) use the fact that two distinct
   scalars determine the entire affine reply. An off-line third candidate must
   agree with it at every fresh point. [Excess](library/Coding/Excess.lean) sums
   over all replies, retaining the factor `3B(B−1)` for `B ≥ 6`.
4. [Close](examples/Proofs/Close.lean) bounds the positive increase in the best
   candidate score, including the tag and the independent mixing weights.
   The interior allowance is `(B + K/q)/(512q)` plus the reply's excess share.
   At exit the mixing term vanishes.
5. [probe_bound](experiments/FourBounds.lean#L142) combines these results.
   Fix a state with good entry points and a packet. For each reply and nonce
   average the increase over a fresh close, then take the positive excess
   above `1/q`. Summed over all reply–nonce pairs and averaged over the fresh
   points, that excess is at most `1/q`. This pays for any subset of these keys.

### Adaptive knowledge theorem for the four-fold stage

Read [Four.Knowledge](experiments/FourFolds.lean#L64) and
[the proof](experiments/FourRecovery.lean#L143). For a fixed partial received
word, the probability of acceptance without extracting a valid table is at
most the expected number of distinct logged queries divided by $2^{128}$.
This includes the verifier's fresh queries and all abandoned trials.
A [valid table](library/Agreement.lean#L32) satisfies the input sum and
agrees at 17,408 or more positions. The public statement uses a scalar list
cap of $2^{413}$ at that threshold, determination by any 17,408 positions,
and a punctured decoder with parameter at most 17,408. The
[existence result](experiments/FourRecovery.lean#L150) derives a mathematical
decoder from determination. No efficient decoding algorithm is claimed.

- [Adaptive](library/Adaptive.lean) accounts for the keys actually touched on
  the shared log. [Probe](library/Probe.lean) handles both query orders.
  A close asked before its probe has already fixed a guess for the probe
  output. Its gain is at most one, and it matches with probability at most
  $1/q$. Once the probe is known, the potential includes realized gains for
  matching closes and reserves the conditional excess for each unasked close.
- [FourAdaptive](experiments/FourAdaptive.lean#L202) applies those rules
  directly to the existing public-state keys. Each close names its own probe
  by the state and packet. Replaying a submitted path uses distinct accounts
  because the remaining dimension strictly decreases. No step reconstructs
  a unique history from a child state. Bad anchor draws are charged at entry.
- [FourRecovery](experiments/FourRecovery.lean) proves the numerical bound
  for 67 distinct positions, composes disclosure with the stage and applies
  the knowledge theorem. [FourReview](experiments/FourReview.lean) checks
  the signature, verifier and axioms.

### Weight choices and the boundary with the inner proof

[Binary.Sum](library/Review/Library/Binary.lean) has public coefficient tables for squares
and linear terms. A packed linear functional can use zero square coefficients.
This interface does not implement a general product of two different maps.
The cubic is evaluated directly. The 10 anchors remain separate, and only
pending fresh evaluations enter the next sum with independent random weights.
[fixed_batch](experiments/FourLimits.lean#L16) gives a cancellation
for every fixed vector. The final 5 evaluations remain separate when the
whole final column is disclosed. There is no terminal linear solve or
determinant hypothesis in this verifier.

**Open work.** A concrete encoder still needs the list and determination
bounds. The fixed word is unauthenticated. This is a single stage, with
no link to a successor commitment. [two_valid](experiments/FourLimits.lean#L32)
shows why agreement alone cannot supply the inner proof's ideal witness.
For the zero functional, one word can agree with each of two arbitrary tables
on disjoint sets of 17,408 positions. This example concerns the unpinned
relation, before conditioning on inherited evaluations.

A possible next reduction would bind the received word, sample the 10 anchors
and bind their replies **before** the inner queries. On the good entry event
[the pinned list has at most one table](library/Coding/Inherited.lean#L77). The full pin data could then identify
the witness for the inner reduction, with an explicit check that extraction
returns a pinned table satisfying the public prefix. This requires splitting
the entry draw from the current sum-dependent key and proving composition.
The current theorem does not assert that link or a Rust implementation.

## Optional Fiat–Shamir application

The [compression domain](library/Review/Library/Compression.lean) fixes the ideal oracle widths.
[Blake3](library/FiatShamir/Blake3.lean) specifies framing and accounting. The 128-bit challenge
overlaps the 256-bit state. The [application](examples/FiatShamir.lean)
encodes EvalCheck coefficients and instantiates the same reduction with this
oracle. Review the encoding, statement binding and
[separate claim](examples/FiatShamir.lean#L27) when using this version.

Here `T` counts all distinct raw keys and `N` counts those with counter 0
and flags 24, including malformed attempts. The [proof](examples/Proofs/FiatShamir.lean#L158)
bounds failure by the expectation of `N * (d − 1) / |F| + T * (T + 1) / 2^256`.

## Recheck

```sh
lake --wfail build
lake env leanchecker --fresh examples.Proofs.FiatShamir
lake env leanchecker --fresh experiments.FourRecovery
```

The build includes the [audit](experiments/Review.lean) of Identity, EvalCheck
and chained EvalCheck. It checks the local
imports, the form and location of the claims, use of `Reduction.verify`,
the exact type of each proof and its axioms. It permits only `propext`, `Classical.choice` and `Quot.sound`.
The second command replays all three proofs and their imports in a fresh kernel.
The third replays the folding example and its adaptive knowledge proof.

Review the definitions for protocol intent. The claims leave completeness,
zero knowledge, extraction efficiency, concrete hash security and correspondence
with deployed code open. Keep the specifications, audit, toolchain and dependency
pins under human control. Build untrusted submissions in isolation because
Lean scripts and tactics can execute code.
