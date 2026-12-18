# How far can conditioning take DriftLab?

**One real number per boundary is enough for the soundness interface tested here.** Branching works well with conditional expectation. The important choice is what information to condition on and which future choices the prover still controls.

The library defines [potential](../library/Review/Framework/Reduction.lean#L24) and [drift](../library/Review/Framework/Soundness.lean#L21). The [Lean experiment](Conditional.lean) compares the previous formulation, proves a characterization of soundness, and tests a second potential on the same search.

## A branch at which the distinction matters

Suppose the prover wins by finding a key whose two independent fair bits are both true. It sees a true first bit on each of two keys. What is the probability of winning?

| Continuation from the very same history | Conditional probability |
| --- | ---: |
| Finish just the first key | 1/2 |
| Finish either key as needed and submit a winner if possible | 3/4 |
| Deliberately submit a claim that always fails | 0 |

The second probability is \(1-(1-1/2)^2\). Selecting a winning key after looking at both answers changes the law of the selected key. Conditioning is exactly how to handle that selection.

DriftLab’s [selectedOnly example](Split.lean#L217) looks at both keys completely. The probability of a win is \(7/16\). The selected key's first bit is true with probability \(3/4\), so giving it \(1/2\) on those histories accounts for \(3/8\). The gap is \(1/16\). This refutes that particular accounting rule. The [other counterexample](Split.lean#L201) clips the change in the scalar potential at zero. It refutes that clipping rule.

### One actual probability fixes the example

For each key already tried, let \(p_k\) be the probability it would win if its missing bits were revealed. A known false makes it zero, one true with the other bit unseen gives \(1/2\), and two true bits give one. Exclude untouched keys. Use

\[
U(h)=1-\prod_{k\ \mathrm{tried}}(1-p_k).
\]

Given the history, the unseen bits remain independent. This is a conditional probability for the set of keys tried so far. That set can grow. A fixed prover may choose to do less than finish all those keys.

* At the second query for a key, the conditional mean of \(U\) stays put. A repeated query leaves the log unchanged.
* At the first query for a new key, the conditional mean rises by exactly \((1-U)/4\). The new key matters only if all current keys would lose.
* A replayable winning submission forces \(U=1\).

[TwoBits.step](Conditional.lean#L219) proves the exact update in either query order. [TwoBits.bound](Conditional.lean#L300) proves the original adaptive bound

\[
\Pr[\mathrm{win}]\le \tfrac14\,\mathbb E[\#\mathrm{\ distinct\ keys\ tried}].
\]

In this alternative proof the first reduction accounts for all tried keys. The second has nonpositive change on every replayable submission. The middle potential is \(U\) for a returned witness and zero for no witness. The [main example](Split.lean#L140) instead uses half the number of true first bits, even when the witness is absent. Both potentials yield the same bound. The formula uses independence for this particular test. The general theorem below has no assumption of independence between candidate wins.

## Two different uses of expectation

**At a chronological prefix**, a fixed prover has a remaining algorithm. Condition on the entire history and that continuation. [Algo.expect_bind](../library/Proofs/Framework/Lemmas.lean#L121) proves that running two algorithms in sequence equals averaging the second algorithm's conditional expectation over the first algorithm's output and log. This also accounts for the cache. A known answer selects a branch deterministically.

That is the useful idea in Quirky, §4.2.3, claims 21–22. Weight a continuation by the probability of reaching it, keeping the updated prover state. Quirky also proves that the processes being compared have the same regression behavior. DriftLab needs no regression operator here. Its adversary can simply make another query. Its inductive `Algo` represents well-founded executions. Each new key gets a uniform answer from its finite, nonempty output type. Repeating the same query returns the recorded answer.

**At a reduction boundary**, the current [Sound](../library/Review/Framework/Soundness.lean#L31) compares both sides on the *same final log*, even if later queries revealed something. The boundary can depend on the witness extracted downstream. Its value need not be computable when the prover first traverses that boundary. In particular a scalar boundary value and a conditional expectation at an earlier query prefix serve different roles.

## The scalar interface

Let \(u(L,x,a)\) and \(v(L,y,b)\) be the input and output values. For every adaptive prover and every choice of downstream witness \(b\) after seeing the final result, require

\[
\mathbb E[v(L,y,b)-u(L,x,a)]\le\mathbb E[f(L)].
\]

Here \(a\) is the result of extracting from \(b\), with no extraction if \(b\) is absent. The left side is the drift. The function \(f\) on the right is an ordinary expression over the log. [Composition](../library/Proofs/Framework/Theorems.lean#L125) adds the two expressions because exactly the same middle potential occurs once with each sign.

**Why a rejection cannot pay for a bad acceptance.** Choose the terminal witness on acceptance and choose none on rejection. The standard endpoint values are then both zero on rejection. On acceptance the difference is one precisely if extraction fails to supply a valid witness. [knowledgeBound](../library/Proofs/Framework/Theorems.lean#L140) verifies this directly. Fixing a terminal witness on every path would lose this argument.

**What happened to the positive part?** For a scalar \(\Phi\), write \(r=\Phi(\mathrm{none})\) and \(s(b)=\Phi(b)-r\), suppressing the public state and log. The chooser can use its proposed witness or decline it. The better increment on that history is

\[
\max\{\Delta r+\Delta s,\Delta r\}=\Delta r+\max\{\Delta s,0\}.
\]

The chooser can make that decision separately on each history. This recovers the earlier two-part rule with risk \(r\) and score \(s\). [sound_iff_clipped](Conditional.lean#L35) proves both directions for the same \(f\). A nonzero value at none can be useful. It captures value that survives even if there is no witness.

[signed_le_clipped](Conditional.lean#L29) proves the pointwise inequality that transfers every earlier bound to the scalar sum. A signed increase is at most its positive part. The converse holds for the decomposition just described. Arbitrary pairs can impose a stronger condition. For example changing a witness-independent pair from \((1,0)\) to \((0,1)\) has scalar change zero and old gain one.

## Exactly how strong is a local conditional proof?

For a fixed strategy and event, the conditional probability of eventual success has unchanged conditional mean at each step. A strategy-independent bound must handle *every* next action. The useful generalization is the best attainable conditional expected payoff, allowing the prover to stop. This is a [Bellman value](https://introml.mit.edu/_static/fall23/LectureNotes/chapter_Markov_Decision_Processes.pdf#page=5). After subtracting \(f(L)\) it can be negative.

[bellman](Conditional.lean#L78) and [sound_iff_local](Conditional.lean#L157) give an equivalence in the present model. Assume a nonempty submission type and a uniform upper bound on the terminal signed increment minus \(f(L)\). The latter holds, for instance, for potentials in \([0,1]\) and nonnegative \(f\). Then `Sound R f` holds **if and only if** there is a single real function \(V(h)\) with all three properties.

1. \(V([])\le 0\).
2. At each clean history, for every fresh query, the conditional mean of the next \(V\) is at most the current \(V\).
3. At each clean history, \(V\) covers the payoff from submitting any input and proof now. Run verification in the current oracle cache, average over any new answers, and allow the best witness choice *inside* that average. Subtract \(f(L)\) on the full resulting log.

The easy direction follows by induction on the algorithm. For the converse take the supremum over continuation algorithms from each history. A prover can ask any one query and then use a different nearly optimal continuation for each answer. Thus the mean of the child values cannot exceed the parent value. The same approximation argument handles the final witness choice. Neither a maximizing algorithm nor a common finite query limit is required.

This theorem concerns the current classical `Algo` model. It gives no convergence claim for potentially infinite executions. The exact \(V\) can depend on the entire remaining protocol, and defining it by a supremum can be as difficult to evaluate as the original soundness problem. It establishes expressive power. Finding a simple potential for a reusable subreduction still takes work.

## What survives from Ironwood

The fold certificate (`ironwood/lean/Protocols/Outer/FoldRound.lean#L966`) keeps the parent's agreement score after the out-of-domain (OOD) probe. It also carries the sum, over replies and allowed nonces, of positive excess over a per-reply allowance. In the pinned Drift source [replyGain](../Drift/Coding/Triples.lean#L657) averages a positive increase in [agreement score](../Drift/Coding/RS.lean#L106). Those terms are generally different mathematical quantities. Several can contribute simultaneously. Their sum has no automatic interpretation as the probability of one event.

DriftLab uses one real-valued boundary field, signed expected change, and the choice of an optional witness. Use conditional probability when the event is clear and allow sums of expected gains when they make a proof shorter. [The next test](Folding.md) is the two-move fold with the same OOD reply reusing the same challenge for a fixed nonce. Its proof must account for out-of-order queries and establish when the partial word is fixed. The scalar theorem does not discharge those protocol-specific obligations, and this experiment does not port Ironwood.

Run `lake env lean experiments/Conditional.lean` from DriftLab. The default Lake build also checks this experiment.
