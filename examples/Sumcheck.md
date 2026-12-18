# Sumcheck and the univariate skip

Start with [plain sumcheck](Sumcheck.lean#L136) or [the composition with the skip](LaneSkip.lean#L83).
Each has a [reduction bound](Sumcheck.lean#L144) and a [knowledge theorem](LaneSkip.lean#L100)
for any sound continuation. The continuation must check the terminal evaluation
against the same witness and supply its extractor. The [binary R1CS reduction](R1CS.md) carries an additional copy check through
these rounds and batches the terminal evaluations into one bit functional.

## What is fixed?

A public handle $h$ names a witness $w$. The [source](Sumcheck.lean#L24)
fixes the interpretation of **every** handle before the experiment. An adversary
can query many handles before it selects one. The verifier only uses the public
state, messages and challenges. The relation checks the witness returned by
downstream extraction against the selected handle. This is an ideal binding
assumption. No commitment construction is included.

## Plain sumcheck

The witness supplies tables $A,B,C$ indexed by $b$ bits. Given a public
point $y$ and target $s$, the [claim](Sumcheck.lean#L127) is

$$
s=\sum_{i\in\{0,1\}^b}\mathrm{eq}(y,i)\big(A_iB_i+C_i\big).
$$

The equality weight factors across coordinates. Write $e(y,r)=(1-y)(1-r)+yr$.
Initially the scale is one. Each [round](Sumcheck.lean#L88) handles the first
remaining coordinate, whose weight parameter is $y_0$.

1. The prover sends two coefficients $a,d$. The verifier reconstructs
   $g(X)=s-y_0(a+d)+aX+dX^2$. This enforces $(1-y_0)g(0)+y_0g(1)=s$.
2. The oracle samples $r$ uniformly where $e(y_0,r)\ne0$.
3. The [verifier](../library/Review/Library/Sumcheck.lean#L36) appends $r$ to the path, removes
   $y_0$, multiplies the scale by $e(y_0,r)$ and sets $s'=e(y_0,r)g(r)$.

The [actual quadratic](Sumcheck.lean#L50) folds each of the three tables
at $X$, uses the remaining weights and includes the incoming scale.
Agreement at $r$ therefore gives exactly the next assertion. After $b$ rounds,
the [terminal assertion](Proofs/Sumcheck.lean#L75) is

$$
s_b=\mathrm{scale}\,\big(\widetilde A(r)\widetilde B(r)+\widetilde C(r)\big).
$$

Here $r$ denotes the complete path. Each tilde denotes successive linear
interpolation of that table along the path. The scale is nonzero by construction.

## Optional skip

[The input](LaneSkip.lean#L24) asserts the weighted sum is zero in each
of 64 lanes. Interpolating each table entry across the lanes gives degree
at most 63, so the weighted sum of products plus the third table has
degree at most 126. The prover sends 63 values at extra nodes. Together
with 64 prescribed zeros these specify the [proposed polynomial](../library/Review/Library/Constraints.lean#L28).
One uniform point outside the lanes produces the ordinary sumcheck target.
The [new handle](LaneSkip.lean#L50) includes this point and retains the original witness.

## What the bounds count

The [shared polynomial test](BoundIdentity.lean#L31) carries a witness through
extraction. It uses the [Identity soundness estimate](Proofs/BoundIdentity.lean#L15)
on the allowed replies. Public state and message determine each key.
The skip and each remaining dimension have distinct tags. Equal keys reuse
their logged reply. Abandoned attempts count too.

In characteristic two, for a field of size $q$, the expected additional
knowledge error is bounded by

$$
\mathbb E\left[N_{\rm skip}\frac{126}{q-64}
       +N_{\rm round}\frac{2}{q-1}\right].
$$

The counts are distinct keys on the shared adversary and verifier log.
[Skip](Proofs/LaneSkip.lean#L105) excludes 64 points.
[Ordinary rounds](Proofs/Sumcheck.lean#L173) exclude one point.
Plain sumcheck has only the second term. The [composition proof](Proofs/LaneSkip.lean#L100)
adds the continuation's bound on this same log.

Run `lake --wfail build` from the DriftLab root to check the proofs and
[the theorem signatures and axioms](../experiments/SumcheckReview.lean).
