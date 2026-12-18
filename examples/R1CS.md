# Binary R1CS to one unpacked bit functional

Read the [statement](R1CS.lean#L33), [output](R1CS.lean#L72),
[protocol](R1CS.lean#L143) and [security claims](R1CS.lean#L163).
The [composition proof](Proofs/R1CS.lean#L271) uses one shared oracle log.

## What the continuation must establish

A public handle $h$ includes the public input and fixes a bit vector $w$
before the oracle experiment. The [input](R1CS.lean#L16) requires a one
in position zero, agreement on the public prefix, every multiplication gate
and every copy constraint. Each form is the XOR of the listed bit positions.

The output is $(h,D,v)$. Downstream extraction must recover the same $w$,
including the one and the public prefix, and show

$$
\sum_j D_j\,\mathrm{bit}(w_j)=v .
$$

The [Frobenius switch](Inner.md) consumes this field equation on unpacked bits. Binding to $h$ is ideal.
The [public reduction theorem](Proofs/R1CS.lean#L192) proves that changing
the interpretation of handles leaves the whole verifier algorithm for this
stage unchanged. The reserved `later` keys allow a continuation to add its
own challenge types. Its knowledge cost is added on the same log.

## How the verifier gets the equation

1. Sample $y$ uniformly in $F^{p+t}$. For each of 64 lanes, take the
   multilinear evaluation of the residual $AB+C$ at $y$ and of the copy
   parity at the first $p$ coordinates of $y$. A failed Boolean constraint
   provides one nonzero residual table before this draw.
2. Run the [univariate skip](Sumcheck.md#optional-skip) on the gates. Use
   the same point $z$ outside the lanes for the copy polynomial. The copy
   polynomial must evaluate to zero. This extra condition travels through
   [ordinary sumcheck](Sumcheck.md#plain-sumcheck) without a prover message.
   The [joint skip proof](Proofs/R1CS.lean#L85) uses the gate difference if
   it is nonzero, and otherwise the copy polynomial. One collision suffices
   to bound failure even though the challenges are shared.
3. Write $A,B,C$ for the terminal table values, $K$ for the copy value,
   $S$ for the terminal target and $e$ for the accumulated nonzero weight.
   The prover sends $a,b$ before the oracle draws $(\beta,\gamma,\delta)$
   uniformly in $F^3$. The desired equation in characteristic two is

$$
A+\beta B+\gamma e C+\delta K
= a+\beta b+\gamma(S+eab).
$$

The left side is linear in the bits. [Transpose](R1CS.lean#L86) evaluates
it on each unit vector to obtain $D$. The [contraction theorem](Proofs/R1CSAlgebra.lean#L66)
proves the equation for arbitrary witness bits. If the affine difference
vanishes identically, then $A=a$, $B=b$, $S=e(AB+C)$ and $K=0$.
Otherwise it vanishes on at most a $1/|F|$ fraction of challenges.

## Error and scope

For $q=|F|$ the additional knowledge error is bounded by the expectation of

$$
N_{\rm packet}\frac{p+t}{q}
+N_{\rm skip}\frac{126}{q-64}
+N_{\rm round}\frac{2}{q-1}
+N_{\rm mix}\frac1q .
$$

Each count is the number of distinct charged keys of that kind, including
abandoned attempts. The round count covers dimensions below $p+t$.
The field is finite of characteristic two with 127 distinct interpolation
nodes. The model uses a fully uniform packet point. Instantiating Ironwood's
seven fixed coordinates needs a separate argument that the fixed prefix
preserves nonzero binary residuals. The proof does not cover packing,
commitments, the concrete transcript or implementation equivalence.

Run `lake --wfail build` in DriftLab to check the proofs and the
[signature and axiom audit](../experiments/SumcheckReview.lean).
