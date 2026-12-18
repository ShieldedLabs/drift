# From binary R1CS to one packed linear claim

Read the [composition](Inner.lean#L41), [security statements](Inner.lean#L50)
and [proof](Proofs/Inner.lean#L13). The first stage is the
[R1CS reduction](R1CS.md). The second is the [Frobenius switch](Frobenius.lean#L96).
They share one oracle log, including abandoned attempts.

## What is proved

The input requires a Boolean witness satisfying the public prefix, affine
unit, multiplication and copy checks. The handle fixes those bits before
any oracle answers. The output is a handle, a public vector $q$ and a target
$v$ for $N$ packed words. [Its relation](Frobenius.lean#L41) requires

$$
W=\operatorname{pack}(\operatorname{fixed}(h)),\qquad
\operatorname{publicHolds}(h,\operatorname{unpack}(W)),\qquad
\sum_{u=0}^{N-1}q_u W_u=v .
$$

The [reduction theorem](Proofs/Inner.lean#L13) bounds the cost of reaching
this claim. The [knowledge theorem](Proofs/Inner.lean#L19) takes any sound
continuation that extracts such packed words. The composed extractor unpacks
them and returns the original bit witness. The [public reduction proof](Proofs/Inner.lean#L30)
shows that changing the ideal opening map leaves the entire verifier algorithm
up to this point unchanged.

## Why seven rounds work

In a field of size $2^{128}$ let $\phi(x)=x^2$ and
$\operatorname{Tr}(x)=\sum_{j=0}^{127}\phi^j(x)$. The
[basis assumption](Frobenius.lean#L20) is
$\operatorname{Tr}(\tau_i e_j)=[i=j]$. Bit $128u+j$ has coefficient $D_{u,j}$
and contributes $e_j$ to word $W_u$ when set. Lean proves
[both packing identities](Proofs/FrobeniusAlgebra.lean#L28).

The [entry identity](Proofs/FrobeniusAlgebra.lean#L55) rewrites the bit
equation as a zero residual

$$
\sum_{j=0}^{127}\phi^j(\langle Q_j,W\rangle+c_j)=0,
\quad Q_j[u]=\sum_i\tau_i\phi^{-j}(D_{u,i}).
$$

Only $c_0$ holds the initial target. The other offsets start at zero.
With $2s$ active slots, split the residual as $L+\phi^s(U)$, where the
upper half starts its exponents again at zero. The prover sends a proposed
$U$ called $m$. After the fresh challenge $r$, the verifier
[combines each pair](../library/Review/Library/Frobenius.lean#L27) with multiplier $\phi^{-j}(r)$.
It adds $rm$ to offset zero and $m^2$ to offset $s-1$. At $s=1$ both
additions go to the same offset. The [new residual](Proofs/FrobeniusAlgebra.lean#L121) is

$$
(L+\phi^s(m))+r(U+m).
$$

If two different challenges made this zero, then $U=m$ and
$L=\phi^s(m)$, so the old residual would already be zero. A false claim
therefore survives for at most one challenge. Seven halvings leave the
ordinary packed dot product.

## Error and remaining assumptions

The additional switch cost is $\mathbb E[N_{\rm switch}]/2^{128}$,
where $N_{\rm switch}$ counts [distinct switching keys](Proofs/Inner.lean#L57)
at the seven active levels. A single path with no other attempts contributes
$7/2^{128}$. Add the [R1CS cost](R1CS.md#error-and-scope) and the continuation's
cost on the same log. Keys reserved for the continuation have zero inner cost.

This proof assumes a trace-dual basis, ideal binding and custom uniform
oracles. The packet point is fully random. Ironwood's seven fixed packet
coordinates, concrete field representation, commitment binding, transcript
implementation and Rust equivalence remain outside the theorem.
The scope is knowledge soundness only.

Run `lake --wfail build` in DriftLab for the proofs and the
[import, signature and axiom audit](../experiments/SumcheckReview.lean).
