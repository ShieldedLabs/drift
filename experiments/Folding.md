# A scalar boundary for the binary fold

Every boundary has one [potential](../library/Review/Framework/Reduction.lean#L24). Its [drift](../library/Review/Framework/Soundness.lean#L21) is the expected change in potential. The expression bounding drift may depend on the final log. Averaging it in stages preserves information about adaptive retries.

DriftLab proves [composition](../library/Proofs/Framework/Theorems.lean#L125) and the [endpoint guarantee](../library/Proofs/Framework/Theorems.lean#L140). The [four-fold knowledge theorem](FourFolds.lean#L64) now has an
[adaptive proof](FourAdaptive.lean) and a [disclosure proof](FourRecovery.lean).
The discussion below records the motivating calculation and other possible
protocols. For the implemented handling of out-of-order keys, see
[the review](../REVIEW.md#adaptive-knowledge-theorem-for-the-four-fold-stage).

## What the boundary measures

Fix the paired received word for this analysis. At an ordinary boundary use the best agreement value among candidates satisfying the current equations. For example, with floor $f$ and target $J$ the value of agreement count $s$ is

$$
V(s)=\frac{(\min(s,J)-f)_+}{J-f},\qquad x_+=\max(x,0).
$$

Take the maximum over eligible candidates, or zero if there are none. This is Carbon's state score (`epoch/carbon/Carbon/RetireOne.lean#L102`). It can also be read as the fraction of the levels $f+1,\ldots,J$ reached. No threshold needs to be sampled. A proof about extraction can restrict the eligible candidates, provided the exclusion is preserved along the fold.

The boundary field is

```lean
potential : Log O → Public → Option Witness → ℝ
```

For every adversary and downstream witness rule, compare the two values on the same final log, with witnesses related by extraction.

$$
\mathbb E[\Phi_{\rm out}-\Phi_{\rm in}]\le\mathbb E[C(L)].
$$

The difference is signed. For a particular attempt we will upper-bound it by a **positive** gain because the prover can discard that attempt. Mixing those two uses of subtraction is where a naive scalar proof loses tightness.

## Averaging one query at a time

Write $C\preceq D$ if every adaptive algorithm has $\mathbb E[C(L)]\le\mathbb E[D(L)]$ when each fresh oracle answer is uniform on its output type. [Sound.mono](../library/Proofs/Framework/Theorems.lean#L52) turns a proof of `Sound R C` into one of `Sound R D`. Addition preserves this order, so the expressions can be simplified before or after composing reductions.

For each distinct queried key $k$, let $h_k$ be the history just before its first answer $a_k$. Let $X(h,k,a)\ge0$ be a function fixed before that answer. It may maximize over candidates that could be selected later. Write

$$
G(h,k)=\mathbb E_{a\mid h,k}X(h,k,a).
$$

Then

$$
\mathbb E\sum_{k\text{ queried}} X(h_k,k,a_k)
=\mathbb E\sum_{k\text{ queried}} G(h_k,k).
$$

Condition at the point where the algorithm has decided to ask the question. The remaining algorithm can stop, return to earlier branches, or select its output using later answers. [Algo.expect_sumFresh](../library/Proofs/Framework/Theorems.lean#L25) proves this identity for the chronological log. Repeated keys contribute zero to both increments. Include the verifier's queries.

Now suppose one parent answer $p$ enables keys $k$ with distinct labels $b$. Suppose $G(h_k,k)\le g(p,b)$ uniformly over intervening histories, with the function $b\mapsto g(p,b)$ determined when the parent answer arrives. Give each new child key a nonnegative allowance $c$. Define

$$
D(p)=\sum_{b\text{ legal at }p}(g(p,b)-c)_+.
$$

When the parent assignment holds, the sum of the conditional means of the children actually tried is at most $c$ times their count plus $D(p)$. [sum_le_add_excess](../library/Proofs/Framework/Theorems.lean#L40) uses the fact that each label can contribute its excess at most once. Combining this deterministic inequality with the identity above gives

$$
\sum_{\rm children\ tried} X
\ \preceq\ c\,Q_{\rm child}+\sum_{\rm parents\ tried}D(p).
$$

The rightmost sum again ranges over fresh queries. Repeat the same rule one level earlier. For a unique next message with zero allowance, the sum has one term and simply takes a conditional expectation. For a bounded menu of replies the sum preserves the individual excesses. The prover never has to enumerate the menu.

For this additive argument $D$ is the least nonnegative allowance that covers every subset of legal children at these prices. The subset containing exactly the positive excesses attains it. An optimal cheating strategy may achieve less.

## Applying the rule to Codex

The actual verifier (`epoch/Codex/folding/BinaryFold.lean#L243`) binds a packet $m$ consisting of the subject and inherited slopes. The fresh variant gets a vector of probe points $z$, binds one whole reply $e$ and nonce $\nu$, then gets a tag and scalar $r$. The same $r$ drives every equation. In the skip variant the packet and nonce go straight to the closing query.

Write $s$ for the input agreement value. For the selected child let $s'$ be the best agreement after all equations required at this cut. For each actual attempted key use the nonnegative payoff

$$
X=\mathbf 1_{\rm pass}(s'-s)_+.
$$

The selected improvement is at most the sum over all attempted keys. This does not multiply the rate by the number of possible replies. We count actual distinct keys, including failed tags, whether or not the prover later submits them.

**First average the mix**, if the next operation takes independent weights $\lambda$ with exactly one address per accepted fold. Collect the expected gain for that fixed attempt. When the weights arrive in a later query, the sum over actual mixes is bounded in expectation by the sum of these conditional means over accepted folds. Some folds may never be mixed. Nonnegativity justifies including them. When the weights come from the same answer, evaluate the joint law directly. Both give the same price under the prescribed product law.

**Then average the tag and scalar.** Write $G(m,z,e,\nu)$ for that conditional mean with the mix included. With $q=|F|$, tag pass probability $\theta$, line cap $B$ and best compatible gain summed over scalars $S_{z,e}$, the application must prove

$$
G(m,z,e,\nu)\le\epsilon_r+\frac{\theta}{q}(S_{z,e}-B)_+ .
$$

This is the role of Estimate.charge (`epoch/Codex/folding/BinaryFold.lean#L484`). With separate equations the target is $\epsilon_r=\theta B/q$. With a mix and the required candidate bound $K$, the stated target is $\theta(B+K/q)/q$. mix_gain (`epoch/Codex/folding/BinaryFold.lean#L385`) can give a tighter correction by counting only candidates that improve on the best separately passing gain. Do not add that correction again if it is included in $G$.

**Finally average the probe.** With $N$ legal nonces for each reply, move the excess to the probe that enabled it.

$$
D(m,z)=\sum_{e,\nu}(G(m,z,e,\nu)-\epsilon_r)_+
\le \frac{N\theta}{q}\sum_e(S_{z,e}-B)_+.
$$

The weighted-triples bound (`epoch/Codex/folding/BinaryFold.lean#L459`) controls the expectation of the entire sum over replies by $\tau/b_B$. Here $\tau$ is the weighted off-line triple moment for the fixed packet and $b_B=3B(B-1)$ for $B\ge6$, or $B(B-1)$ for $1<B<6$. Use a uniform upper bound on the moment or keep the packet-dependent bound. Thus the conditional estimates yield

$$
\boxed{\mathbb E[s'-s]\le
\epsilon_r\,\mathbb E Q_r+
\frac{N\theta\tau}{q\,b_B}\,\mathbb E Q_z.}
$$

This display uses a uniform $\tau$ and the clean, uniquely attributable query model. It also assumes a rejected submission gives no positive improvement. It preserves the existing two-query calculation (`epoch/Codex/folding/BinaryFold.lean#L500`), including the one nonce factor and the absence of a separate reply-count factor. The Lean parameter in that file is one less than the number of legal nonces. Here $N$ counts the nonces themselves.

## How to keep small reductions independent

There is a useful choice of where to put the algebra. Let $A(L)=\sum_p D(p)$ over all eligible probe keys, including abandoned ones. The probe theorem gives $\mathbb E A\le\epsilon_z\mathbb E Q_z$. The fold theorem gives $\mathbb E[s'-s]\le\epsilon_r\mathbb E Q_r+\mathbb E A$.

* If the fold is proved as a unit, keep $A$ on the right of the inequality and apply the rule above.
* If the two reductions need separate simple rates, use the scalar **$s+A(L)$** at their shared boundary. The two inequalities are exactly the two signed soundness statements. The same $A$ cancels on composition. Include it even when the optional witness is absent. It is determined by the log independently of the final choice.

The same algebra splits a delayed mix. Keep the pre-fold baseline $s$ at the pending boundary and add the sum of conditional gains of all eligible accepted attempts, one term per distinct attempt. The mix then has nonpositive drift. The Codex handoff (`epoch/Codex/list-folding.typ#L944`) explains why a flat price per selected scalar can fail. For ordinary standalone retirement, Carbon's slice theorem (`epoch/carbon/Carbon/RetireBatch.lean#L163`) already charges a candidate violating several retired claims once. Its batch result (`epoch/carbon/Carbon/RetireBatch.lean#L258`) avoids a factor for the number of claims.

All attempted keys in these sums must be priced from their own prefixes, including the appropriate packet and baseline for each. The same argument then applies when a prover switches packets. The algebra concerns soundness on authenticated inputs. The next section spells out what an independent suffix proof needs.

This rearrangement explains why a single field suffices even though taking a maximum over compatible candidates and summing across distinct opportunities remain different operations. A bare local number such as $s+D$ for one selected probe loses the information needed to price its siblings. The **whole log** is what permits the field to stay scalar.

## Conditions that matter in the real composition

1. **Match each fresh key to one parent.** The key must bind the prefix, whole reply and nonce. For a typed oracle with a shortened state, a prover might query a descendant before its parent. [Chain.links](../library/FiatShamir/Chain.lean#L51) proves that the parent label on a clean chain was already fixed when the key was queried. [Chain.guarded](../library/FiatShamir/Chain.lean#L108) pays once for collisions across the log while allowing a nonnegative potential to rise or fall. In the earlier construction, fork_prefix (`epoch/Codex/DriftAudit.lean#L475`) addresses the past of a clean chained query. It does not identify the received word. Apply the averaging identity before restricting to final successful histories. For bad histories, stop at the first violation and bound the missing endpoint payoff separately.
2. **Fix the view in time.** The message, view and weights defining the pre-probe pool must be fixed at the relevant query or the estimate must hold uniformly over the allowed completions. The child may be chosen later. Maximizing over it inside $X$ accounts for this. A standalone suffix cannot simply trust an arbitrary incoming claim that its parent was queried. Require replay evidence in the proof, or bound the drift after composition where the parent has been established.
3. **Keep shared challenges shared.** Test.zip (`epoch/Codex/folding/BinaryFold.lean#L36`) intersects the equations before taking an expectation. Separate bounds for independently challenged tests can discard this saving. Similarly, the single continuation argument fails if a new prover choice can alter the mix key. At a stage switch, wait for the successor commitment, pin and link targets.
4. **Retain local estimates where they help.** Carbon's multi-fold anchor calculation (`epoch/carbon/stage-probe-budgeting.typ#L70`) controls a reusable opportunity across many possible packets. It can remain a scalar function of the prefix. Summing that same opportunity once per hypothetical packet would spoil the estimate. The excess rule sums over the children of a priced parent only after deducting their own allowance.

The correspondence with Ironwood (`ironwood/lean/Protocols/Outer/FoldRound.lean#L970`) is the sum of per-reply excesses and its division among distinct nonces. This calculation stays in the proof. It requires no separate risk field, verifier action or list decoder.

The concrete Codex proof status (`epoch/Codex/binary-fold.typ#L337`) matters. The weighted averaging and conditional implication are checked. Constructing the representatives for the actual outgoing score, proving the mixed estimate and connecting a stable committed view through the composed stages remain protocol work. This note preserves the algebra conditional on those results.
