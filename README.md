# Drift

Drift is a Lean library for proving the security of cryptographic protocols. When a hash takes the place of a verifier’s random challenge, a prover can try many messages, examine the challenge each would produce, and publish only its favorite transcript. How much does one more try buy?

## The potential of a transcript

Consider a verifier that opens a committed table at a random position. The fraction of positions that pass is a natural score for the commitment. In a protocol with many rounds, the author chooses a score appropriate to each stage and proves that an accepting forgery has terminal score at least one. The mathematical task is to bound how far an adaptive prover can raise that score.

A Drift soundness certificate carries a pair of nonnegative quantities $(\sigma,\delta)$, evaluated on the log of base-oracle queries and answers. The **score** $\sigma$ measures progress already visible at this stage. The **carried risk** $\delta$ accounts for progress that may become visible as later challenges are revealed. For example, when a challenge is drawn in several pieces, the certificate can carry the conditional expected gain given the pieces seen so far.

Fix the history and a prover message $m$. Write $(\sigma',\delta')$ for the potential after the random challenge $c$. The round certificate proves

$$
\mathbb E_c\!\left[\mathbf 1_{\mathrm{accept}(c)}
  \bigl((\sigma'-\sigma)_+ + \delta'\bigr)\right]
\;\le\; \varepsilon + \delta_m .
$$

Here $x_+=\max(x,0)$, the indicator selects challenges that pass the round’s filter, and $\varepsilon$ is the round’s fresh error allowance. The author may assign carried risk $\delta_m$ to message $m$, subject to $\sum_{m\in S}\delta_m\le\delta$ for every finite set of distinct messages $S$. This is why the two coordinates matter. A prover can try several messages, but the same incoming risk must cover all their allocations. A drop in score on one challenge cannot cancel a gain on another. [Round certificates](Drift/Core/SoundSpec.lean)

## Higher-order reductions

A reduction is a Lean function of type `A → Interact O B`. Given an input, it describes an interaction over oracles `O` that can return a value, exchange a prover message for a public challenge, or check auxiliary data such as a Merkle opening. The protocol defines the interaction. A separate certificate states its entry potential and the exit potential for each possible result.

For example, suppose an inner protocol reduces a claim about a private witness to a linear equation on that witness. The inner protocol is sound, but its messages can reveal witness values. A zero-knowledge outer protocol can take the inner reduction as a function argument. It commits to the witness and random pads, runs the reduction with each private message $m_i$ published as $m_i+r_i$, and checks that removing the committed pads yields an inner transcript whose final equation holds for the committed witness.

The outer soundness proof can then be written once for any inner reduction with the required certificate. At the call site, the inner reduction’s exit potential is the outer continuation’s entry potential. Lean’s `bind` connects the two computations, and `SoundCert.bind` connects their proofs. The masking certificate preserves the inner round’s soundness error. To establish zero knowledge, the outer protocol supplies a simulator for the verifier’s whole view, including the masked messages, commitments, and openings. [Interactions](Drift/Core/Interact.lean) · [Certificate composition](Drift/Core/SoundSpec.lean) · [Additive masking](Drift/Core/OtpMask.lean) · [Zero-knowledge simulation](Drift/LinearZK/MultiStage.lean)

## From rounds to a verifier

For Fiat–Shamir, the author specifies how messages enter a chained hash transcript and how challenges are read from it, then proves that this plan respects the round certificates. [Fiat–Shamir compilation](Drift/Core/Chained.lean)

The resulting soundness theorem concerns the non-interactive verifier running against an adversary with access to the same random oracle. Its bound charges the number of fresh Fiat–Shamir queries times a certified rate, with separate terms for hash collisions and related bad events. Repeating a query returns its recorded answer. The bound applies even when the prover uses those answers to decide what to try next and when to stop. [Adaptive drift bounds](Drift/Core/Drift.lean) · [Verifier security definitions](Drift/Core/Spec/Protocol.lean)

Drift also includes agreement and sampling bounds for error-correcting codes, simulation arguments for zero knowledge, and security games for digital signatures. [Coding](Drift/Coding.lean) · [Zero knowledge](Drift/LinearZK.lean) · [Signatures](Drift/Core/Spec/Signature.lean)

## Build

Run `lake build` from the repository root. Use `import Drift` in a dependent Lean project.
