# Drift (v3)

**Drift v3** is a higher-order functional Lean 4 (`v4.36.0`) framework for public-coin interactive oracle reductions, white-box protocol transformations (one-time-pad masking, public-coin vector telescopes, and chained Fiat–Shamir lowering), partial-word proximity coding, and compositional multi-stage zero-knowledge simulation.

## Architecture

1. **Minimal Verifier-Centric Trusted `Spec` (`Drift.Core.Spec`):**
   - `Spec/ROM.lean`: Finite distributions `Draw Ω`, indexed random oracles `Oracles`, lazy query logs `Log O`, deterministic verifiers `VAlgo O α`, and adaptive adversaries `PAlgo O α` (`evalMean`, `evalProb`, `EveryLeaf`).
   - `Spec/Protocol.lean`: Verifier-centric non-interactive ROM security (`Complete`, `DistComplete`, `KnowledgeSound`, `AdaptiveKnowledgeSound`, `Sound`, `AdaptiveSound`) parameterized directly by `verify : X → Proof → VAlgo O Bool` — zero reduction or martingale scaffolding inside the trusted spec.
   - `Spec/Merkle.lean`: `BitPath`, `MerkleProof`, single-path `verifyPath`, and deduplicated bottom-up `verifyMultiproof`.
   - `Spec/ZK.lean`: Programmable ROM simulator `SimAlgo O α` and two-phase adaptive `ZeroKnowledge` (`εPre` and `εPost`).

2. **Functional Effect-Tree Reductions, Hoare Framing, & `[IsPotFrozen]` Automation (`Interact.lean`, `SoundSpec.lean`):**
   - Public-coin interactive oracle reductions are ordinary Lean functions `In → Interact Base Out` in a 3-constructor Free Monad (`ret`, `round`, `check`).
   - Because `Interact Base` is a `LawfulMonad`, protocols compose via `do`-notation, lexical scope (no manual context threading or `Retain` wrappers), `loop`, dependently-typed `dloop`, and **higher-order black-box reduction callbacks** `(SubIn → Interact Base SubOut) → Interact Base Out`.
   - `SoundCert H inRoots outRoots P Q p` provides external Hoare-triple soundness certificates (`bind`, `loop`, `dloop`, `conseq`, `zeroWhen`, `orBool`, unified `frame`, `ofEmpty`, `merklePathsOpen`, `merkleMultiproofOpen`) using `CleanStepAvoiding` to freeze Merkle extractions even on unqueried or fabricated roots.
   - Typeclasses `MemRoots`, `IsValFrozen`, `IsPropFrozen`, and `IsPotFrozen` (`retAuto`, `simpleRoundAuto`, `conseqPreAuto`, `zeroWhenAuto`, `orBoolAuto`, `frameAuto`, `merklePathsOpenAuto`, `merkleMultiproofOpenAuto`) synthesize root-membership and freezing obligations automatically.

3. **White-Box Effect Handlers, `RoundBudget` Decoupling, & `PubTele` (`OtpMask.lean`, `Chained.lean`, `PubTele.lean`):**
   - **OTP Masking & Public-Coin Vector Telescopes (`MaskPlan`, `MaskCert`, `VecTy`, `PubTele`):** Author an oracle-free algebraic subprotocol once; `VecTy F` automatically synthesizes `AddCommGroup`, `Module F`, and `Fintype` on pad spaces, `MaskCert` derives both standalone unmasked soundness (`toUnmaskedSoundCert`) and closure-free OTP-masked wire soundness (`wire_sound`, `otpMask_sound`) at identical error `ε`, `PubTele` derives the honest additive OTP pad encryption `encPad` + completeness identity `replay_simWire`, and `Chained.MaskSpongePlan` (`wire_aligned`, `HasMaskSponge`) lowers `MaskPlan.wire` directly to `.fs` with zero `Eq.rec`.
   - **Chained Fiat–Shamir Compiler (`RoundPlan`, `SpongePlan`, `SpongeAligned`, `RoundBudget`, `HasSponge`):** Lowers any `Interact Base α` + `SoundCert` directly to one shared chained sponge oracle `.fs : (Digest × Block) → Out` on `Chained.realOracles Base Block SQ` via `CleanSeed` forest acyclicity (`atomic_sound_at_seed`). `RoundBudget` (`SoundCertFitsBudget`, `SpongeFitsBudget`, `SpongeAligned.of_fitsBudget`) decouples Hoare ghost rewrites from sponge block framing, while `RoundCodec` + `CompactProd` + `HasSponge` (`SpongePlan.auto`) synthesize flat proof types and `SpongePlan`s automatically via typeclass inference.

4. **Partial-Word Coding & Sharp `3 B (B - 1)` Weighted Triples (`Drift.Coding`):**
   - Partial received words `D → Option α`, `score_evenOdd` column-paired round preservation, continuous Johnson agreement-mass bounds (`johnson_mass`, `rs_johnson_mass`), sharp `3 B (B - 1)` weighted code-line triples (`weighted_code_line_triples_all`), shared OOD probes, PoW tags, batching, and hypergeometric `OpeningSet` query bounds (`uniform_hit`, `remainingQueryError_bound`).

5. **Compositional Multi-Stage Chained ROM Zero Knowledge & Duplex Security (`Drift.LinearZK`):**
   - Running-kernel affine cosets (`uniformCoset`, `linear_surjection_step`), unsalted position-indexed Merkle commitments achieving exact `1 / |F|` per-query leaf-guessing error, and `FiberMultiStageSpec` / `ChainedMultiStageProto` / `TriangularMultiStageProto` proved directly on `Chained.realOracles`.
   - **Causal Bad-Tape Telescoping (`CausalTape.lean`):** `tapeDraw_prob_bad_le_sum`, `prefixView`, and `zeroKnowledge_of_causal` bound multi-stage bad-challenge probabilities from 1D prefix-conditioned step bounds with zero `IsIndepCoord` or `Function.update` non-interference proofs.
   - **Split-Exact `dloop` Linear ZK Calculus (`MaskStep.lean`):** `MaskStep.ofSplit`, `comp`, `loop`, `dloop`, `close`, `ofSplit_nonvanishing`, and `nonvanishing_pullback` compose backward-marked round surjections and kernel leaf-hiding witnesses round-by-round.
   - **Duplex Verifier-Trace & Joint Security (`DuplexSponge.lean`):** `Duplex.StreamAccepts` (`bind`, `loop`, `dloop`, `to_verifyBool`) tracks chaining states forward across `SpongePlan` composition, and `Duplex.jointSecurity_triangular_causal` certifies `AdaptiveKnowledgeSound` and causal `ZeroKnowledge` on the shared `MultiStageChainedOracles` ROM instance.

The core also includes generic random-oracle signature games and the seeded signature compiler in `Drift.Core.Signature`.

## Build

Run `lake build` to check the framework and the reduction rendering library. Ironwood and Signature run their own protocol tests and kernel axiom audits against the pinned framework.
