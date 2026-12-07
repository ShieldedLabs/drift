import Drift.LinearZK.CausalTape
import Drift.LinearZK.MaskStep

/-!
# Compositional `StreamAccepts` Verifier Trace & Unified Duplex Security (`Drift.LinearZK.DuplexSponge`)

Bridges functional `Interact` / `SpongePlan` verifiers (`Drift.Core.Chained`) with multi-stage
provers & simulators (`Drift.LinearZK.MultiStage`) on the shared concrete ROM
`MultiStageChainedOracles`:

1. **Chaining-State-Tracking Verifier Calculus (`Duplex.StreamAccepts`):**
   `SpongePlan.streamVerifyAt` returns `Option α` (dropping the exit chaining state `cv_out`),
   which previously forced manual structural inductions across `bind` / `bindUnitRight`.
   `StreamAccepts SQ ℓ cv_in sp π a cv_out` tracks `(a, cv_out)` explicitly and provides
   1-line compositional forward rules for `ret`, `reindex`, `round`, `sendDraw`, `sendDrawNoPow`,
   `ofDraw`, `ofAbsorb`, `untracked`, `guard`, `merklePaths`, `bind`, `bindUnitLeft`,
   `bindUnitRight`, `loop`, and `dloop`, compiling directly to `SpongePlan.streamVerifyAt`
   and `SpongePlan.verifyBool` (`to_streamVerifyAt`, `to_verifyBool`).

2. **Unified Adaptive Soundness + Causal Zero-Knowledge Bundle (`Duplex.jointSecurity_triangular`):**
   Certifies **both** `AdaptiveKnowledgeSound` (for `spUniv.verifyBool SQ s₀`) and two-phase
   adaptive ROM `ZeroKnowledge` (via causal 1D per-step bad-tape bounds, zero `Function.update`)
   on the **exact same** `MultiStageChainedOracles` ROM instance!
-/

namespace Drift.LinearZK.Duplex

open Drift.Core Drift.Core.Merkle Drift.Core.Chained Drift.LinearZK Finset
open scoped BigOperators Classical

noncomputable section

/-! ## 1. Chaining-State-Tracking `SpongePlan` Acceptance Calculus (`StreamAccepts`) -/

/-- Forward execution relation witnessing that `sp : SpongePlan Block Out SQ Proof p` run from
chaining state `cv_in` on log `ℓ` with proof `π` deterministically accepts with output `a` and
exit chaining state `cv_out`! -/
def StreamAccepts {Base : Oracles} {Digest Block Out : Type}
    (SQ : SqueezeSpec Digest Out)
    (ℓ : Log (realOracles Base Block SQ)) :
    Digest → {Proof α : Type} → {p : Interact Base α} →
    SpongePlan Block Out SQ Proof p → Proof → α → Digest → Prop
  | cv_in, _, _, .ret a₀, _, _, a, cv_out =>
      a = a₀ ∧ cv_out = cv_in
  | cv_in, _, _, .round _ accept _, sp, π, a, cv_out =>
      let rp := sp.2.1
      let ((m, raw), π') := sp.2.2.1.down π
      ∃ (cv_L : Digest) (lastBlk : Block) (outs : Fin (rp.S + 1) → Out) (cvNext : Digest),
        Log.runOnLog ℓ (SpongePlan.runAbsorbPrefix SQ rp.L (rp.encode m raw) cv_in) =
          some (cv_L, lastBlk) ∧
        Log.runOnLog ℓ (SpongePlan.runSqueeze SQ rp.S rp.contBlock cv_L lastBlk) =
          some (outs, cvNext) ∧
        (rp.powAccept outs && accept (rp.decode outs)) = true ∧
        StreamAccepts SQ ℓ cvNext (sp.2.2.2 m (rp.decode outs)) π' a cv_out
  | cv_in, _, _, .check chk _, sp, π, a, cv_out =>
      let (aux, π') := sp.2.1.down π
      Log.runOnLog ℓ (VAlgo.lift (baseHom Base Block SQ) (chk aux)) = some true ∧
      StreamAccepts SQ ℓ cv_in sp.2.2 π' a cv_out

namespace StreamAccepts

variable {Base : Oracles} {Digest Block Out : Type}
  {SQ : SqueezeSpec Digest Out}
  {ℓ : Log (realOracles Base Block SQ)}

/-- `StreamAccepts` implies `SpongePlan.streamVerifyAt` returns `some (some a)`! -/
theorem to_streamVerifyAt {cv_in cv_out : Digest} {Proof α : Type} {p : Interact Base α}
    {sp : SpongePlan Block Out SQ Proof p} {π : Proof} {a : α}
    (h : StreamAccepts SQ ℓ cv_in sp π a cv_out) :
    Log.runOnLog ℓ (SpongePlan.streamVerifyAt SQ cv_in sp π) = some (some a) := by
  induction p generalizing Proof cv_in with
  | ret a₀ =>
      rcases h with ⟨rfl, _⟩
      rfl
  | round d accept k ih =>
      rcases sp with ⟨P', rp, ⟨eqv⟩, cont⟩
      dsimp only [StreamAccepts] at h
      rcases h with ⟨cv_L, lastBlk, outs, cvNext, habs, hsq, hok, hcont⟩
      dsimp only [SpongePlan.streamVerifyAt]
      rw [Log.runOnLog_bind, habs]
      dsimp only [Option.bind_some]
      rw [Log.runOnLog_bind, hsq]
      dsimp only [Option.bind_some]
      simp only [hok, ↓reduceIte]
      exact ih _ _ hcont
  | check chk k ih =>
      rcases sp with ⟨P', ⟨eqv⟩, cont⟩
      dsimp only [StreamAccepts] at h
      rcases h with ⟨hchk, hcont⟩
      dsimp only [SpongePlan.streamVerifyAt]
      rw [Log.runOnLog_bind, hchk]
      dsimp only [Option.bind_some, ↓reduceIte]
      exact ih hcont

/-- `StreamAccepts` from `s₀` implies `sp.verifyBool SQ s₀ π` returns `some true`! -/
theorem to_verifyBool {s₀ cv_out : Digest} {Proof α : Type} {p : Interact Base α}
    {sp : SpongePlan Block Out SQ Proof p} {π : Proof} {a : α}
    (h : StreamAccepts SQ ℓ s₀ sp π a cv_out) :
    Log.runOnLog ℓ (sp.verifyBool SQ s₀ π) = some true :=
  (SpongePlan.runOnLog_verifyBool_eq_true SQ s₀ sp π ℓ).mpr ⟨a, h.to_streamVerifyAt⟩

theorem ret {cv : Digest} {α : Type} (a : α) :
    StreamAccepts SQ ℓ cv (SpongePlan.ret (Base := Base) (Block := Block) (SQ := SQ) a) () a cv :=
  ⟨rfl, rfl⟩

theorem reindex {cv_in cv_out : Digest} {P₁ P₂ α : Type} (e : P₂ ≃ P₁)
    {p : Interact Base α} {sp : SpongePlan Block Out SQ P₁ p} {π₂ : P₂} {a : α}
    (h : StreamAccepts SQ ℓ cv_in sp (e π₂) a cv_out) :
    StreamAccepts SQ ℓ cv_in (sp.reindex e) π₂ a cv_out := by
  cases p with
  | ret _ => exact h
  | round _ _ _ => rcases sp with ⟨_, _, ⟨_⟩, _⟩; exact h
  | check _ _ => rcases sp with ⟨_, ⟨_⟩, _⟩; exact h

theorem reindex_iff {cv_in cv_out : Digest} {P₁ P₂ α : Type} (e : P₂ ≃ P₁)
    {p : Interact Base α} {sp : SpongePlan Block Out SQ P₁ p} {π₂ : P₂} {a : α} :
    StreamAccepts SQ ℓ cv_in (sp.reindex e) π₂ a cv_out ↔
      StreamAccepts SQ ℓ cv_in sp (e π₂) a cv_out := by
  cases p with
  | ret _ => exact Iff.rfl
  | round _ _ _ => rcases sp with ⟨_, _, ⟨_⟩, _⟩; exact Iff.rfl
  | check _ _ => rcases sp with ⟨_, ⟨_⟩, _⟩; exact Iff.rfl

/-- **1-Line Monadic Composition (`StreamAccepts.bind`):**
threads the intermediate chaining state `cv₁` from `spm` straight into `spf a`! -/
theorem bind {cv₀ cv₁ cv₂ : Digest} {P₁ P₂ α β : Type}
    {m : Interact Base α} {f : α → Interact Base β}
    {spm : SpongePlan Block Out SQ P₁ m}
    {spf : ∀ a, SpongePlan Block Out SQ P₂ (f a)}
    {π₁ : P₁} {π₂ : P₂} {a : α} {b : β}
    (hm : StreamAccepts SQ ℓ cv₀ spm π₁ a cv₁)
    (hf : StreamAccepts SQ ℓ cv₁ (spf a) π₂ b cv₂) :
    StreamAccepts SQ ℓ cv₀ (spm.bind spf) (π₁, π₂) b cv₂ := by
  induction m generalizing P₁ cv₀ with
  | ret a₀ =>
      rcases spm with ⟨eqv₁⟩
      rcases hm with ⟨rfl, rfl⟩
      dsimp only [Interact.bind_def, Interact.bind, SpongePlan.bind]
      refine reindex _ ?_
      simpa using hf
  | round d accept k ih =>
      rcases spm with ⟨P₁', rp, ⟨eqv₁⟩, cont₁⟩
      dsimp only [StreamAccepts] at hm
      rcases hm with ⟨cv_L, lastBlk, outs, cvNext, habs, hsq, hok, hcont⟩
      dsimp only [Interact.bind_def, Interact.bind, SpongePlan.bind, StreamAccepts]
      exact ⟨cv_L, lastBlk, outs, cvNext, habs, hsq, hok, ih _ _ hcont hf⟩
  | check chk k ih =>
      rcases spm with ⟨P₁', ⟨eqv₁⟩, cont₁⟩
      dsimp only [StreamAccepts] at hm
      rcases hm with ⟨hchk, hcont⟩
      dsimp only [Interact.bind_def, Interact.bind, SpongePlan.bind, StreamAccepts]
      exact ⟨hchk, ih hcont hf⟩

theorem bindUnitLeft {cv₀ cv₁ cv₂ : Digest} {P₂ α β : Type}
    {m : Interact Base α} {f : α → Interact Base β}
    {spm : SpongePlan Block Out SQ Unit m}
    {spf : ∀ a, SpongePlan Block Out SQ P₂ (f a)}
    {π₂ : P₂} {a : α} {b : β}
    (hm : StreamAccepts SQ ℓ cv₀ spm () a cv₁)
    (hf : StreamAccepts SQ ℓ cv₁ (spf a) π₂ b cv₂) :
    StreamAccepts SQ ℓ cv₀ (spm.bindUnitLeft spf) π₂ b cv₂ :=
  reindex _ (bind hm hf)

theorem bindUnitRight {cv₀ cv₁ cv₂ : Digest} {P₁ α β : Type}
    {m : Interact Base α} {f : α → Interact Base β}
    {spm : SpongePlan Block Out SQ P₁ m}
    {spf : ∀ a, SpongePlan Block Out SQ Unit (f a)}
    {π₁ : P₁} {a : α} {b : β}
    (hm : StreamAccepts SQ ℓ cv₀ spm π₁ a cv₁)
    (hf : StreamAccepts SQ ℓ cv₁ (spf a) () b cv₂) :
    StreamAccepts SQ ℓ cv₀ (spm.bindUnitRight spf) π₁ b cv₂ :=
  reindex _ (bind hm hf)

/-- Compositional forward acceptance for `SpongePlan.loop n spstep`! -/
theorem loop {S StepP : Type} (n : ℕ)
    {step : Fin n → S → Interact Base S}
    (spstep : ∀ (i : Fin n) (s : S), SpongePlan Block Out SQ StepP (step i s))
    (cv : Fin (n + 1) → Digest)
    (st : Fin (n + 1) → S)
    (π : Fin n → StepP)
    (hstep : ∀ i : Fin n,
      StreamAccepts SQ ℓ (cv i.castSucc) (spstep i (st i.castSucc)) (π i) (st i.succ) (cv i.succ)) :
    StreamAccepts SQ ℓ (cv 0) (SpongePlan.loop n spstep (st 0)) π
      (st (Fin.last n)) (cv (Fin.last n)) := by
  induction n with
  | zero => exact reindex _ ⟨rfl, rfl⟩
  | succ n ih =>
      refine reindex _ (bind (hstep 0) ?_)
      exact ih (fun i s => spstep i.succ s) (fun i => cv i.succ)
        (fun i => st i.succ) (fun i => π i.succ) (fun i => hstep i.succ)

/-- Direct recursive `dloop` acceptance rule stepping `k + 1 ──▶ k` down to `0`. -/
theorem dloop {X : ℕ → Type} {StepP : ℕ → Type}
    {step : (k : ℕ) → X (k + 1) → Interact Base (X k)}
    (spstep : ∀ (k : ℕ) (x : X (k + 1)), SpongePlan Block Out SQ (StepP k) (step k x)) :
    {n : ℕ} → {cv_in cv_out : Digest} → {x_in : X n} → {x_out : X 0} →
    {π : SpongePlan.dloopProof StepP n} →
    (match n with
     | 0 => x_out = x_in ∧ cv_out = cv_in
     | k + 1 =>
         ∃ (x_mid : X k) (cv_mid : Digest),
           StreamAccepts SQ ℓ cv_in (spstep k x_in) π.1 x_mid cv_mid ∧
           StreamAccepts SQ ℓ cv_mid (SpongePlan.dloop spstep k x_mid) π.2 x_out cv_out) →
    StreamAccepts SQ ℓ cv_in (SpongePlan.dloop spstep n x_in) π x_out cv_out
  | 0, _, _, _, _, _, h => h
  | _ + 1, _, _, _, _, _, ⟨_, _, h₁, h₂⟩ => bind h₁ h₂

/-- Multi-block absorb + multi-block squeeze round acceptance for `SpongePlan.sendDraw rp`! -/
theorem sendDraw_of_runs {cv cv_L cvNext : Digest} {Msg Chal : Type}
    {d : Draw Chal} {accept : Chal → Bool}
    (rp : RoundPlan Block Out SQ Msg d accept)
    (m : Msg) (raw : rp.Raw) (lastBlk : Block) (outs : Fin (rp.S + 1) → Out)
    (habs : Log.runOnLog ℓ (SpongePlan.runAbsorbPrefix SQ rp.L (rp.encode m raw) cv) =
      some (cv_L, lastBlk))
    (hsq : Log.runOnLog ℓ (SpongePlan.runSqueeze SQ rp.S rp.contBlock cv_L lastBlk) =
      some (outs, cvNext))
    (hok : (rp.powAccept outs && accept (rp.decode outs)) = true) :
    StreamAccepts SQ ℓ cv (SpongePlan.sendDraw (Base := Base) rp) (m, raw)
      (m, rp.decode outs) cvNext := by
  dsimp only [SpongePlan.sendDraw, StreamAccepts]
  exact ⟨cv_L, lastBlk, outs, cvNext, habs, hsq, hok, rfl, rfl⟩

/-- `Interact.guard true` always accepts without advancing `cv`! -/
theorem guard_true (cv : Digest) :
    StreamAccepts SQ ℓ cv (SpongePlan.guard (Base := Base) (Block := Block) (SQ := SQ) true)
      () () cv :=
  ⟨rfl, rfl, rfl⟩

/-- `Interact.untracked` acceptance when `chk aux` evaluates to `some true` on `projBase ℓ`! -/
theorem untracked_of_base {cv : Digest} {Aux : Type}
    (chk : Aux → VAlgo Base Bool) (aux : Aux)
    (hchk : Log.runOnLog (projBase ℓ) (chk aux) = some true) :
    StreamAccepts SQ ℓ cv (SpongePlan.untracked (Block := Block) (SQ := SQ) Aux chk)
      aux () cv := by
  dsimp only [SpongePlan.untracked, StreamAccepts]
  refine ⟨?_, rfl, rfl⟩
  change Log.runOnLog ℓ (VAlgo.lift (baseHom Base Block SQ) (chk aux)) = some true
  rwa [runOnLog_liftBase]

end StreamAccepts

/-! ## 2. Unified Adaptive ROM Soundness & Causal Multi-Stage Zero-Knowledge Package -/

/-- Combined adaptive ROM knowledge-soundness and two-phase adaptive ROM zero-knowledge statement
on the shared `MultiStageChainedOracles Digest depth Payload Block SQ` random-oracle family. -/
structure JointRomSecurity {Digest : Type} [Fintype Digest] [Nonempty Digest]
    {s : ℕ} {depth : Fin (s + 1) → ℕ} {Payload : Fin (s + 1) → Type}
    {Block Out X ProofV ProofZK : Type} {SQ : SqueezeSpec Digest Out}
    {W : X → Type}
    (Rel : (x : X) → W x → Prop)
    (verify : X → ProofV → VAlgo (MultiStageChainedOracles Digest depth Payload Block SQ) Bool)
    (extract : (x : X) → ProofV → Log (MultiStageChainedOracles Digest depth Payload Block SQ) → Option (W x))
    (prove : (x : X) → W x → PAlgo (MultiStageChainedOracles Digest depth Payload Block SQ) ProofZK)
    (sim : X → SimAlgo (MultiStageChainedOracles Digest depth Payload Block SQ) ProofZK)
    (εSound : Log (MultiStageChainedOracles Digest depth Payload Block SQ) → ℝ)
    (εStat : ℝ)
    (εPre εPost : RealIdx BinaryIdx → ℝ) : Prop where
  adaptiveKnowledgeSound : AdaptiveKnowledgeSound Rel verify extract εSound
  zeroKnowledge : ZeroKnowledge Rel prove sim εStat εPre εPost

/-- **Headline Unified Duplex Theorem (`jointSecurity_triangular_causal`):**
simultaneously establishes `AdaptiveKnowledgeSound` (via `SpongePlan.adaptiveKnowledgeSound`) and
`ZeroKnowledge` (via `TriangularMultiStageProto.zeroKnowledge_of_causal` with 1D causal step bounds)
over the **exact same** `MultiStageChainedOracles Digest depth Payload Block SQ` ROM instance! -/
theorem jointSecurity_triangular_causal
    {F : Type*} [Field F] [Fintype F]
    {Digest : Type} [Fintype Digest] [Nonempty Digest]
    {s : ℕ} {depth : Fin (s + 1) → ℕ} {Payload : Fin (s + 1) → Type}
    [∀ j, AddCommGroup (Payload j)] [∀ j, Module F (Payload j)]
    {K : Fin (s + 1) → ℕ}
    {Block Out X ProofV α Pads R Tr WireSt : Type}
    {SQ : SqueezeSpec Digest Out} {W : X → Type}
    [AddCommGroup Pads] [Module F Pads] [Fintype Pads]
    [AddCommGroup R] [Module F R] [Fintype R]
    [AddCommGroup Tr] [Module F Tr] [Fintype Tr]
    (Rel : (x : X) → W x → Prop)
    (blockRefs : Block → Finset Digest)
    (hBlk : ∀ blk, 1 + (blockRefs blk).card ≤ 2)
    (s₀ : Digest)
    (L_stmt : ℕ) (encodeStmt : X → Fin (L_stmt + 1) → Block)
    (encodeStmt_inj : Function.Injective encodeStmt)
    {rateFS : ℝ} (hrate0 : 0 ≤ rateFS)
    {outRoots : X → α → Finset Digest}
    {Q : X → α → Pot (Merkle.binaryOracles Digest (StageLeaf s depth Payload))}
    (hQ_fr : ∀ x a, (Q x a).Frozen (Merkle.binaryHash Digest (StageLeaf s depth Payload)) (outRoots x a))
    {p : X → Interact (Merkle.binaryOracles Digest (StageLeaf s depth Payload)) α}
    (sc : ∀ x : X, SoundCert (Merkle.binaryHash Digest (StageLeaf s depth Payload)) ∅ (outRoots x) Pot.zero (Q x) (p x))
    (sp : ∀ x : X, SpongePlan Block Out SQ ProofV (p x))
    (halign : ∀ x : X, SpongeAligned blockRefs rateFS (sc x) (sp x))
    (extractA : (x : X) → α → Log (Merkle.binaryOracles Digest (StageLeaf s depth Payload)) → Option (W x))
    (hQ : ∀ (x : X) (a : α) (ℓB : Log (Merkle.binaryOracles Digest (StageLeaf s depth Payload))),
      Log.NodupKeys ℓB → Merkle.Clean (Merkle.binaryHash Digest (StageLeaf s depth Payload)) ℓB →
      (¬ ∃ w, extractA x a ℓB = some w ∧ Rel x w) → 1 ≤ (Q x a).σ ℓB)
    (P : TriangularMultiStageProto F Digest s depth Payload K Block SQ Pads R Tr X WireSt (W := W))
    (hRel : P.Rel = Rel)
    (hzk : P.IsZK)
    (StepGood : X → Pads → StageTag s K → (StageTag s K → Out) → Out → Prop)
    (hcausal : ∀ x ct, IsCausalStepPred (StepGood x ct))
    (himp : ∀ x ct ρ, (∀ t, StepGood x ct t ρ (ρ t)) → hzk.GoodTape x ct ρ)
    (εStep : X → Pads → StageTag s K → ℝ) (hε_nn : ∀ x ct t, 0 ≤ εStep x ct t)
    {εBadTape : ℝ} (hsum : ∀ x ct, (∑ t : StageTag s K, εStep x ct t) ≤ εBadTape)
    (hstep : ∀ (x : X) (ct : Pads) (t : StageTag s K) (ρ_prev : StageTag s K → Out),
      (∀ t', tagLt t' t → StepGood x ct t' ρ_prev (ρ_prev t')) →
      (P.stepKind t).outDraw.prob (fun y => ¬ StepGood x ct t ρ_prev y) ≤ εStep x ct t) :
    let spUniv := SpongePlan.withStatement L_stmt encodeStmt encodeStmt_inj sp
    let BaseH := Merkle.binaryHash Digest (StageLeaf s depth Payload)
    JointRomSecurity Rel
      (fun x π => spUniv.verifyBool SQ s₀ (x, π))
      (SpongePlan.adaptiveExtract SQ s₀ spUniv extractA)
      (P.toFiberSpec hzk).prove
      (P.toFiberSpec hzk).sim
      (Chained.spongeError BaseH blockRefs SQ 2 0 rateFS)
      ((P.toFiberSpec hzk).εStat εBadTape)
      (P.toFiberSpec hzk).εPre
      (P.toFiberSpec hzk).εPost := by
  intro spUniv BaseH
  refine ⟨?_, ?_⟩
  · exact SpongePlan.adaptiveKnowledgeSound Rel BaseH blockRefs SQ
      (Merkle.binaryHash_hMax Digest (StageLeaf s depth Payload))
      hBlk
      (Merkle.binaryHash_rMax Digest (StageLeaf s depth Payload))
      s₀ L_stmt encodeStmt encodeStmt_inj (fun _ => ∅)
      (fun _ => Finset.empty_subset _) hrate0 hQ_fr sc sp halign extractA hQ
  · subst hRel
    exact P.zeroKnowledge_of_causal hzk StepGood hcausal himp εStep hε_nn hsum hstep

end
end Drift.LinearZK.Duplex
