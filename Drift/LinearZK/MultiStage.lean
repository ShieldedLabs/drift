import Drift.Core.Chained
import Drift.LinearZK.Compile

/-!
# Unified Multi-Stage Chained Fiat–Shamir + PoW + Unsalted Merkle ZK Compiler

Compiles any `(s + 1)`-stage commit–squeeze–grind–open linear-affine protocol running
**directly on `Chained.realOracles`** (one shared `.base .leaf` oracle, one shared `.base .node`
oracle, and one shared overlap-capable chained `.fs : (Digest × Block) → Out` oracle
parameterized by `SQ : Chained.SqueezeSpec Digest Out`) into `Drift.Core.ZeroKnowledgeFrom`
and `Drift.Core.ZeroKnowledge`:

1. **Exact oracle unification with `Drift.Core.Chained`:**
   `MultiStageChainedOracles` is definitionally `Chained.realOracles (Merkle.binaryOracles ...) Block SQ`,
   so `Chained.chained_soundness_adaptive`, `Chained.chained_knowledge_root`, and
   `Chained.chained_stream_knowledge_root` apply to the **exact same** `Oracles` instance.
2. **Overlap-capable squeeze + PoW + chaining (`ChainedStepKind SQ`):**
   supports plain squeezes and sequential PoW grinds where `SQ.nextState`, challenges, and
   `Accept` predicates may inspect arbitrary (possibly overlapping) bits of `Out`
   (e.g. `768b → 512b` BLAKE3 chaining). Both `.squeeze` and `.grind` update the challenge
   tape `ρ` and running chaining state `cv := SQ.nextState y`.
3. **Zero per-leaf salt & single `.base .leaf` oracle (`1 / |F|` rate):**
   using key-disjoint `MerkleChain` (`Drift.Core.Merkle.MerkleChain`) over stage-tagged
   position-indexed leaves `(j, p, payload)`, achieves exact **`1 / |F|`** per-query leaf
   guessing rate on both pre-work and post-work (independent of tree size `2^{d_j}` and
   independent of the number of stages `s + 1`), and **`0`** post-work rate on `.fs`.
-/

namespace Drift.LinearZK

open Drift.Core Drift.Core.Merkle Drift.Core.Chained Finset
open scoped BigOperators Classical

noncomputable section

/-! ## 1. Overlap-Capable Conditional Squeeze Bound & Step Kinds -/

/-- Conditioning `SQ.dist` on any event `Accept` (`0 < prob Accept`) inflates the maximum
next-state collision probability by at most `1 / prob Accept` (e.g., `2^w / 2^256 = 2^{-(256-w)}`
even when `w`-bit PoW overlaps `nextState`; when `Accept` is independent of `nextState`,
callers may pass the even tighter `pNext = SQ.pState`). -/
theorem SqueezeSpec.cond_state_prob_le {Digest Out : Type} (SQ : SqueezeSpec Digest Out)
    {Accept : Out → Prop} (hpos : 0 < SQ.dist.prob Accept) (d : Digest) :
    (Draw.cond SQ.dist Accept hpos).prob (fun y => SQ.nextState y = d) ≤
      SQ.pState / SQ.dist.prob Accept := by
  unfold Draw.prob Draw.mean Draw.cond
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  refine le_trans ?_ (SQ.state_prob_le d)
  unfold Draw.prob Draw.mean
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a ha _ =>
    mul_nonneg (SQ.dist.nonneg a ha) (by split_ifs <;> norm_num)

/-- One chained Fiat–Shamir or sequential PoW grinding step over `SQ : SqueezeSpec Digest Out`. -/
inductive ChainedStepKind {Digest Out : Type} (SQ : SqueezeSpec Digest Out) : Type where
  /-- Single chained absorb+squeeze `y ← call .fs (cv, blk)`, advancing `cv' := SQ.nextState y`. -/
  | squeeze
  /-- Sequential PoW grind over `B` nonces `0, …, B - 1` at `(cv, blk n)`, halting at `Accept y`,
      emitting `(n*, y*)` onto the transcript & challenge tape, and advancing `cv' := SQ.nextState y*`. -/
  | grind (B : ℕ) (Accept : Out → Prop)
      (hpos : 0 < SQ.dist.prob Accept)
      (hfail : 0 < SQ.dist.prob (fun y => ¬ Accept y))
      (pNext : ℝ) (hpNext_nonneg : 0 ≤ pNext)
      (hpNext : ∀ d, (Draw.cond SQ.dist Accept hpos).prob (fun y => SQ.nextState y = d) ≤ pNext)

namespace ChainedStepKind

variable {Digest Out : Type} {SQ : SqueezeSpec Digest Out}

/-- Convenience constructor for `.grind` with arbitrary bit overlap between `Accept` and `nextState`. -/
def grindOverlap (SQ : SqueezeSpec Digest Out) (B : ℕ) (Accept : Out → Prop)
    (hpos : 0 < SQ.dist.prob Accept) (hfail : 0 < SQ.dist.prob (fun y => ¬ Accept y)) :
    ChainedStepKind SQ :=
  .grind B Accept hpos hfail (SQ.pState / SQ.dist.prob Accept)
    (div_nonneg SQ.pState_nonneg hpos.le) (SqueezeSpec.cond_state_prob_le SQ hpos)

/-- Winning output distribution placed onto the challenge tape `ρ`. -/
def outDraw : ChainedStepKind SQ → Draw Out
  | .squeeze => SQ.dist
  | .grind _ Accept hpos _ _ _ _ => Draw.cond SQ.dist Accept hpos

/-- Upper bound on `Pr_{y ~ outDraw}[SQ.nextState y = d]`. -/
def pNext : ChainedStepKind SQ → ℝ
  | .squeeze => SQ.pState
  | .grind _ _ _ _ p _ _ => p

theorem pNext_nonneg : (k : ChainedStepKind SQ) → 0 ≤ k.pNext
  | .squeeze => SQ.pState_nonneg
  | .grind _ _ _ _ _ hnn _ => hnn

theorem nextState_prob_le : (k : ChainedStepKind SQ) → ∀ d,
    k.outDraw.prob (fun y => SQ.nextState y = d) ≤ k.pNext
  | .squeeze, d => SQ.state_prob_le d
  | .grind _ _ _ _ _ _ hp, d => hp d

/-- PoW nonce-budget exhaustion probability (`0` for `.squeeze`, `(1 - p_acc)^B` for `.grind`). -/
def exhaustErr : ChainedStepKind SQ → ℝ
  | .squeeze => 0
  | .grind B Accept _ _ _ _ _ => (1 - SQ.dist.prob Accept) ^ B

theorem exhaustErr_nonneg : (k : ChainedStepKind SQ) → 0 ≤ k.exhaustErr
  | .squeeze => le_rfl
  | .grind B Accept _ _ _ _ _ =>
      pow_nonneg (sub_nonneg.mpr (SQ.dist.prob_le_one Accept)) B

end ChainedStepKind

/-! ## 2. Unified Multi-Stage Chained ROM (`MultiStageChainedOracles`) -/

/-- Stage-tagged position-indexed leaf value `(stage, pos, payload)` sharing a single `.base .leaf` oracle. -/
abbrev StageLeaf (s : ℕ) (depth : Fin (s + 1) → ℕ) (Payload : Fin (s + 1) → Type) : Type :=
  Σ j : Fin (s + 1), BitPath (depth j) × Payload j

/-- Concrete single-leaf, single-node, single-chained-FS `Oracles` for `(s + 1)`-stage protocols
(definitionally equal to `Chained.realOracles (Merkle.binaryOracles ...) Block SQ`). -/
abbrev MultiStageChainedOracles (Digest : Type) [Fintype Digest] [Nonempty Digest]
    {s : ℕ} (depth : Fin (s + 1) → ℕ) (Payload : Fin (s + 1) → Type)
    {Out : Type} (Block : Type) (SQ : SqueezeSpec Digest Out) : Oracles :=
  Chained.realOracles (Merkle.binaryOracles Digest (StageLeaf s depth Payload)) Block SQ

/-- Predicate identifying the chained `.fs` oracle index on `RealIdx BinaryIdx`. -/
def IsChainedFS : RealIdx BinaryIdx → Prop
  | .fs => True
  | .base _ => False

/-- Merkle-only `DigestHash` view on `MultiStageChainedOracles` (`hMax = 2`, `pMax = 1 / |Digest|`),
allowing `UniformHash` to hold unconditionally for **every** `SQ : SqueezeSpec Digest Out`. -/
def chainedMerkleHash (Digest : Type) [Fintype Digest] [Nonempty Digest]
    {s : ℕ} (depth : Fin (s + 1) → ℕ) (Payload : Fin (s + 1) → Type)
    {Out : Type} (Block : Type) (SQ : SqueezeSpec Digest Out) :
    DigestHash (MultiStageChainedOracles Digest depth Payload Block SQ) Digest where
  IsHash
    | .base _ => True
    | .fs => False
  outDigest
    | .base _, _, y => y
    | .fs, h, _ => False.elim h
  refs
    | .base .leaf, _ => ∅
    | .base .node, (hL, hR) => {hL, hR}
    | .fs, _ => ∅
  pMax := 1 / (Fintype.card Digest : ℝ)
  pMax_nonneg := by positivity
  digest_prob_le := fun i hi _ d => by
    cases i with
    | base b =>
        cases b <;> {
          change (Draw.uniform Digest).prob (fun y => y = d) ≤ 1 / (Fintype.card Digest : ℝ)
          rw [Draw.prob_uniform_eq, one_div] }
    | fs => exact False.elim hi

theorem chainedMerkleHash_uniform (Digest : Type) [Fintype Digest] [Nonempty Digest]
    {s : ℕ} (depth : Fin (s + 1) → ℕ) (Payload : Fin (s + 1) → Type)
    {Out : Type} (Block : Type) (SQ : SqueezeSpec Digest Out) :
    UniformHash (chainedMerkleHash Digest depth Payload Block SQ) (Draw.uniform Digest) where
  out_law i hi _ _ := by
    cases i with
    | base b => cases b <;> rfl
    | fs => exact False.elim hi

theorem chainedMerkleHash_refs_le (Digest : Type) [Fintype Digest] [Nonempty Digest]
    {s : ℕ} (depth : Fin (s + 1) → ℕ) (Payload : Fin (s + 1) → Type)
    {Out : Type} (Block : Type) (SQ : SqueezeSpec Digest Out) :
    ∀ i, (chainedMerkleHash Digest depth Payload Block SQ).IsHash i →
      ∀ k, ((chainedMerkleHash Digest depth Payload Block SQ).refs i k).card ≤ 2 := by
  intro i hi k
  cases i with
  | base b =>
      cases b with
      | leaf => simp [chainedMerkleHash]
      | node => exact (Finset.card_insert_le k.1 {k.2}).trans (by simp)
  | fs => exact False.elim hi

/-- Stage-`j` position-indexed `TreeSpec` sharing `.base .leaf` and `.base .node`. -/
def chainedStageTree (Digest : Type) [Fintype Digest] [Nonempty Digest]
    {s : ℕ} (depth : Fin (s + 1) → ℕ) (Payload : Fin (s + 1) → Type)
    {Out : Type} (Block : Type) (SQ : SqueezeSpec Digest Out) (j : Fin (s + 1)) :
    TreeSpec (chainedMerkleHash Digest depth Payload Block SQ) (BitPath (depth j) × Payload j) where
  leafIdx := .base .leaf
  leafIdx_hash := trivial
  nodeIdx := .base .node
  nodeIdx_hash := trivial
  encodeLeaf vp := ⟨j, vp⟩
  encodeLeaf_inj _ _ h := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  encodeNode := _root_.id
  encodeNode_inj := Function.injective_id
  node_refs _ _ := by simp [chainedMerkleHash]

/-! ## 3. Chained State Tracking, Root-Extraction Sets, and Key-Weighted Hit Bounds -/

section Helpers

variable {Digest : Type} [Fintype Digest] [Nonempty Digest]
  {s : ℕ} {depth : Fin (s + 1) → ℕ} {Payload : Fin (s + 1) → Type}
  {Out Block : Type} {SQ : SqueezeSpec Digest Out}

private abbrev RealO_local (Digest : Type) [Fintype Digest] [Nonempty Digest]
    {s : ℕ} (depth : Fin (s + 1) → ℕ) (Payload : Fin (s + 1) → Type)
    {Out : Type} (Block : Type) (SQ : SqueezeSpec Digest Out) :=
  MultiStageChainedOracles Digest depth Payload Block SQ

/-- Set of all chaining states `cv` queried as the first component of `.fs` in `ℓ`. -/
def fsStates (ℓ : Log (MultiStageChainedOracles Digest depth Payload Block SQ)) : Finset Digest :=
  ℓ.foldr (fun e acc =>
    match e with
    | Entry.mk .fs inp _ => insert inp.1 acc
    | _ => acc) ∅

private theorem mem_fsStates_of_mem_keys
    (ℓ : Log (MultiStageChainedOracles Digest depth Payload Block SQ))
    {cv : Digest} {blk : Block}
    (hmem : (⟨RealIdx.fs, (cv, blk)⟩ : Oracles.Key _) ∈ Log.keysOf ℓ) :
    cv ∈ fsStates ℓ := by
  induction ℓ with
  | nil => simp [Log.keysOf] at hmem
  | cons e rest ih =>
      simp only [Log.keysOf, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hmem
      rcases e with ⟨idx, inp, out⟩
      rcases hmem with hhead | htail
      · cases idx with
        | base _ => cases hhead
        | fs =>
            have hinp : (cv, blk) = inp := eq_of_heq (Sigma.mk.inj_iff.mp hhead).2
            subst hinp; simp [fsStates]
      · have hrec := ih htail
        cases idx with
        | base _ => exact hrec
        | fs => exact Finset.mem_insert_of_mem hrec

private theorem fsStates_append
    (ℓ₁ ℓ₂ : Log (MultiStageChainedOracles Digest depth Payload Block SQ)) :
    fsStates (ℓ₁ ++ ℓ₂) = fsStates ℓ₁ ∪ fsStates ℓ₂ := by
  induction ℓ₁ with
  | nil => simp [fsStates]
  | cons e rest ih =>
      rcases e with ⟨idx, inp, out⟩
      cases idx with
      | base _ => exact ih
      | fs =>
          change insert inp.1 (fsStates (rest ++ ℓ₂)) = insert inp.1 (fsStates rest) ∪ fsStates ℓ₂
          rw [ih]
          ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto

private theorem fsStates_snoc_fs
    (ℓ : Log (MultiStageChainedOracles Digest depth Payload Block SQ))
    (cv : Digest) (blk : Block) (y : Out) :
    fsStates (Log.snoc ℓ .fs (cv, blk) y) = insert cv (fsStates ℓ) := by
  rw [Log.snoc, fsStates_append]
  have h1 : fsStates ([Entry.mk .fs (cv, blk) y] :
      Log (MultiStageChainedOracles Digest depth Payload Block SQ)) = {cv} := rfl
  rw [h1]
  ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto

private theorem fsStates_eq_of_no_fs
    {suf : Log (MultiStageChainedOracles Digest depth Payload Block SQ)}
    (hno : ∀ e ∈ suf, e.idx ≠ .fs) : fsStates suf = ∅ := by
  induction suf with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨idx, inp, out⟩
      cases idx with
      | base _ => exact ih fun e' he' => hno e' (List.mem_cons_of_mem _ he')
      | fs => exact absurd rfl (hno _ List.mem_cons_self)

private theorem fsStates_sub_of_same_cv
    {suf : Log (MultiStageChainedOracles Digest depth Payload Block SQ)} {cv : Digest}
    (hcv : ∀ e ∈ suf, ∃ blk, Log.entryKey e = ⟨RealIdx.fs, (cv, blk)⟩) :
    fsStates suf ⊆ {cv} := by
  induction suf with
  | nil => simp [fsStates]
  | cons e rest ih =>
      rcases hcv e List.mem_cons_self with ⟨blk, hke⟩
      rcases e with ⟨idx, inp, out⟩
      have hidx : idx = .fs := congrArg Sigma.fst hke
      subst hidx
      have hinp : inp = (cv, blk) := eq_of_heq (Sigma.mk.inj_iff.mp hke).2
      subst hinp
      intro d hd
      simp only [fsStates, List.foldr_cons, Finset.mem_insert] at hd
      rcases hd with rfl | hrest
      · exact Finset.mem_singleton_self d
      · exact ih (fun e' he' => hcv e' (List.mem_cons_of_mem _ he')) hrest

private theorem fsStates_card_le
    (ℓ : Log (MultiStageChainedOracles Digest depth Payload Block SQ)) :
    (fsStates ℓ).card ≤ Log.freshCount (O := MultiStageChainedOracles Digest depth Payload Block SQ) .fs ℓ := by
  induction ℓ with
  | nil => simp [fsStates, Log.freshCount]
  | cons e rest ih =>
      rcases e with ⟨idx, inp, out⟩
      cases idx with
      | base b =>
          rw [Log.freshCount_cons_ne (by intro h; cases h)]
          exact ih
      | fs =>
          rw [Log.freshCount_cons_eq]
          exact (Finset.card_insert_le inp.1 (fsStates rest)).trans (Nat.add_le_add_right ih 1)

/-- Set of stage-0 Merkle roots `rt` extractable via `extractRoot` from `.fs` blocks in `ℓ`. -/
def fsRootSet (extractRoot : Block → Option Digest)
    (ℓ : Log (MultiStageChainedOracles Digest depth Payload Block SQ)) : Finset Digest :=
  ℓ.foldr (fun e acc =>
    match e with
    | Entry.mk .fs inp _ =>
        match extractRoot inp.2 with
        | some rt => insert rt acc
        | none => acc
    | _ => acc) ∅

private theorem mem_fsRootSet_of_mem_keys (extractRoot : Block → Option Digest)
    (ℓ : Log (MultiStageChainedOracles Digest depth Payload Block SQ))
    {cv rt : Digest} {blk : Block} (hex : extractRoot blk = some rt)
    (hmem : (⟨RealIdx.fs, (cv, blk)⟩ : Oracles.Key _) ∈ Log.keysOf ℓ) :
    rt ∈ fsRootSet extractRoot ℓ := by
  induction ℓ with
  | nil => simp [Log.keysOf] at hmem
  | cons e rest ih =>
      simp only [Log.keysOf, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hmem
      rcases e with ⟨idx, inp, out⟩
      rcases hmem with hhead | htail
      · cases idx with
        | base _ => cases hhead
        | fs =>
            have hinp : (cv, blk) = inp := eq_of_heq (Sigma.mk.inj_iff.mp hhead).2
            subst hinp; simp [fsRootSet, hex]
      · have hrec := ih htail
        cases idx with
        | base _ => exact hrec
        | fs =>
            simp only [fsRootSet, List.foldr_cons]
            cases extractRoot inp.2 with
            | none => exact hrec
            | some r' => exact Finset.mem_insert_of_mem hrec

private theorem fsRootSet_card_le (extractRoot : Block → Option Digest)
    (ℓ : Log (MultiStageChainedOracles Digest depth Payload Block SQ)) :
    (fsRootSet extractRoot ℓ).card ≤
      Log.freshCount (O := MultiStageChainedOracles Digest depth Payload Block SQ) .fs ℓ := by
  induction ℓ with
  | nil => simp [fsRootSet, Log.freshCount]
  | cons e rest ih =>
      rcases e with ⟨idx, inp, out⟩
      cases idx with
      | base _ =>
          rw [Log.freshCount_cons_ne (by intro h; cases h)]
          exact ih
      | fs =>
          rw [Log.freshCount_cons_eq]
          simp only [fsRootSet, List.foldr_cons]
          cases extractRoot inp.2 with
          | none => exact ih.trans (Nat.le_add_right _ 1)
          | some r' => exact (Finset.card_insert_le r' _).trans (Nat.add_le_add_right ih 1)

/-- Key-level generalization of `draw_mean_hitCount_le` (partitions `.base .leaf` queries by stage). -/
private theorem draw_mean_hitCount_key_le {O : Oracles} {Ω : Type*}
    (d : Draw Ω) (B : Ω → Finset (Oracles.Key O))
    (w : Oracles.Key O → ℝ)
    (hw : ∀ k, d.prob (fun u => k ∈ B u) ≤ w k) (ℓ : Log O) :
    d.mean (fun u => hitCount (B u) ℓ) ≤ (ℓ.map (fun e => w (Log.entryKey e))).sum := by
  induction ℓ with
  | nil => simp [hitCount]
  | cons e rest ih =>
      have hstep : ∀ u, hitCount (B u) (e :: rest) =
          (if Log.entryKey e ∈ B u then (1 : ℝ) else 0) + hitCount (B u) rest := fun _ => rfl
      simp_rw [hstep]
      rw [d.mean_add, List.map_cons, List.sum_cons]
      have he : d.mean (fun u => if Log.entryKey e ∈ B u then (1 : ℝ) else 0) ≤ w (Log.entryKey e) :=
        (d.mean_congr fun _ _ => by split_ifs <;> rfl).trans_le (hw (Log.entryKey e))
      linarith

/-- Count `.base .leaf` entries in `ℓ` whose stage index satisfies `P`. -/
def stageLeafCount (P : Fin (s + 1) → Bool)
    (ℓ : Log (MultiStageChainedOracles Digest depth Payload Block SQ)) : ℕ :=
  (ℓ.filter fun e =>
    match e with
    | Entry.mk (.base .leaf) inp _ => P inp.1
    | _ => false).length

private theorem stageLeafCount_split
    (ℓ : Log (MultiStageChainedOracles Digest depth Payload Block SQ)) :
    stageLeafCount (fun i => decide (i.val = 0)) ℓ +
      stageLeafCount (fun i => decide (1 ≤ i.val)) ℓ =
      Log.freshCount (O := MultiStageChainedOracles Digest depth Payload Block SQ) (.base .leaf) ℓ := by
  induction ℓ with
  | nil => simp [stageLeafCount, Log.freshCount]
  | cons e rest ih =>
      rcases e with ⟨idx, inp, out⟩
      cases idx with
      | base b =>
          cases b with
          | leaf =>
              rw [Log.freshCount_cons_eq]
              simp only [stageLeafCount, List.filter_cons] at ih ⊢
              by_cases h0 : inp.1.val = 0
              · have hd0 : decide (inp.1.val = 0) = true := decide_eq_true h0
                have hd1 : decide (1 ≤ inp.1.val) = false := decide_eq_false (by omega)
                simp only [hd0, hd1, ↓reduceIte, Bool.false_eq_true, List.length_cons]
                omega
              · have hd0 : decide (inp.1.val = 0) = false := decide_eq_false h0
                have hd1 : decide (1 ≤ inp.1.val) = true := decide_eq_true (by omega)
                simp only [hd0, hd1, ↓reduceIte, Bool.false_eq_true, List.length_cons]
                omega
          | node =>
              rw [Log.freshCount_cons_ne (by intro h; cases h)]
              exact ih
      | fs =>
          rw [Log.freshCount_cons_ne (by intro h; cases h)]
          exact ih

private theorem map_stageLeaf_sum_eq (P : Fin (s + 1) → Bool) (c : ℝ)
    (ℓ : Log (MultiStageChainedOracles Digest depth Payload Block SQ)) :
    (ℓ.map (fun e =>
      match e with
      | Entry.mk (.base .leaf) inp _ => if P inp.1 then c else 0
      | _ => 0)).sum = (stageLeafCount P ℓ : ℝ) * c := by
  induction ℓ with
  | nil => simp [stageLeafCount]
  | cons e rest ih =>
      rcases e with ⟨idx, inp, out⟩
      cases idx with
      | base b =>
          cases b with
          | leaf =>
              simp only [List.map_cons, List.sum_cons, stageLeafCount, List.filter_cons] at ih ⊢
              by_cases hp : P inp.1 = true
              · simp [hp, ih]; ring
              · simp [hp, ih]
          | node =>
              simp only [List.map_cons, List.sum_cons, zero_add, stageLeafCount, List.filter_cons] at ih ⊢
              exact ih
      | fs =>
          simp only [List.map_cons, List.sum_cons, zero_add, stageLeafCount, List.filter_cons] at ih ⊢
          exact ih

private theorem stageLeafCount_all_eq_freshCount
    (ℓ : Log (MultiStageChainedOracles Digest depth Payload Block SQ)) :
    stageLeafCount (fun _ => true) ℓ =
      Log.freshCount (O := MultiStageChainedOracles Digest depth Payload Block SQ) (.base .leaf) ℓ := by
  induction ℓ with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨idx, inp, out⟩
      cases idx with
      | base b =>
          cases b with
          | leaf =>
              rw [Log.freshCount_cons_eq]
              simp only [stageLeafCount, List.filter_cons, ↓reduceIte, List.length_cons] at ih ⊢
              omega
          | node =>
              rw [Log.freshCount_cons_ne (by intro h; cases h)]
              exact ih
      | fs =>
          rw [Log.freshCount_cons_ne (by intro h; cases h)]
          exact ih

/-- Inductive difference bound across `grindSimFrom` on `B` trials:
pays `(1 - p_acc)^B` on PoW exhaustion (`none`) and `err` on every winning `(some (n*, yStar))` leaf,
while tracking that all appended log entries have key `⟨i, keyOf k⟩`. -/
private theorem grindSimFrom_diff_le {O : Oracles}
    (i : O.Idx) (keyOf : ℕ → O.In i) (d : Draw (O.Out i))
    (Accept : O.Out i → Prop) (hfail : 0 < d.prob (fun y => ¬ Accept y))
    (yStar : O.Out i) (start B : ℕ) (ℓ : Log O)
    {f₁ f₂ : Log O → Option (ℕ × O.Out i) → ℝ}
    (hf₁ : ∀ ℓ' res, 0 ≤ f₁ ℓ' res ∧ f₁ ℓ' res ≤ 1)
    (hf₂ : ∀ ℓ' res, 0 ≤ f₂ ℓ' res ∧ f₂ ℓ' res ≤ 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hwin : ∀ suf n, n < B →
      (∀ e ∈ suf, ∃ m, Log.entryKey e = ⟨i, keyOf m⟩) →
      |f₁ (ℓ ++ suf) (some (start + n, yStar)) - f₂ (ℓ ++ suf) (some (start + n, yStar))| ≤ err) :
    |evalSimMean (grindSimFrom i keyOf d Accept hfail yStar start B) ℓ f₁ -
      evalSimMean (grindSimFrom i keyOf d Accept hfail yStar start B) ℓ f₂| ≤
      (1 - d.prob Accept) ^ B + err := by
  induction B generalizing start ℓ with
  | zero =>
      simp only [grindSimFrom, Pure.pure, evalSimMean, pow_zero]
      have h1 := hf₁ ℓ none
      have h2 := hf₂ ℓ none
      have habs : |f₁ ℓ none - f₂ ℓ none| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  | succ B ih =>
      unfold grindSimFrom
      simp only [SimAlgo.draw, SimAlgo.patch, evalSimMean.bind_eq, Pure.pure, evalSimMean,
        Draw.mean_bernoulli, ↓reduceIte, Bool.false_eq_true]
      set p := d.prob Accept
      have hp0 : 0 ≤ p := d.prob_nonneg Accept
      have hp1 : p ≤ 1 := d.prob_le_one Accept
      let A₁ := match Log.lookup ℓ i (keyOf start) with
        | some _ => f₁ ℓ (some (start, yStar))
        | none => f₁ (Log.snoc ℓ i (keyOf start) yStar) (some (start, yStar))
      let A₂ := match Log.lookup ℓ i (keyOf start) with
        | some _ => f₂ ℓ (some (start, yStar))
        | none => f₂ (Log.snoc ℓ i (keyOf start) yStar) (some (start, yStar))
      have htrue : |A₁ - A₂| ≤ err := by
        dsimp only [A₁, A₂]
        cases Log.lookup ℓ i (keyOf start) with
        | some _ =>
            simpa using hwin [] 0 (Nat.zero_lt_succ B) (fun _ h => by cases h)
        | none =>
            simpa [Log.snoc] using hwin [Entry.mk i (keyOf start) yStar] 0 (Nat.zero_lt_succ B)
              (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨start, rfl⟩)
      -- `win = false` branch:
      let dFail := Draw.cond d (fun y => ¬ Accept y) hfail
      let B₁ := dFail.mean (fun yFail =>
        match Log.lookup ℓ i (keyOf start) with
        | some _ => evalSimMean (grindSimFrom i keyOf d Accept hfail yStar (start + 1) B) ℓ f₁
        | none => evalSimMean (grindSimFrom i keyOf d Accept hfail yStar (start + 1) B)
            (Log.snoc ℓ i (keyOf start) yFail) f₁)
      let B₂ := dFail.mean (fun yFail =>
        match Log.lookup ℓ i (keyOf start) with
        | some _ => evalSimMean (grindSimFrom i keyOf d Accept hfail yStar (start + 1) B) ℓ f₂
        | none => evalSimMean (grindSimFrom i keyOf d Accept hfail yStar (start + 1) B)
            (Log.snoc ℓ i (keyOf start) yFail) f₂)
      have hfalse : |B₁ - B₂| ≤ (1 - p) ^ B + err := by
        dsimp only [B₁, B₂]
        rw [← dFail.mean_sub]
        refine (dFail.abs_mean_le _).trans ((dFail.mean_mono fun yFail _ => ?_).trans (dFail.mean_const _).le)
        cases Log.lookup ℓ i (keyOf start) with
        | some _ =>
            exact ih (start + 1) ℓ fun suf n hn hsuf => by
              simpa [Nat.add_assoc, Nat.add_comm 1 n] using hwin suf (n + 1) (Nat.succ_lt_succ hn) hsuf
        | none =>
            exact ih (start + 1) (Log.snoc ℓ i (keyOf start) yFail) fun suf n hn hsuf => by
              have hcomb : ∀ e ∈ Entry.mk i (keyOf start) yFail :: suf, ∃ m, Log.entryKey e = ⟨i, keyOf m⟩ := by
                intro e he
                rcases List.mem_cons.mp he with rfl | hrest
                · exact ⟨start, rfl⟩
                · exact hsuf e hrest
              have hstep := hwin (Entry.mk i (keyOf start) yFail :: suf) (n + 1) (Nat.succ_lt_succ hn) hcomb
              simpa [Log.snoc, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 n] using hstep
      change |(p * A₁ + (1 - p) * B₁) - (p * A₂ + (1 - p) * B₂)| ≤ (1 - p) ^ (B + 1) + err
      have hlhs_eq :
          (p * A₁ + (1 - p) * B₁) - (p * A₂ + (1 - p) * B₂) =
            p * (A₁ - A₂) + (1 - p) * (B₁ - B₂) := by ring
      rw [hlhs_eq]
      calc |p * (A₁ - A₂) + (1 - p) * (B₁ - B₂)|
          ≤ |p * (A₁ - A₂)| + |(1 - p) * (B₁ - B₂)| := abs_add_le _ _
        _ = p * |A₁ - A₂| + (1 - p) * |B₁ - B₂| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (sub_nonneg.mpr hp1)]
        _ ≤ p * err + (1 - p) * ((1 - p) ^ B + err) :=
              add_le_add (mul_le_mul_of_nonneg_left htrue hp0)
                (mul_le_mul_of_nonneg_left hfalse (by linarith))
        _ = (1 - p) ^ (B + 1) + err := by rw [pow_succ']; ring

end Helpers

/-! ## 4. Unified Multi-Stage Chained Protocol & Simulator (`ChainedMultiStageSpec`) -/

section ChainedMultiStage

/-- Finite-stage tag `(stage, step)` ordered lexicographically. -/
abbrev StageTag (s : ℕ) (K : Fin (s + 1) → ℕ) := Σ j : Fin (s + 1), Fin (K j)

/-- Lexicographic strict order on `StageTag s K`. -/
def tagLt {s : ℕ} {K : Fin (s + 1) → ℕ} (t₁ t₂ : StageTag s K) : Prop :=
  t₁.1.val < t₂.1.val ∨ (t₁.1.val = t₂.1.val ∧ t₁.2.val < t₂.2.val)

private theorem grindSimFrom_onlyIdx {O : Oracles} {P : O.Idx → Prop}
    (i : O.Idx) (hi : P i) (keyOf : ℕ → O.In i) (d : Draw (O.Out i))
    (Accept : O.Out i → Prop) (hfail : 0 < d.prob (fun y => ¬ Accept y))
    (yStar : O.Out i) :
    ∀ start B, (grindSimFrom i keyOf d Accept hfail yStar start B).OnlyIdx P
  | _, 0 => trivial
  | start, B + 1 => by
      unfold grindSimFrom
      refine SimAlgo.OnlyIdx.bind (fun _ => trivial) fun win => ?_
      cases win
      · refine SimAlgo.OnlyIdx.bind (fun _ => trivial) fun yFail => ?_
        exact SimAlgo.OnlyIdx.bind ⟨hi, trivial⟩ fun _ =>
          grindSimFrom_onlyIdx i hi keyOf d Accept hfail yStar (start + 1) B
      · exact SimAlgo.OnlyIdx.bind ⟨hi, trivial⟩ fun _ => trivial

private theorem evalMean_unit {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    {f : Log O → α → ℝ} (hf : ∀ ℓ' a, 0 ≤ f ℓ' a ∧ f ℓ' a ≤ 1) :
    0 ≤ evalMean p ℓ f ∧ evalMean p ℓ f ≤ 1 :=
  ⟨(evalMean.const p ℓ 0).symm.trans_le (evalMean.mono p ℓ fun ℓ' a => (hf ℓ' a).1),
   (evalMean.mono p ℓ fun ℓ' a => (hf ℓ' a).2).trans_eq (evalMean.const p ℓ 1)⟩

private theorem evalSimMean_unit {O : Oracles} {α : Type} (s : SimAlgo O α) (ℓ : Log O)
    {f : Log O → α → ℝ} (hf : ∀ ℓ' a, 0 ≤ f ℓ' a ∧ f ℓ' a ≤ 1) :
    0 ≤ evalSimMean s ℓ f ∧ evalSimMean s ℓ f ≤ 1 :=
  ⟨(evalSimMean.const s ℓ 0).symm.trans_le (evalSimMean.mono s ℓ fun ℓ' a => (hf ℓ' a).1),
   (evalSimMean.mono s ℓ fun ℓ' a => (hf ℓ' a).2).trans_eq (evalSimMean.const s ℓ 1)⟩

private theorem draw_mean_unit {Ω : Type*} (d : Draw Ω) {f : Ω → ℝ}
    (hf : ∀ a ∈ d.support, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ d.mean f ∧ d.mean f ≤ 1 :=
  ⟨d.mean_nonneg fun a ha => (hf a ha).1,
   (d.mean_mono fun a ha => (hf a ha).2).trans_eq (d.mean_const 1)⟩

private theorem abs_sub_le_one_of_unit {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- General fiber-coset `(s + 1)`-stage Merkle + chained Fiat–Shamir + sequential PoW
specification running directly on `MultiStageChainedOracles Digest depth Payload Block SQ`.
Unifies both purely linear-affine protocols (`ChainedMultiStageSpec`) and block-triangular
OTP + outer linear-mask protocols (`TriangularMultiStageProto`, where the outer transcript and
even stage leaves may depend arbitrarily nonlinearly on the inner OTP pads `p : Pads`). -/
structure FiberMultiStageSpec (F : Type*) [Field F] [Fintype F]
    (Digest : Type) [Fintype Digest] [Nonempty Digest]
    (s : ℕ) (depth : Fin (s + 1) → ℕ) (Payload : Fin (s + 1) → Type)
    [∀ j, AddCommGroup (Payload j)] [∀ j, Module F (Payload j)]
    (K : Fin (s + 1) → ℕ)
    {Out : Type} (Block : Type) (SQ : SqueezeSpec Digest Out)
    (R Tr X WireSt : Type) {W : X → Type}
    [AddCommGroup R] [Module F R] [Fintype R]
    [AddCommGroup Tr] [Module F Tr] [Fintype Tr] where
  Rel : (x : X) → W x → Prop
  /-- Initial public chaining state `s₀ : Digest`. -/
  s₀ : Digest
  /-- Stage 0 performs at least one `.fs` squeeze/grind absorbing `root₀`. -/
  hK0 : 0 < K ⟨0, Nat.zero_lt_succ s⟩
  stepKind : (t : StageTag s K) → ChainedStepKind SQ
  defaultTape : StageTag s K → Out
  GoodRun : X → Tr → (StageTag s K → Out) → Prop
  fallbackMean : (x : X) → W x → (StageTag s K → Out) → R → (Tr → ℝ) → ℝ
  fallbackMean_zero : ∀ x w ρ r, fallbackMean x w ρ r (fun _ => 0) = 0
  fallbackMean_unit : ∀ x w ρ r (f : Tr → ℝ),
    (∀ tr, 0 ≤ f tr ∧ f tr ≤ 1) → 0 ≤ fallbackMean x w ρ r f ∧ fallbackMean x w ρ r f ≤ 1
  initWire : X → WireSt
  recordRoot : (j : Fin (s + 1)) → WireSt → Digest → WireSt
  updSqueeze : (t : StageTag s K) → WireSt → Out → WireSt
  updGrind : (t : StageTag s K) → WireSt → Option (ℕ × Out) → WireSt
  /-- Transcript map `trOf x w ρ r` and fiber-coset disintegration on `GoodRun x tr ρ`. -/
  trOf : (x : X) → W x → (StageTag s K → Out) → R → Tr
  V : X → Tr → (StageTag s K → Out) → Submodule F R
  center : (x : X) → W x → (StageTag s K → Out) → Tr → R
  trOf_coset : ∀ x w, Rel x w → ∀ ρ tr, GoodRun x tr ρ → ∀ v,
    v ∈ V x tr ρ → trOf x w ρ (center x w ρ tr + v) = tr
  disintegrate : ∀ x w, Rel x w → ∀ ρ (g : Tr → R → ℝ) (f_bad : Tr → ℝ),
    (Draw.uniform R).mean (fun r =>
      if GoodRun x (trOf x w ρ r) ρ then g (trOf x w ρ r) r
      else fallbackMean x w ρ r f_bad) =
    (Draw.uniform Tr).mean (fun tr =>
      if GoodRun x tr ρ then
        (uniformCoset (center x w ρ tr) (V x tr ρ)).mean (fun r => g tr r)
      else f_bad tr)
  /-- Causal stage-`j` Merkle payload `leaf x w ρ j p r` (hashed with `(j, p, payload)`). -/
  leaf : (x : X) → W x → (StageTag s K → Out) → (j : Fin (s + 1)) → BitPath (depth j) → R → Payload j
  leaf_causal : ∀ x w ρ₁ ρ₂ j, (∀ i : Fin (s + 1), i.val < j.val → ∀ k, ρ₁ ⟨i, k⟩ = ρ₂ ⟨i, k⟩) →
    leaf x w ρ₁ j = leaf x w ρ₂ j
  /-- Opened Merkle positions at stage `j` (may depend on the entire tape `ρ`, including later PoW grinds). -/
  S_open : X → (StageTag s K → Out) → (j : Fin (s + 1)) → BitPath (depth j) → Prop
  simOpen : X → (StageTag s K → Out) → Tr → (j : Fin (s + 1)) → BitPath (depth j) → Payload j
  opened_determined : ∀ x w, Rel x w → ∀ ρ r, GoodRun x (trOf x w ρ r) ρ → ∀ j p,
    S_open x ρ j p → leaf x w ρ j p r = simOpen x ρ (trOf x w ρ r) j p
  /-- Real & simulated causal block inputs for `.fs` (indexed by nonce `n` for PoW). -/
  blkReal : (x : X) → W x → R → (t : StageTag s K) → WireSt → (StageTag s K → Out) → ℕ → Block
  blkSim : X → Tr → (t : StageTag s K) → WireSt → (StageTag s K → Out) → ℕ → Block
  blkReal_causal : ∀ x w r t st ρ₁ ρ₂ n,
    (∀ t', tagLt t' t → ρ₁ t' = ρ₂ t') → blkReal x w r t st ρ₁ n = blkReal x w r t st ρ₂ n
  blkReal_grind_inj : ∀ x w r t st ρ B Accept hpos hfail pNext hnn hp,
    stepKind t = .grind B Accept hpos hfail pNext hnn hp →
    ∀ a b, a < B → b < B → blkReal x w r t st ρ a = blkReal x w r t st ρ b → a = b
  blk_determined : ∀ x w, Rel x w → ∀ ρ r, GoodRun x (trOf x w ρ r) ρ → ∀ t st n,
    blkReal x w r t st ρ n = blkSim x (trOf x w ρ r) t st ρ n
  /-- Proof-only root decoder witnessing that step `(0, 0)`'s block embeds `root₀`. -/
  extractRoot : Block → Option Digest
  extractRoot_step0 : ∀ x w r root₀ ρ n,
    extractRoot (blkReal x w r ⟨⟨0, Nat.zero_lt_succ s⟩, ⟨0, hK0⟩⟩
      (recordRoot ⟨0, Nat.zero_lt_succ s⟩ (initWire x) root₀) ρ n) = some root₀
  /-- Stage-0 global leaf guessing bound `≤ 1 / |F|` under `r ← Draw.uniform R`. -/
  stage0_leaf_guess : ∀ x w p₀ guess,
    (Draw.uniform R).prob (fun r =>
      leaf x w defaultTape ⟨0, Nat.zero_lt_succ s⟩ p₀ r = guess) ≤
      1 / (Fintype.card F : ℝ)
  /-- Per-stage unopened leaf guessing bound `≤ 1 / |F|` on the fiber coset `center + V`. -/
  unopened_leaf_guess : ∀ x w, Rel x w → ∀ ρ tr, GoodRun x tr ρ → ∀ j p₀,
    ¬ S_open x ρ j p₀ → ∀ guess,
      (uniformCoset (center x w ρ tr) (V x tr ρ)).prob (fun r =>
        leaf x w ρ j p₀ r = guess) ≤
        1 / (Fintype.card F : ℝ)

namespace FiberMultiStageSpec

variable {F : Type*} [Field F] [Fintype F]
  {Digest : Type} [Fintype Digest] [Nonempty Digest]
  {s : ℕ} {depth : Fin (s + 1) → ℕ} {Payload : Fin (s + 1) → Type}
  [∀ j, AddCommGroup (Payload j)] [∀ j, Module F (Payload j)]
  {K : Fin (s + 1) → ℕ}
  {Out Block : Type} {SQ : SqueezeSpec Digest Out}
  {R Tr X WireSt : Type} {W : X → Type}
  [AddCommGroup R] [Module F R] [Fintype R]
  [AddCommGroup Tr] [Module F Tr] [Fintype Tr]

abbrev Oracle (_spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W)) : Oracles :=
  MultiStageChainedOracles Digest depth Payload Block SQ

abbrev Tape (s : ℕ) (K : Fin (s + 1) → ℕ) (Out : Type) := StageTag s K → Out

abbrev FullOpens (Digest : Type) {s : ℕ} (depth : Fin (s + 1) → ℕ) :=
  (j : Fin (s + 1)) → Option (BitPath (depth j) → MerkleProof Digest (depth j))

abbrev ProofOpens (Digest : Type) {s : ℕ} (depth : Fin (s + 1) → ℕ) :=
  (j : Fin (s + 1)) → BitPath (depth j) → Option (MerkleProof Digest (depth j))

abbrev Proof (Digest : Type) {s : ℕ} (depth : Fin (s + 1) → ℕ) (Tr WireSt : Type) :=
  Tr × WireSt × ProofOpens Digest depth

/-- Internal state threaded through `MerkleChain`: `(runningCV, wireSt, proofOpens)`. -/
abbrev ChainSt (Digest : Type) {s : ℕ} (depth : Fin (s + 1) → ℕ) (WireSt : Type) :=
  Digest × WireSt × ProofOpens Digest depth

def updateFin {α : Fin (s + 1) → Type} (f : (i : Fin (s + 1)) → α i)
    (j : Fin (s + 1)) (v : α j) : (i : Fin (s + 1)) → α i :=
  fun i => if h : i = j then h ▸ v else f i

/-- Tail product draw sampling ALL steps `m, …, K j - 1` of stage `j` (both `.squeeze` and `.grind`
draw `y ← (stepKind t).outDraw` onto `ρ`!). -/
def stageTailDraw (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : Fin (s + 1)) (m : ℕ) (_hm : m ≤ K j)
    (ρ_acc : Tape s K Out) : Draw (Tape s K Out) :=
  if h : m < K j then
    let t : StageTag s K := ⟨j, ⟨m, h⟩⟩
    (spec.stepKind t).outDraw.bind fun y =>
      spec.stageTailDraw j (m + 1) h (Function.update ρ_acc t y)
  else
    Draw.pure ρ_acc
termination_by K j - m

/-- Full tail product draw sampling stages `j, …, s`. -/
def stagesTailDraw (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : ℕ) (_hj : j ≤ s + 1) (ρ_acc : Tape s K Out) : Draw (Tape s K Out) :=
  if h : j < s + 1 then
    (spec.stageTailDraw ⟨j, h⟩ 0 (Nat.zero_le _) ρ_acc).bind fun ρ₁ =>
      spec.stagesTailDraw (j + 1) h ρ₁
  else
    Draw.pure ρ_acc
termination_by (s + 1) - j

/-- Exact marginal distribution of the full multi-stage challenge & PoW-winning output tape. -/
def tapeDraw (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W)) :
    Draw (Tape s K Out) :=
  spec.stagesTailDraw 0 (Nat.zero_le _) spec.defaultTape

private theorem mem_stageTailDraw_prefix
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : Fin (s + 1)) (m : ℕ) (hm : m ≤ K j)
    (ρ_acc ρ' : Tape s K Out) (hmem : ρ' ∈ (spec.stageTailDraw j m hm ρ_acc).support) :
    ∀ t : StageTag s K, (t.1 ≠ j ∨ t.2.val < m) → ρ' t = ρ_acc t := by
  unfold stageTailDraw at hmem
  split_ifs at hmem with h
  · simp only [Draw.bind, Finset.mem_biUnion] at hmem
    rcases hmem with ⟨y, _, hy⟩
    have ih := spec.mem_stageTailDraw_prefix j (m + 1) h (Function.update ρ_acc ⟨j, ⟨m, h⟩⟩ y) ρ' hy
    intro t ht
    rw [ih t (ht.elim Or.inl fun hlt => Or.inr (by omega))]
    have hne : t ≠ ⟨j, ⟨m, h⟩⟩ := by
      intro heq
      rcases ht with h1 | h2
      · exact h1 (congrArg Sigma.fst heq)
      · have hm_eq : t.2.val = m := by rw [heq]
        omega
    exact Function.update_of_ne hne y ρ_acc
  · simp only [Draw.pure, Finset.mem_singleton] at hmem
    subst hmem; intro _ _; rfl
termination_by K j - m

private theorem mem_stagesTailDraw_prefix
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : ℕ) (hj : j ≤ s + 1)
    (ρ_acc ρ' : Tape s K Out) (hmem : ρ' ∈ (spec.stagesTailDraw j hj ρ_acc).support) :
    ∀ t : StageTag s K, t.1.val < j → ρ' t = ρ_acc t := by
  unfold stagesTailDraw at hmem
  split_ifs at hmem with h
  · simp only [Draw.bind, Finset.mem_biUnion] at hmem
    rcases hmem with ⟨ρ₁, hρ₁, hρ'⟩
    have ih := spec.mem_stagesTailDraw_prefix (j + 1) h ρ₁ ρ' hρ'
    have h1 := spec.mem_stageTailDraw_prefix ⟨j, h⟩ 0 (Nat.zero_le _) ρ_acc ρ₁ hρ₁
    intro t ht
    rw [ih t (by omega), h1 t (Or.inl fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)]
  · simp only [Draw.pure, Finset.mem_singleton] at hmem
    subst hmem; intro _ _; rfl
termination_by (s + 1) - j

/-- Real execution of stage `j`'s chained `.fs` steps `m, …, K j - 1` (threading `cv : Digest`). -/
def runStageStepsReal (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (r : R) (j : Fin (s + 1)) (m : ℕ) (_hm : m ≤ K j)
    (cv : Digest) (st : WireSt) (ρ : Tape s K Out) :
    PAlgo spec.Oracle (Digest × WireSt × Tape s K Out) :=
  if h : m < K j then
    let t : StageTag s K := ⟨j, ⟨m, h⟩⟩
    match spec.stepKind t with
    | .squeeze => do
        let y ← PAlgo.call (O := spec.Oracle) .fs (cv, spec.blkReal x w r t st ρ 0)
        spec.runStageStepsReal x w r j (m + 1) h (SQ.nextState y) (spec.updSqueeze t st y)
          (Function.update ρ t y)
    | .grind B Accept _ _ _ _ _ => do
        let res ← grindRealFrom (O := spec.Oracle) .fs
          (fun n => (cv, spec.blkReal x w r t st ρ n)) Accept 0 B
        let cv' := match res with | some (_, y) => SQ.nextState y | none => cv
        let ρ' := match res with | some (_, y) => Function.update ρ t y | none => ρ
        spec.runStageStepsReal x w r j (m + 1) h cv' (spec.updGrind t st res) ρ'
  else
    pure (cv, st, ρ)
termination_by K j - m

/-- Real execution of stages `j, …, s` on `MultiStageChainedOracles`. -/
def runStagesReal (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (r : R) (j : ℕ) (_hj : j ≤ s + 1)
    (cv : Digest) (st : WireSt) (opens : FullOpens Digest depth) (ρ : Tape s K Out) :
    PAlgo spec.Oracle (Digest × WireSt × FullOpens Digest depth × Tape s K Out) :=
  if h : j < s + 1 then
    let jf : Fin (s + 1) := ⟨j, h⟩
    let T := chainedStageTree Digest depth Payload Block SQ jf
    do
      let res ← commitTree T (depth jf) (fun p => (p, spec.leaf x w ρ jf p r))
      let st₁ := spec.recordRoot jf st res.1
      let opens₁ := updateFin opens jf (some res.2)
      let (cv₂, st₂, ρ₂) ← spec.runStageStepsReal x w r jf 0 (Nat.zero_le _) cv st₁ ρ
      spec.runStagesReal x w r (j + 1) h cv₂ st₂ opens₁ ρ₂
  else
    pure (cv, st, opens, ρ)
termination_by (s + 1) - j

def restrictAllOpens (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (ρ : Tape s K Out) (opens : FullOpens Digest depth) : ProofOpens Digest depth :=
  fun j p => (opens j).bind fun pf => restrictOpenings (spec.S_open x ρ j) pf p

/-- **Honest Multi-Stage Chained Prover (`prove`)** running directly on `Chained.realOracles`. -/
def prove (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) : PAlgo spec.Oracle (Proof Digest depth Tr WireSt) := do
  let r ← PAlgo.draw (Draw.uniform R)
  let j₀ : Fin (s + 1) := ⟨0, Nat.zero_lt_succ s⟩
  let T₀ := chainedStageTree Digest depth Payload Block SQ j₀
  let res₀ ← commitTree T₀ (depth j₀)
    (fun p => (p, spec.leaf x w spec.defaultTape j₀ p r))
  let st₁ := spec.recordRoot j₀ (spec.initWire x) res₀.1
  let opens₁ : FullOpens Digest depth := updateFin (fun _ => none) j₀ (some res₀.2)
  let (cv₂, st₂, ρ₂) ← spec.runStageStepsReal x w r j₀ 0 (Nat.zero_le _) spec.s₀ st₁ spec.defaultTape
  let (_, stFin, opensFin, ρFin) ← spec.runStagesReal x w r 1
    (Nat.succ_le_of_lt (Nat.zero_lt_succ s)) cv₂ st₂ opens₁ ρ₂
  pure (spec.trOf x w ρFin r, stFin, spec.restrictAllOpens x ρFin opensFin)

/-- Simulated/patched execution of stage `j`'s steps `m, …, K j - 1` using pre-sampled `ρ`. -/
def runStageStepsSim (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (blkOf : (t : StageTag s K) → WireSt → Tape s K Out → ℕ → Block)
    (j : Fin (s + 1)) (m : ℕ) (_hm : m ≤ K j)
    (cv : Digest) (st : WireSt) (ρ : Tape s K Out) :
    SimAlgo spec.Oracle (Digest × WireSt) :=
  if h : m < K j then
    let t : StageTag s K := ⟨j, ⟨m, h⟩⟩
    match spec.stepKind t with
    | .squeeze => do
        SimAlgo.patch (O := spec.Oracle) .fs (cv, blkOf t st ρ 0) (ρ t)
        spec.runStageStepsSim blkOf j (m + 1) h (SQ.nextState (ρ t)) (spec.updSqueeze t st (ρ t)) ρ
    | .grind B Accept _ hfail _ _ _ => do
        let res ← grindSimFrom (O := spec.Oracle) .fs (fun n => (cv, blkOf t st ρ n))
          SQ.dist Accept hfail (ρ t) 0 B
        spec.runStageStepsSim blkOf j (m + 1) h (SQ.nextState (ρ t)) (spec.updGrind t st res) ρ
  else
    pure (cv, st)
termination_by K j - m

private theorem runStageStepsSim_onlyIdx
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (blkOf : (t : StageTag s K) → WireSt → Tape s K Out → ℕ → Block)
    (j : Fin (s + 1)) (m : ℕ) (hm : m ≤ K j)
    (cv : Digest) (st : WireSt) (ρ : Tape s K Out) :
    (spec.runStageStepsSim blkOf j m hm cv st ρ).OnlyIdx IsChainedFS := by
  unfold runStageStepsSim
  split_ifs with h
  · cases hk : spec.stepKind ⟨j, ⟨m, h⟩⟩ with
    | squeeze =>
        simp only [hk]
        have hpat : (SimAlgo.patch (O := spec.Oracle) .fs
            (cv, blkOf ⟨j, ⟨m, h⟩⟩ st ρ 0) (ρ ⟨j, ⟨m, h⟩⟩)).OnlyIdx IsChainedFS := ⟨trivial, trivial⟩
        exact SimAlgo.OnlyIdx.bind hpat fun _ =>
          spec.runStageStepsSim_onlyIdx blkOf j (m + 1) h _ _ ρ
    | grind B Accept hpos hfail pNext hnn hp =>
        simp only [hk]
        exact SimAlgo.OnlyIdx.bind
          (grindSimFrom_onlyIdx (O := spec.Oracle) .fs trivial _ _ Accept hfail _ 0 B) fun _ =>
            spec.runStageStepsSim_onlyIdx blkOf j (m + 1) h _ _ ρ
  · trivial
termination_by K j - m

/-- Multi-stage `MerkleChain` on `MultiStageChainedOracles` (sharing `.base .leaf` via key disjointness!). -/
def stagesMerkleChain (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (r : R) (tr : Tr) (ρ : Tape s K Out)
    (blkOf : (t : StageTag s K) → WireSt → Tape s K Out → ℕ → Block)
    (j : ℕ) (_hj : j ≤ s + 1) :
    MerkleChain (chainedMerkleHash Digest depth Payload Block SQ)
      (ChainSt Digest depth WireSt) (ChainSt Digest depth WireSt) :=
  if h : j < s + 1 then
    let jf : Fin (s + 1) := ⟨j, h⟩
    let T := chainedStageTree Digest depth Payload Block SQ jf
    MerkleChain.cons T (depth jf) (spec.S_open x ρ jf)
      (fun p => (p, spec.leaf x w ρ jf p r))
      (fun p => (p, spec.simOpen x ρ tr jf p))
      (fun st out => do
        let wire₁ := spec.recordRoot jf st.2.1 out.1
        let opens₁ := updateFin st.2.2 jf out.2
        let (cv₂, wire₂) ← spec.runStageStepsSim blkOf jf 0 (Nat.zero_le _) st.1 wire₁ ρ
        pure (cv₂, wire₂, opens₁))
      (spec.stagesMerkleChain x w r tr ρ blkOf (j + 1) h)
  else
    MerkleChain.nil
termination_by (s + 1) - j

/-- Witness-free simulated `MerkleChain` (depends ONLY on `(x, tr, ρ)`). -/
def simMerkleChain (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (tr : Tr) (ρ : Tape s K Out) (j : ℕ) (_hj : j ≤ s + 1) :
    MerkleChain (chainedMerkleHash Digest depth Payload Block SQ)
      (ChainSt Digest depth WireSt) (ChainSt Digest depth WireSt) :=
  if h : j < s + 1 then
    let jf : Fin (s + 1) := ⟨j, h⟩
    let T := chainedStageTree Digest depth Payload Block SQ jf
    MerkleChain.cons T (depth jf) (spec.S_open x ρ jf)
      (fun p => (p, spec.simOpen x ρ tr jf p))
      (fun p => (p, spec.simOpen x ρ tr jf p))
      (fun st out => do
        let wire₁ := spec.recordRoot jf st.2.1 out.1
        let opens₁ := updateFin st.2.2 jf out.2
        let (cv₂, wire₂) ← spec.runStageStepsSim (spec.blkSim x tr) jf 0 (Nat.zero_le _) st.1 wire₁ ρ
        pure (cv₂, wire₂, opens₁))
      (spec.simMerkleChain x tr ρ (j + 1) h)
  else
    MerkleChain.nil
termination_by (s + 1) - j

/-- **Witness-Free Multi-Stage Programmable-ROM Simulator (`sim`)** on `Chained.realOracles`. -/
def sim (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) : SimAlgo spec.Oracle (Proof Digest depth Tr WireSt) := do
  let ρ ← SimAlgo.draw spec.tapeDraw
  let tr ← SimAlgo.draw (Draw.uniform Tr)
  let fin ← (spec.simMerkleChain x tr ρ 0 (Nat.zero_le _)).toSim (Draw.uniform Digest)
    (spec.s₀, spec.initWire x, fun _ _ => none)
  pure (tr, fin.2.1, fin.2.2)

/-! ## 5. Exact Statistical Error & Work Rates -/

def sumNodesFrom (depth : Fin (s + 1) → ℕ) (j : ℕ) (_hj : j ≤ s + 1) : ℕ :=
  if h : j < s + 1 then (2 ^ depth ⟨j, h⟩ - 1) + sumNodesFrom depth (j + 1) h else 0
termination_by (s + 1) - j

def stageChainStatErr (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : ℕ) (_hj : j ≤ s + 1) : ℝ :=
  if h : j < s + 1 then
    let H := chainedMerkleHash Digest depth Payload Block SQ
    let d := depth ⟨j, h⟩
    (3 * treeCleanErr H 2 d + hop1Err H 2 d) +
    3 * ((2 ^ d - 1 : ℕ) : ℝ) * (sumNodesFrom depth (j + 1) h : ℝ) * H.pMax +
    spec.stageChainStatErr (j + 1) h
  else 0
termination_by (s + 1) - j

private theorem stageChainStatErr_nonneg
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : ℕ) (hj : j ≤ s + 1) : 0 ≤ spec.stageChainStatErr j hj := by
  unfold stageChainStatErr
  split_ifs with h
  · let H := chainedMerkleHash Digest depth Payload Block SQ
    have h1 := treeCleanErr_nonneg H 2 (depth ⟨j, h⟩)
    have h2 := hop1Err_nonneg H 2 (depth ⟨j, h⟩)
    have h3 : 0 ≤ 3 * ((2 ^ depth ⟨j, h⟩ - 1 : ℕ) : ℝ) * (sumNodesFrom depth (j + 1) h : ℝ) * H.pMax :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) H.pMax_nonneg
    have h4 := spec.stageChainStatErr_nonneg (j + 1) h
    linarith
  · exact le_rfl
termination_by (s + 1) - j

/-- Step-wise chained `.fs` collision + PoW exhaustion error starting at `fsStates` bound `k`. -/
def stageStepErr (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : Fin (s + 1)) (m : ℕ) (_hm : m ≤ K j) (k : ℕ) : ℝ :=
  if h : m < K j then
    let sk := spec.stepKind ⟨j, ⟨m, h⟩⟩
    sk.exhaustErr + ((k + 1 : ℕ) : ℝ) * sk.pNext +
      spec.stageStepErr j (m + 1) h (k + 1)
  else 0
termination_by K j - m

def stagesStepErr (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : ℕ) (_hj : j ≤ s + 1) (k : ℕ) : ℝ :=
  if h : j < s + 1 then
    spec.stageStepErr ⟨j, h⟩ 0 (Nat.zero_le _) k +
      spec.stagesStepErr (j + 1) h (k + K ⟨j, h⟩)
  else 0
termination_by (s + 1) - j

def stagePNextSum (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : Fin (s + 1)) (m : ℕ) (_hm : m ≤ K j) : ℝ :=
  if h : m < K j then
    (spec.stepKind ⟨j, ⟨m, h⟩⟩).pNext + spec.stagePNextSum j (m + 1) h
  else 0
termination_by K j - m

def stagesPNextSum (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : ℕ) (_hj : j ≤ s + 1) : ℝ :=
  if h : j < s + 1 then
    spec.stagePNextSum ⟨j, h⟩ 0 (Nat.zero_le _) + spec.stagesPNextSum (j + 1) h
  else 0
termination_by (s + 1) - j

private theorem stagePNextSum_nonneg
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : Fin (s + 1)) (m : ℕ) (hm : m ≤ K j) : 0 ≤ spec.stagePNextSum j m hm := by
  unfold stagePNextSum
  split_ifs with h
  · exact add_nonneg (spec.stepKind ⟨j, ⟨m, h⟩⟩).pNext_nonneg (spec.stagePNextSum_nonneg j (m + 1) h)
  · exact le_rfl
termination_by K j - m

private theorem stagesPNextSum_nonneg
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : ℕ) (hj : j ≤ s + 1) : 0 ≤ spec.stagesPNextSum j hj := by
  unfold stagesPNextSum
  split_ifs with h
  · exact add_nonneg (spec.stagePNextSum_nonneg ⟨j, h⟩ 0 (Nat.zero_le _)) (spec.stagesPNextSum_nonneg (j + 1) h)
  · exact le_rfl
termination_by (s + 1) - j

private theorem stageStepErr_nonneg
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : Fin (s + 1)) (m : ℕ) (hm : m ≤ K j) (k : ℕ) : 0 ≤ spec.stageStepErr j m hm k := by
  unfold stageStepErr
  split_ifs with h
  · have h1 := (spec.stepKind ⟨j, ⟨m, h⟩⟩).exhaustErr_nonneg
    have h2 := mul_nonneg (Nat.cast_nonneg (k + 1)) (spec.stepKind ⟨j, ⟨m, h⟩⟩).pNext_nonneg
    have h3 := spec.stageStepErr_nonneg j (m + 1) h (k + 1)
    linarith
  · exact le_rfl
termination_by K j - m

private theorem stagesStepErr_nonneg
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : ℕ) (hj : j ≤ s + 1) (k : ℕ) : 0 ≤ spec.stagesStepErr j hj k := by
  unfold stagesStepErr
  split_ifs with h
  · exact add_nonneg (spec.stageStepErr_nonneg ⟨j, h⟩ 0 (Nat.zero_le _) k)
      (spec.stagesStepErr_nonneg (j + 1) h (k + K ⟨j, h⟩))
  · exact le_rfl
termination_by (s + 1) - j

private theorem stageStepErr_add
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : Fin (s + 1)) (m : ℕ) (hm : m ≤ K j) (k₀ a : ℕ) :
    spec.stageStepErr j m hm (k₀ + a) =
      spec.stageStepErr j m hm a + (k₀ : ℝ) * spec.stagePNextSum j m hm := by
  unfold stageStepErr stagePNextSum
  split_ifs with h
  · have ih := spec.stageStepErr_add j (m + 1) h k₀ (a + 1)
    rw [show k₀ + a + 1 = k₀ + (a + 1) by omega]
    rw [ih]
    push_cast; ring
  · simp
termination_by K j - m

private theorem stagesStepErr_add
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (j : ℕ) (hj : j ≤ s + 1) (k₀ a : ℕ) :
    spec.stagesStepErr j hj (k₀ + a) =
      spec.stagesStepErr j hj a + (k₀ : ℝ) * spec.stagesPNextSum j hj := by
  unfold stagesStepErr stagesPNextSum
  split_ifs with h
  · rw [spec.stageStepErr_add ⟨j, h⟩ 0 (Nat.zero_le _) k₀ a,
        show k₀ + a + K ⟨j, h⟩ = k₀ + (a + K ⟨j, h⟩) by omega,
        spec.stagesStepErr_add (j + 1) h k₀ (a + K ⟨j, h⟩)]
    ring
  · simp
termination_by (s + 1) - j

/-- Pre-proof per-query work rate on `MultiStageChainedOracles`:
- `.base .leaf`: exact **`1 / |F|`** (across ALL `s + 1` stages, zero `2^d` factor, zero `(s + 1)` factor!),
- `.base .node`: `((2^{d_0} - 1) + ∑_j (2^{d_j} - 1)) / |Digest|`,
- `.fs`: `1 / |Digest| + ∑_t pNext_t` (independent of PoW nonce budget `B`!). -/
def εPre (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W)) :
    RealIdx BinaryIdx → ℝ
  | .base .leaf => 1 / (Fintype.card F : ℝ)
  | .base .node =>
      (((2 ^ depth ⟨0, Nat.zero_lt_succ s⟩ - 1 : ℕ) : ℝ) +
       (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ)) / (Fintype.card Digest : ℝ)
  | .fs => 1 / (Fintype.card Digest : ℝ) + spec.stagesPNextSum 0 (Nat.zero_le _)

/-- Post-proof per-query work rate on `MultiStageChainedOracles`:
- `.base .leaf`: exact **`1 / |F|`**,
- `.base .node`: `(∑_j (2^{d_j} - 1)) / |Digest|`,
- `.fs`: **`0`**! -/
def εPost (_spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W)) :
    RealIdx BinaryIdx → ℝ
  | .base .leaf => 1 / (Fintype.card F : ℝ)
  | .base .node => (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) / (Fintype.card Digest : ℝ)
  | .fs => 0

/-- Total statistical error (bad-tape error + stage-0 clean error + chained step collision & PoW
exhaustion error + multi-stage Merkle hiding error). -/
def εStat (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (εBadTape : ℝ) : ℝ :=
  εBadTape +
  2 * treeCleanErr (chainedMerkleHash Digest depth Payload Block SQ) 2
    (depth ⟨0, Nat.zero_lt_succ s⟩) +
  spec.stagesStepErr 0 (Nat.zero_le _) 0 +
  spec.stageChainStatErr 0 (Nat.zero_le _)

/-! ## 6. Key-Disjoint `MerkleChain` Properties & Single-Step Chained Hybrid Lemma -/

private theorem stagesMerkleChain_totalNodes
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (r : R) (tr : Tr) (ρ : Tape s K Out) (blkOf)
    (j : ℕ) (hj : j ≤ s + 1) :
    (spec.stagesMerkleChain x w r tr ρ blkOf j hj).totalNodes = sumNodesFrom depth j hj := by
  unfold stagesMerkleChain sumNodesFrom
  split_ifs with h
  · simp only [MerkleChain.totalNodes, spec.stagesMerkleChain_totalNodes x w r tr ρ blkOf (j + 1) h]
  · rfl
termination_by (s + 1) - j

private theorem stagesMerkleChain_chainStatErr
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (r : R) (tr : Tr) (ρ : Tape s K Out) (blkOf)
    (j : ℕ) (hj : j ≤ s + 1) :
    (spec.stagesMerkleChain x w r tr ρ blkOf j hj).chainStatErr 2 = spec.stageChainStatErr j hj := by
  unfold MerkleChain.chainStatErr stagesMerkleChain stageChainStatErr
  split_ifs with h
  · simp only [MerkleChain.chainHop1Err, MerkleChain.sumTreeCleanErr,
      spec.stagesMerkleChain_totalNodes x w r tr ρ blkOf (j + 1) h]
    have ih := spec.stagesMerkleChain_chainStatErr x w r tr ρ blkOf (j + 1) h
    unfold MerkleChain.chainStatErr at ih
    linarith
  · simp [MerkleChain.chainHop1Err, MerkleChain.sumTreeCleanErr]
termination_by (s + 1) - j

private theorem stagesMerkleChain_allLeafKeys_stage
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (r : R) (tr : Tr) (ρ : Tape s K Out) (blkOf)
    (j : ℕ) (hj : j ≤ s + 1)
    {key : Oracles.Key spec.Oracle}
    (hmem : key ∈ (spec.stagesMerkleChain x w r tr ρ blkOf j hj).allLeafKeys) :
    ∃ (i : Fin (s + 1)) (vp : BitPath (depth i) × Payload i),
      j ≤ i.val ∧ key = ⟨RealIdx.base BinaryIdx.leaf, ⟨i, vp⟩⟩ := by
  unfold stagesMerkleChain at hmem
  split_ifs at hmem with h
  · simp only [MerkleChain.allLeafKeys, Finset.mem_union] at hmem
    rcases hmem with hhead | htail
    · simp only [leafKeys, chainedStageTree, Finset.mem_image, Finset.mem_univ, true_and] at hhead
      rcases hhead with ⟨p, rfl⟩
      exact ⟨⟨j, h⟩, _, le_rfl, rfl⟩
    · rcases spec.stagesMerkleChain_allLeafKeys_stage x w r tr ρ blkOf (j + 1) h htail with
        ⟨i, vp, hi, hke⟩
      exact ⟨i, vp, by omega, hke⟩
  · simp [MerkleChain.allLeafKeys] at hmem
termination_by (s + 1) - j

private theorem stagesMerkleChain_valid
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    {x : X} {w : W x} (hRel : spec.Rel x w)
    {ρ : Tape s K Out} {r : R} {tr : Tr} (htr : spec.trOf x w ρ r = tr)
    (hGood : spec.GoodRun x tr ρ)
    (j : ℕ) (hj : j ≤ s + 1) :
    (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).Valid
      IsChainedFS (RealIdx.base BinaryIdx.node) := by
  unfold stagesMerkleChain
  split_ifs with h
  · dsimp only [MerkleChain.Valid]
    refine ⟨rfl, id, (by intro hc; cases hc), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro key hk1 hk2
      simp only [leafKeys, chainedStageTree, Finset.mem_image, Finset.mem_univ, true_and] at hk1
      rcases hk1 with ⟨p, rfl⟩
      rcases spec.stagesMerkleChain_allLeafKeys_stage x w r tr ρ (spec.blkSim x tr) (j + 1) h hk2
        with ⟨i, vp, hi, hke⟩
      have hj_eq : (⟨j, h⟩ : Fin (s + 1)) = i :=
        congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj_iff.mp hke).2)
      have : j = i.val := congrArg Fin.val hj_eq
      omega
    · intro p hp
      have hdet := spec.opened_determined x w hRel ρ r (htr.symm ▸ hGood) ⟨j, h⟩ p hp
      rw [htr] at hdet
      exact Prod.ext rfl hdet
    · intro p₁ p₂ hp; exact (Prod.mk.inj hp).1
    · intro st out
      exact SimAlgo.OnlyIdx.bind
        (spec.runStageStepsSim_onlyIdx (spec.blkSim x tr) ⟨j, h⟩ 0 (Nat.zero_le _) st.1 _ ρ)
        fun _ => trivial
    · exact spec.stagesMerkleChain_valid hRel htr hGood (j + 1) h
  · trivial
termination_by (s + 1) - j

private theorem runStageStepsSim_congr_blk
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (blk₁ blk₂ : (t : StageTag s K) → WireSt → Tape s K Out → ℕ → Block)
    (j : Fin (s + 1)) (m : ℕ) (hm : m ≤ K j)
    (cv : Digest) (wire : WireSt) (ρ₁ ρ₂ : Tape s K Out)
    (hρ : ∀ k : Fin (K j), m ≤ k.val → ρ₁ ⟨j, k⟩ = ρ₂ ⟨j, k⟩)
    (hblk : ∀ k : Fin (K j), m ≤ k.val → ∀ st n, blk₁ ⟨j, k⟩ st ρ₁ n = blk₂ ⟨j, k⟩ st ρ₂ n) :
    spec.runStageStepsSim blk₁ j m hm cv wire ρ₁ =
    spec.runStageStepsSim blk₂ j m hm cv wire ρ₂ := by
  unfold runStageStepsSim
  split_ifs with hm'
  · have hρm := hρ ⟨m, hm'⟩ le_rfl
    have hblkm : ∀ n, blk₁ ⟨j, ⟨m, hm'⟩⟩ wire ρ₁ n = blk₂ ⟨j, ⟨m, hm'⟩⟩ wire ρ₂ n :=
      fun n => hblk ⟨m, hm'⟩ le_rfl wire n
    cases hk : spec.stepKind ⟨j, ⟨m, hm'⟩⟩ with
    | squeeze =>
        simp only [hk, hρm, hblkm]
        congr 1; funext _
        exact spec.runStageStepsSim_congr_blk blk₁ blk₂ j (m + 1) hm' _ _ ρ₁ ρ₂
          (fun k hk' => hρ k (by omega)) (fun k hk' => hblk k (by omega))
    | grind B Accept hpos hfail pNext hnn hp =>
        simp only [hk, hρm]
        have hfn : (fun n => (cv, blk₁ ⟨j, ⟨m, hm'⟩⟩ wire ρ₁ n)) =
            (fun n => (cv, blk₂ ⟨j, ⟨m, hm'⟩⟩ wire ρ₂ n)) := funext fun n => by rw [hblkm n]
        rw [hfn]
        congr 1; funext _
        exact spec.runStageStepsSim_congr_blk blk₁ blk₂ j (m + 1) hm' _ _ ρ₁ ρ₂
          (fun k hk' => hρ k (by omega)) (fun k hk' => hblk k (by omega))
  · rfl
termination_by K j - m

private theorem stagesMerkleChain_toReal_blkSim
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    {x : X} {w : W x} (hRel : spec.Rel x w)
    {ρ : Tape s K Out} (r : R) (hGood : spec.GoodRun x (spec.trOf x w ρ r) ρ)
    (j : ℕ) (hj : j ≤ s + 1) (st : ChainSt Digest depth WireSt) :
    (spec.stagesMerkleChain x w r (0 : Tr) ρ (spec.blkReal x w r) j hj).toReal st =
    (spec.stagesMerkleChain x w r (spec.trOf x w ρ r) ρ
      (spec.blkSim x (spec.trOf x w ρ r)) j hj).toReal st := by
  unfold stagesMerkleChain
  split_ifs with h
  · simp only [MerkleChain.toReal]
    congr 1; funext res
    congr 1
    · congr 1
      exact spec.runStageStepsSim_congr_blk _ _ ⟨j, h⟩ 0 (Nat.zero_le _) st.1 _ ρ ρ
        (fun _ _ => rfl) (fun k _ wire n => spec.blk_determined x w hRel ρ r hGood ⟨⟨j, h⟩, k⟩ wire n)
    · funext mid
      exact spec.stagesMerkleChain_toReal_blkSim hRel r hGood (j + 1) h mid
  · rfl
termination_by (s + 1) - j

private theorem stagesMerkleChain_toSim_eq_simMerkleChain
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (r : R) (tr : Tr) (ρ : Tape s K Out) (j : ℕ) (hj : j ≤ s + 1)
    (st : ChainSt Digest depth WireSt) :
    (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).toSim (Draw.uniform Digest) st =
    (spec.simMerkleChain x tr ρ j hj).toSim (Draw.uniform Digest) st := by
  unfold stagesMerkleChain simMerkleChain
  split_ifs with h
  · simp only [MerkleChain.toSim]
    congr 1; funext out; congr 1; funext mid
    exact spec.stagesMerkleChain_toSim_eq_simMerkleChain x w r tr ρ (j + 1) h mid
  · rfl
termination_by (s + 1) - j

private theorem restrictAllOpens_updateFin
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (ρ : Tape s K Out) (opens : FullOpens Digest depth)
    (jf : Fin (s + 1)) (pf : BitPath (depth jf) → MerkleProof Digest (depth jf)) :
    spec.restrictAllOpens x ρ (updateFin opens jf (some pf)) =
    updateFin (spec.restrictAllOpens x ρ opens) jf (restrictOpenings (spec.S_open x ρ jf) pf) := by
  funext i p
  unfold restrictAllOpens updateFin
  by_cases hi : i = jf
  · subst hi; simp
  · simp [hi]

/-- **Single-Step Chained Hybrid Lemma (`oneStep_vs_sim`):**
Converts ONE real `.fs` squeeze or sequential PoW grind at step `t = ⟨j, ⟨m, h⟩⟩` into
pre-sampling `y ← (stepKind t).outDraw` + `.patch` / `grindSimFrom`, paying at most
`sk.exhaustErr + ((k + 1 : ℕ) : ℝ) * sk.pNext` and guaranteeing `SQ.nextState y ∉ fsStates ℓ'`
and `(fsStates ℓ').card ≤ k + 1` on the continuation! -/
private theorem oneStep_vs_sim
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (r : R) (j : Fin (s + 1)) (m : ℕ) (h : m < K j)
    (cv : Digest) (st : WireSt) (ρ_acc : Tape s K Out)
    (ℓ : Log spec.Oracle) {k : ℕ} (hcard : (fsStates ℓ).card ≤ k)
    (hfresh : ∀ n, (⟨RealIdx.fs, (cv, spec.blkReal x w r ⟨j, ⟨m, h⟩⟩ st ρ_acc n)⟩ : Oracles.Key _) ∉ Log.keysOf ℓ)
    {fReal : Log spec.Oracle → Digest × WireSt × Tape s K Out → ℝ}
    {fSim : Out → Log spec.Oracle → WireSt → ℝ}
    (hfR : ∀ ℓ' out, 0 ≤ fReal ℓ' out ∧ fReal ℓ' out ≤ 1)
    (hfS : ∀ y ℓ' wire, 0 ≤ fSim y ℓ' wire ∧ fSim y ℓ' wire ≤ 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hcont : ∀ (y : Out) (ℓ' : Log spec.Oracle) (wire' : WireSt),
      SQ.nextState y ∉ fsStates ℓ' → (fsStates ℓ').card ≤ k + 1 →
      |fReal ℓ' (SQ.nextState y, wire', Function.update ρ_acc ⟨j, ⟨m, h⟩⟩ y) -
        fSim y ℓ' wire'| ≤ err) :
    let t : StageTag s K := ⟨j, ⟨m, h⟩⟩
    let sk := spec.stepKind t
    |(match sk with
      | .squeeze =>
          evalMean (PAlgo.call (O := spec.Oracle) .fs (cv, spec.blkReal x w r t st ρ_acc 0)) ℓ
            (fun ℓ' y => fReal ℓ' (SQ.nextState y, spec.updSqueeze t st y, Function.update ρ_acc t y))
      | .grind B Accept _ _ _ _ _ =>
          evalMean (grindRealFrom (O := spec.Oracle) .fs
              (fun n => (cv, spec.blkReal x w r t st ρ_acc n)) Accept 0 B) ℓ
            (fun ℓ' res =>
              let cv' := match res with | some (_, y) => SQ.nextState y | none => cv
              let ρ' := match res with | some (_, y) => Function.update ρ_acc t y | none => ρ_acc
              fReal ℓ' (cv', spec.updGrind t st res, ρ'))) -
      sk.outDraw.mean (fun y =>
        match sk with
        | .squeeze =>
            evalSimMean (SimAlgo.patch (O := spec.Oracle) .fs (cv, spec.blkReal x w r t st ρ_acc 0) y) ℓ
              (fun ℓ' _ => fSim y ℓ' (spec.updSqueeze t st y))
        | .grind B Accept _ hfail _ _ _ =>
            evalSimMean (grindSimFrom (O := spec.Oracle) .fs
                (fun n => (cv, spec.blkReal x w r t st ρ_acc n)) SQ.dist Accept hfail y 0 B) ℓ
              (fun ℓ' res => fSim y ℓ' (spec.updGrind t st res)))| ≤
      sk.exhaustErr + ((k + 1 : ℕ) : ℝ) * sk.pNext + err := by
  intro t sk
  let Bad : Finset Digest := insert cv (fsStates ℓ)
  have hBad_card : Bad.card ≤ k + 1 := (Finset.card_insert_le cv (fsStates ℓ)).trans (Nat.add_le_add_right hcard 1)
  have hbad_prob : sk.outDraw.prob (fun y => SQ.nextState y ∈ Bad) ≤ ((k + 1 : ℕ) : ℝ) * sk.pNext := by
    have h1 := Merkle.draw_prob_mem_finset_le sk.outDraw SQ.nextState sk.nextState_prob_le Bad
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hBad_card) sk.pNext_nonneg)
  have hbad_mean : sk.outDraw.mean (fun y => if SQ.nextState y ∈ Bad then (1 : ℝ) else 0) ≤
      ((k + 1 : ℕ) : ℝ) * sk.pNext := by
    refine (sk.outDraw.mean_mono fun y _ => ?_).trans hbad_prob
    by_cases h : SQ.nextState y ∈ Bad <;> simp [h]
  dsimp only [sk]
  cases hk : spec.stepKind t with
  | squeeze =>
      have hlook : Log.lookup ℓ .fs (cv, spec.blkReal x w r t st ρ_acc 0) = none :=
        (Log.lookup_eq_none_iff_not_mem_keys ℓ .fs _).mpr (hfresh 0)
      have hsk_out : sk.outDraw = SQ.dist := by dsimp [sk]; rw [hk]; rfl
      have hsk_pn : sk.pNext = SQ.pState := by dsimp [sk]; rw [hk]; rfl
      rw [hsk_out, hsk_pn] at hbad_mean
      dsimp only [ChainedStepKind.outDraw, ChainedStepKind.exhaustErr, ChainedStepKind.pNext]
      simp only [PAlgo.call, SimAlgo.patch, evalMean, evalSimMean, hlook, zero_add]
      rw [← SQ.dist.mean_sub]
      refine (SQ.dist.abs_mean_le _).trans ?_
      have hpt : SQ.dist.mean (fun y =>
            |fReal (Log.snoc ℓ .fs (cv, spec.blkReal x w r t st ρ_acc 0) y)
                (SQ.nextState y, spec.updSqueeze t st y, Function.update ρ_acc t y) -
              fSim y (Log.snoc ℓ .fs (cv, spec.blkReal x w r t st ρ_acc 0) y)
                (spec.updSqueeze t st y)|) ≤
          SQ.dist.mean (fun y => (if SQ.nextState y ∈ Bad then (1 : ℝ) else 0) + err) := by
        refine SQ.dist.mean_mono fun y _ => ?_
        by_cases hmem : SQ.nextState y ∈ Bad
        · simp only [hmem, ↓reduceIte]
          exact (abs_sub_le_one_of_unit (hfR _ _) (hfS _ _ _)).trans (by linarith)
        · simp only [hmem, ↓reduceIte, zero_add]
          have hfs_eq : fsStates (Log.snoc ℓ .fs (cv, spec.blkReal x w r t st ρ_acc 0) y) = Bad :=
            fsStates_snoc_fs ℓ cv _ y
          refine hcont y _ _ ?_ ?_
          · rwa [hfs_eq]
          · rw [hfs_eq]; exact hBad_card
      refine hpt.trans ?_
      rw [SQ.dist.mean_add, SQ.dist.mean_const]
      linarith [hbad_mean]
  | grind B Accept hpos hfail pNext hnn hp =>
      have hsk_out : sk.outDraw = Draw.cond SQ.dist Accept hpos := by dsimp [sk]; rw [hk]; rfl
      have hsk_pn : sk.pNext = pNext := by dsimp [sk]; rw [hk]; rfl
      rw [hsk_out, hsk_pn] at hbad_mean
      dsimp only [ChainedStepKind.outDraw, ChainedStepKind.exhaustErr, ChainedStepKind.pNext]
      have hkey_inj : ∀ a b, a < B → b < B →
          (cv, spec.blkReal x w r t st ρ_acc (0 + a)) =
          (cv, spec.blkReal x w r t st ρ_acc (0 + b)) → a = b := fun a b ha hb heq =>
        spec.blkReal_grind_inj x w r t st ρ_acc B Accept hpos hfail pNext hnn hp hk a b ha hb
          (by simpa using congrArg Prod.snd heq)
      have hkey_fresh : ∀ n < B,
          (⟨RealIdx.fs, (cv, spec.blkReal x w r t st ρ_acc (0 + n))⟩ : Oracles.Key spec.Oracle) ∉
            Log.keysOf ℓ := fun n _ => hfresh _
      rw [grindReal_eq_grindSim_of_fresh (O := spec.Oracle) .fs
        (fun n => (cv, spec.blkReal x w r t st ρ_acc n)) SQ.dist Accept hpos hfail 0 B ℓ
        hkey_inj (fun _ _ => rfl) hkey_fresh]
      rw [← (Draw.cond SQ.dist Accept hpos).mean_sub]
      refine ((Draw.cond SQ.dist Accept hpos).abs_mean_le _).trans ?_
      have hex_nn : 0 ≤ (1 - SQ.dist.prob Accept) ^ B :=
        pow_nonneg (sub_nonneg.mpr (SQ.dist.prob_le_one Accept)) B
      have hpt : (Draw.cond SQ.dist Accept hpos).mean (fun y =>
            |evalSimMean (grindSimFrom (O := spec.Oracle) .fs
                  (fun n => (cv, spec.blkReal x w r t st ρ_acc n)) SQ.dist Accept hfail y 0 B) ℓ
                (fun ℓ' res =>
                  let cv' := match res with | some (_, y') => SQ.nextState y' | none => cv
                  let ρ' := match res with | some (_, y') => Function.update ρ_acc t y' | none => ρ_acc
                  fReal ℓ' (cv', spec.updGrind t st res, ρ')) -
              evalSimMean (grindSimFrom (O := spec.Oracle) .fs
                  (fun n => (cv, spec.blkReal x w r t st ρ_acc n)) SQ.dist Accept hfail y 0 B) ℓ
                (fun ℓ' res => fSim y ℓ' (spec.updGrind t st res))|) ≤
          (Draw.cond SQ.dist Accept hpos).mean (fun y =>
            (1 - SQ.dist.prob Accept) ^ B + (if SQ.nextState y ∈ Bad then (1 : ℝ) else 0) + err) := by
        refine (Draw.cond SQ.dist Accept hpos).mean_mono fun y _ => ?_
        by_cases hmem : SQ.nextState y ∈ Bad
        · simp only [hmem, ↓reduceIte]
          exact (abs_sub_le_one_of_unit
            (evalSimMean_unit _ _ fun _ _ => hfR _ _)
            (evalSimMean_unit _ _ fun _ _ => hfS _ _ _)).trans (by linarith)
        · simp only [hmem, ↓reduceIte, add_zero]
          exact grindSimFrom_diff_le (O := spec.Oracle) .fs
            (fun n => (cv, spec.blkReal x w r t st ρ_acc n)) SQ.dist Accept hfail y 0 B ℓ
            (fun _ _ => hfR _ _) (fun _ _ => hfS _ _ _) herr
            fun suf n _ hsuf => by
              have hsub : fsStates (ℓ ++ suf) ⊆ Bad := by
                rw [fsStates_append]
                intro d hd
                rcases Finset.mem_union.mp hd with h1 | h2
                · exact Finset.mem_insert_of_mem h1
                · have hc := fsStates_sub_of_same_cv (cv := cv) (fun e he => by
                    rcases hsuf e he with ⟨m', hm'⟩
                    exact ⟨spec.blkReal x w r t st ρ_acc m', hm'⟩) h2
                  exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hc))
              exact hcont y (ℓ ++ suf) (spec.updGrind t st (some (0 + n, y)))
                (fun hc => hmem (hsub hc))
                ((Finset.card_le_card hsub).trans hBad_card)
      refine hpt.trans ?_
      rw [Draw.mean_add, Draw.mean_add, Draw.mean_const, Draw.mean_const]
      linarith [hbad_mean]

/-- Inductive multi-step comparison across steps `m, …, K j - 1` of stage `j` whenever
step `m` has fresh keys (or trivially when `m = K j` and `cv ∉ fsStates ℓ`). -/
private theorem runStageStepsReal_vs_sim
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (r : R) (j : Fin (s + 1)) (m : ℕ) (hm : m ≤ K j)
    (cv : Digest) (st : WireSt) (ρ_acc : Tape s K Out)
    (ℓ : Log spec.Oracle) {k : ℕ} (hcard : (fsStates ℓ).card ≤ k)
    (hfresh : (h : m < K j) → ∀ n,
      (⟨RealIdx.fs, (cv, spec.blkReal x w r ⟨j, ⟨m, h⟩⟩ st ρ_acc n)⟩ : Oracles.Key _) ∉ Log.keysOf ℓ)
    (hend : ¬ m < K j → cv ∉ fsStates ℓ)
    {fReal : Log spec.Oracle → Digest × WireSt × Tape s K Out → ℝ}
    {fSim : Tape s K Out → Log spec.Oracle → Digest × WireSt → ℝ}
    (hfR : ∀ ℓ' out, 0 ≤ fReal ℓ' out ∧ fReal ℓ' out ≤ 1)
    (hfS : ∀ ρ_after ℓ' cw, 0 ≤ fSim ρ_after ℓ' cw ∧ fSim ρ_after ℓ' cw ≤ 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hcont : ∀ (ρ_after : Tape s K Out) (ℓ' : Log spec.Oracle) (cv' : Digest) (wire' : WireSt),
      cv' ∉ fsStates ℓ' → (fsStates ℓ').card ≤ k + (K j - m) →
      |fReal ℓ' (cv', wire', ρ_after) - fSim ρ_after ℓ' (cv', wire')| ≤ err) :
    |evalMean (spec.runStageStepsReal x w r j m hm cv st ρ_acc) ℓ fReal -
      (spec.stageTailDraw j m hm ρ_acc).mean (fun ρ_after =>
        evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) j m hm cv st ρ_after) ℓ
          (fSim ρ_after))| ≤
      spec.stageStepErr j m hm k + err := by
  unfold runStageStepsReal stageTailDraw stageStepErr
  split_ifs with h
  · let t : StageTag s K := ⟨j, ⟨m, h⟩⟩
    -- Rewrite Sim side so `oneStep_vs_sim` sees `(stepKind t).outDraw.mean fun y => ...`:
    have hsim_rew :
        ((spec.stepKind t).outDraw.bind fun y =>
          spec.stageTailDraw j (m + 1) h (Function.update ρ_acc t y)).mean (fun ρ_after =>
            evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) j m hm cv st ρ_after) ℓ
              (fSim ρ_after)) =
        (spec.stepKind t).outDraw.mean (fun y =>
          match spec.stepKind t with
          | .squeeze =>
              evalSimMean (SimAlgo.patch (O := spec.Oracle) .fs (cv, spec.blkReal x w r t st ρ_acc 0) y) ℓ
                (fun ℓ₁ _ => (spec.stageTailDraw j (m + 1) h (Function.update ρ_acc t y)).mean fun ρ_after =>
                  evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) j (m + 1) h
                    (SQ.nextState y) (spec.updSqueeze t st y) ρ_after) ℓ₁ (fSim ρ_after))
          | .grind B Accept _ hfail _ _ _ =>
              evalSimMean (grindSimFrom (O := spec.Oracle) .fs
                  (fun n => (cv, spec.blkReal x w r t st ρ_acc n)) SQ.dist Accept hfail y 0 B) ℓ
                (fun ℓ₁ res => (spec.stageTailDraw j (m + 1) h (Function.update ρ_acc t y)).mean fun ρ_after =>
                  evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) j (m + 1) h
                    (SQ.nextState y) (spec.updGrind t st res) ρ_after) ℓ₁ (fSim ρ_after))) := by
      rw [Draw.mean_bind]
      refine (spec.stepKind t).outDraw.mean_congr fun y _ => ?_
      have hcomm_each : ∀ ρ_after ∈ (spec.stageTailDraw j (m + 1) h (Function.update ρ_acc t y)).support,
          evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) j m hm cv st ρ_after) ℓ (fSim ρ_after) =
          match spec.stepKind t with
          | .squeeze =>
              evalSimMean (SimAlgo.patch (O := spec.Oracle) .fs (cv, spec.blkReal x w r t st ρ_acc 0) y) ℓ
                (fun ℓ₁ _ => evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) j (m + 1) h
                  (SQ.nextState y) (spec.updSqueeze t st y) ρ_after) ℓ₁ (fSim ρ_after))
          | .grind B Accept _ hfail _ _ _ =>
              evalSimMean (grindSimFrom (O := spec.Oracle) .fs
                  (fun n => (cv, spec.blkReal x w r t st ρ_acc n)) SQ.dist Accept hfail y 0 B) ℓ
                (fun ℓ₁ res => evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) j (m + 1) h
                  (SQ.nextState y) (spec.updGrind t st res) ρ_after) ℓ₁ (fSim ρ_after)) := by
        intro ρ_after hρ
        have hpre := spec.mem_stageTailDraw_prefix j (m + 1) h (Function.update ρ_acc t y) ρ_after hρ
        have hρ_t : ρ_after t = y := by
          have := hpre t (Or.inr (Nat.lt_succ_self m))
          simpa [t] using this
        have hblk : ∀ n, spec.blkReal x w r t st ρ_after n = spec.blkReal x w r t st ρ_acc n := fun n => by
          refine spec.blkReal_causal x w r t st ρ_after ρ_acc n fun t' ht' => ?_
          have hlt : t'.1 ≠ j ∨ t'.2.val < m + 1 := by
            rcases ht' with h1 | ⟨_, h2⟩
            · left; intro heq; rw [heq] at h1; dsimp [t] at h1; omega
            · right; exact Nat.lt_succ_of_lt h2
          rw [hpre t' hlt]
          have hne : t' ≠ t := by intro heq; subst heq; rcases ht' with h1 | ⟨_, h2⟩ <;> omega
          exact Function.update_of_ne hne y ρ_acc
        conv_lhs => unfold runStageStepsSim
        simp only [h, ↓reduceDIte]
        dsimp only [t] at hρ_t hblk ⊢
        cases hk : spec.stepKind ⟨j, ⟨m, h⟩⟩ with
        | squeeze =>
            simp only [evalSimMean.bind_eq, hρ_t, hblk 0]
        | grind B Accept hpos hfail pNext hnn hp =>
            have hfn : (fun n => (cv, spec.blkReal x w r ⟨j, ⟨m, h⟩⟩ st ρ_after n)) =
                (fun n => (cv, spec.blkReal x w r ⟨j, ⟨m, h⟩⟩ st ρ_acc n)) :=
              funext fun n => by rw [hblk n]
            simp only [evalSimMean.bind_eq, hρ_t, hfn]
      rw [Draw.mean_congr _ hcomm_each]
      cases hk : spec.stepKind t <;> simp only [← draw_mean_evalSimMean_comm]
    dsimp only at hsim_rew ⊢
    rw [hsim_rew]
    -- Rewrite Real side's outer `match` to match `oneStep_vs_sim`:
    have hreal_rew :
        evalMean (match spec.stepKind t with
          | .squeeze => do
              let y ← PAlgo.call (O := spec.Oracle) .fs (cv, spec.blkReal x w r t st ρ_acc 0)
              spec.runStageStepsReal x w r j (m + 1) h (SQ.nextState y) (spec.updSqueeze t st y)
                (Function.update ρ_acc t y)
          | .grind B Accept _ _ _ _ _ => do
              let res ← grindRealFrom (O := spec.Oracle) .fs
                (fun n => (cv, spec.blkReal x w r t st ρ_acc n)) Accept 0 B
              let cv' := match res with | some (_, y) => SQ.nextState y | none => cv
              let ρ' := match res with | some (_, y) => Function.update ρ_acc t y | none => ρ_acc
              spec.runStageStepsReal x w r j (m + 1) h cv' (spec.updGrind t st res) ρ') ℓ fReal =
        match spec.stepKind t with
        | .squeeze =>
            evalMean (PAlgo.call (O := spec.Oracle) .fs (cv, spec.blkReal x w r t st ρ_acc 0)) ℓ
              (fun ℓ₁ y => evalMean (spec.runStageStepsReal x w r j (m + 1) h
                (SQ.nextState y) (spec.updSqueeze t st y) (Function.update ρ_acc t y)) ℓ₁ fReal)
        | .grind B Accept _ _ _ _ _ =>
            evalMean (grindRealFrom (O := spec.Oracle) .fs
                (fun n => (cv, spec.blkReal x w r t st ρ_acc n)) Accept 0 B) ℓ
              (fun ℓ₁ res =>
                let cv' := match res with | some (_, y) => SQ.nextState y | none => cv
                let ρ' := match res with | some (_, y) => Function.update ρ_acc t y | none => ρ_acc
                evalMean (spec.runStageStepsReal x w r j (m + 1) h cv' (spec.updGrind t st res) ρ') ℓ₁ fReal) := by
      cases spec.stepKind t <;> simp [evalMean.bind_eq]
    dsimp only [t] at hreal_rew
    rw [hreal_rew]
    have hstep := spec.oneStep_vs_sim x w r j m h cv st ρ_acc ℓ hcard (hfresh h)
      (fReal := fun ℓ₁ cwr => evalMean (spec.runStageStepsReal x w r j (m + 1) h cwr.1 cwr.2.1 cwr.2.2) ℓ₁ fReal)
      (fSim := fun y ℓ₁ wire₁ => (spec.stageTailDraw j (m + 1) h (Function.update ρ_acc ⟨j, ⟨m, h⟩⟩ y)).mean
        fun ρ_after => evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) j (m + 1) h
          (SQ.nextState y) wire₁ ρ_after) ℓ₁ (fSim ρ_after))
      (fun _ _ => evalMean_unit _ _ hfR)
      (fun y _ _ => draw_mean_unit _ fun ρ_after _ => evalSimMean_unit _ _ (hfS ρ_after))
      (add_nonneg (spec.stageStepErr_nonneg j (m + 1) h (k + 1)) herr)
      fun y ℓ₁ wire₁ hcv_not hcard₁ => by
        refine spec.runStageStepsReal_vs_sim x w r j (m + 1) h (SQ.nextState y) wire₁
          (Function.update ρ_acc ⟨j, ⟨m, h⟩⟩ y) ℓ₁ hcard₁
          (fun h' n hmem => hcv_not (mem_fsStates_of_mem_keys ℓ₁ hmem))
          (fun _ => hcv_not) hfR hfS herr
          fun ρ_after ℓ' cv' wire' hcv' hcard' => hcont ρ_after ℓ' cv' wire' hcv'
            (by omega)
    dsimp only at hstep
    linarith
  · rw [Draw.mean_pure]
    unfold runStageStepsSim
    simp only [h, ↓reduceDIte, Pure.pure, evalMean, evalSimMean, zero_add]
    have hsub : K j - m = 0 := by omega
    simpa [hsub] using hcont ρ_acc ℓ cv st (hend h) (by omega)
termination_by K j - m

private theorem evalMean_abs_le_mean_abs {O : Oracles} {α : Type}
    (p : PAlgo O α) (ℓ : Log O) (f : Log O → α → ℝ) :
    |evalMean p ℓ f| ≤ evalMean p ℓ (fun ℓ' a => |f ℓ' a|) := by
  simpa only [evalSimMean.ofPAlgo_eq] using evalSimMean.abs_le_mean_abs (SimAlgo.ofPAlgo p) ℓ f

private theorem mem_leafKeys_idx {O : Oracles} {Dig Val : Type}
    {H : DigestHash O Dig} (T : TreeSpec H Val) {d : ℕ} (W : BitPath d → Val)
    {e : Entry O} (h : Log.entryKey e ∈ leafKeys T W) : e.idx = T.leafIdx := by
  rcases e with ⟨idx, inp, out⟩
  rcases Finset.mem_image.mp h with ⟨_, _, hp⟩
  exact (congrArg Sigma.fst hp).symm

private theorem isNodeEntry_idx {O : Oracles} {Dig Val : Type}
    {H : DigestHash O Dig} (T : TreeSpec H Val)
    {e : Entry O} (h : IsNodeEntry T e) : e.idx = T.nodeIdx := by
  rcases e with ⟨idx, inp, out⟩
  rcases h with ⟨_, _, hn⟩
  exact congrArg Sigma.fst hn

private theorem mem_keysOf_append_iff {O : Oracles} {ℓ₁ ℓ₂ : Log O} {k : Oracles.Key O} :
    k ∈ Log.keysOf (ℓ₁ ++ ℓ₂) ↔ k ∈ Log.keysOf ℓ₁ ∨ ∃ e ∈ ℓ₂, Log.entryKey e = k := by
  rw [Log.keysOf_append, Finset.mem_union]
  refine or_congr Iff.rfl ?_
  simp [Log.keysOf, List.mem_toFinset, List.mem_map]

private theorem entryKey_eq_idx {O : Oracles} {e : Entry O} {k : Oracles.Key O}
    (h : Log.entryKey e = k) : e.idx = k.1 := by
  rcases e with ⟨idx, inp, out⟩
  exact congrArg Sigma.fst h

/-- Multi-stage induction across stages `j, …, s` whenever `cv ∉ fsStates ℓ`. -/
private theorem runStagesReal_vs_chain
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (r : R) (trDummy : Tr) (j : ℕ) (hj : j ≤ s + 1)
    (cv : Digest) (st : WireSt) (opens : FullOpens Digest depth) (ρ_acc : Tape s K Out)
    (ℓ : Log spec.Oracle) {k : ℕ} (hcard : (fsStates ℓ).card ≤ k) (hcv : cv ∉ fsStates ℓ)
    {f : Log spec.Oracle → WireSt × ProofOpens Digest depth → Tape s K Out → ℝ}
    (hf : ∀ ℓ' wp ρ_full, 0 ≤ f ℓ' wp ρ_full ∧ f ℓ' wp ρ_full ≤ 1) :
    |evalMean (spec.runStagesReal x w r j hj cv st opens ρ_acc) ℓ
        (fun ℓ' out => f ℓ' (out.2.1, spec.restrictAllOpens x out.2.2.2 out.2.2.1) out.2.2.2) -
      (spec.stagesTailDraw j hj ρ_acc).mean (fun ρ_full =>
        evalSimMean ((spec.stagesMerkleChain x w r trDummy ρ_full (spec.blkReal x w r) j hj).toReal
            (cv, st, spec.restrictAllOpens x ρ_full opens)) ℓ
          (fun ℓ' cst => f ℓ' (cst.2.1, cst.2.2) ρ_full))| ≤
      spec.stagesStepErr j hj k := by
  unfold runStagesReal stagesTailDraw stagesStepErr
  split_ifs with h
  · let jf : Fin (s + 1) := ⟨j, h⟩
    let T := chainedStageTree Digest depth Payload Block SQ jf
    have hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key spec.Oracle) ≠
        ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩ := by intro _ _ _ hc; cases hc
    -- Pull `commitTree T` to the outside of `stagesTailDraw` on the Sim side via causality:
    have hsim_pull :
        ((spec.stageTailDraw jf 0 (Nat.zero_le _) ρ_acc).bind fun ρ₁ =>
          spec.stagesTailDraw (j + 1) h ρ₁).mean (fun ρ_full =>
            evalSimMean ((spec.stagesMerkleChain x w r trDummy ρ_full (spec.blkReal x w r) j hj).toReal
                (cv, st, spec.restrictAllOpens x ρ_full opens)) ℓ
              (fun ℓ' cst => f ℓ' (cst.2.1, cst.2.2) ρ_full)) =
        evalMean (commitTree T (depth jf) (fun p => (p, spec.leaf x w ρ_acc jf p r))) ℓ
          fun ℓ₁ res =>
            (spec.stageTailDraw jf 0 (Nat.zero_le _) ρ_acc).mean fun ρ₁ =>
              evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) jf 0 (Nat.zero_le _)
                  cv (spec.recordRoot jf st res.1) ρ₁) ℓ₁
                fun ℓ₂ cw₂ =>
                  (spec.stagesTailDraw (j + 1) h ρ₁).mean fun ρ_full =>
                    evalSimMean ((spec.stagesMerkleChain x w r trDummy ρ_full (spec.blkReal x w r) (j + 1) h).toReal
                        (cw₂.1, cw₂.2, spec.restrictAllOpens x ρ_full (updateFin opens jf (some res.2)))) ℓ₂
                      (fun ℓ' cst => f ℓ' (cst.2.1, cst.2.2) ρ_full) := by
      rw [Draw.mean_bind]
      have hinner : ∀ ρ₁ ∈ (spec.stageTailDraw jf 0 (Nat.zero_le _) ρ_acc).support,
          (spec.stagesTailDraw (j + 1) h ρ₁).mean (fun ρ_full =>
            evalSimMean ((spec.stagesMerkleChain x w r trDummy ρ_full (spec.blkReal x w r) j hj).toReal
                (cv, st, spec.restrictAllOpens x ρ_full opens)) ℓ
              (fun ℓ' cst => f ℓ' (cst.2.1, cst.2.2) ρ_full)) =
          evalMean (commitTree T (depth jf) (fun p => (p, spec.leaf x w ρ_acc jf p r))) ℓ
            fun ℓ₁ res =>
              evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) jf 0 (Nat.zero_le _)
                  cv (spec.recordRoot jf st res.1) ρ₁) ℓ₁
                fun ℓ₂ cw₂ =>
                  (spec.stagesTailDraw (j + 1) h ρ₁).mean fun ρ_full =>
                    evalSimMean ((spec.stagesMerkleChain x w r trDummy ρ_full (spec.blkReal x w r) (j + 1) h).toReal
                        (cw₂.1, cw₂.2, spec.restrictAllOpens x ρ_full (updateFin opens jf (some res.2)))) ℓ₂
                      (fun ℓ' cst => f ℓ' (cst.2.1, cst.2.2) ρ_full) := by
        intro ρ₁ hρ₁
        have hpre₁ := spec.mem_stageTailDraw_prefix jf 0 (Nat.zero_le _) ρ_acc ρ₁ hρ₁
        have hcongr_full : ∀ ρ_full ∈ (spec.stagesTailDraw (j + 1) h ρ₁).support,
            evalSimMean ((spec.stagesMerkleChain x w r trDummy ρ_full (spec.blkReal x w r) j hj).toReal
                (cv, st, spec.restrictAllOpens x ρ_full opens)) ℓ
              (fun ℓ' cst => f ℓ' (cst.2.1, cst.2.2) ρ_full) =
            evalMean (commitTree T (depth jf) (fun p => (p, spec.leaf x w ρ_acc jf p r))) ℓ
              fun ℓ₁ res =>
                evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) jf 0 (Nat.zero_le _)
                    cv (spec.recordRoot jf st res.1) ρ₁) ℓ₁
                  fun ℓ₂ cw₂ =>
                    evalSimMean ((spec.stagesMerkleChain x w r trDummy ρ_full (spec.blkReal x w r) (j + 1) h).toReal
                        (cw₂.1, cw₂.2, spec.restrictAllOpens x ρ_full (updateFin opens jf (some res.2)))) ℓ₂
                      (fun ℓ' cst => f ℓ' (cst.2.1, cst.2.2) ρ_full) := by
          intro ρ_full hρf
          have hpre_f := spec.mem_stagesTailDraw_prefix (j + 1) h ρ₁ ρ_full hρf
          have hprev_eq : ∀ (i : Fin (s + 1)), i.val < jf.val → ∀ k', ρ_full ⟨i, k'⟩ = ρ_acc ⟨i, k'⟩ := by
            intro i hi k'
            have hi' : (⟨i, k'⟩ : StageTag s K).1.val < j + 1 := by dsimp [jf] at hi ⊢; omega
            have hne' : (⟨i, k'⟩ : StageTag s K).1 ≠ jf := by
              intro heq; dsimp at heq; subst heq; exact lt_irrefl _ hi
            rw [hpre_f ⟨i, k'⟩ hi', hpre₁ ⟨i, k'⟩ (Or.inl hne')]
          have hL := spec.leaf_causal x w ρ_full ρ_acc jf hprev_eq
          have hword : (fun p => (p, spec.leaf x w ρ_full jf p r)) =
              (fun p => (p, spec.leaf x w ρ_acc jf p r)) := by
            funext p; rw [hL]
          conv_lhs => unfold stagesMerkleChain
          simp only [h, ↓reduceDIte, MerkleChain.toReal, evalSimMean.bind_eq, evalSimMean.ofPAlgo_eq,
            Pure.pure, evalSimMean]
          change evalMean (commitTree T (depth jf) (fun p => (p, spec.leaf x w ρ_full jf p r))) ℓ _ = _
          rw [hword]
          refine evalMean.congr _ ℓ fun ℓ₁ res => ?_
          rw [spec.runStageStepsSim_congr_blk _ _ jf 0 (Nat.zero_le _) cv _ ρ_full ρ₁
            (fun k' _ => hpre_f ⟨jf, k'⟩ (by dsimp [jf]; omega))
            (fun k' _ wire n => spec.blkReal_causal x w r ⟨jf, k'⟩ wire ρ_full ρ₁ n fun t' ht' =>
              hpre_f t' (by rcases ht' with h1 | ⟨h1, _⟩ <;> dsimp [jf] at h1 <;> omega))]
          refine evalSimMean.congr _ ℓ₁ fun ℓ₂ cw₂ => ?_
          rw [spec.restrictAllOpens_updateFin x ρ_full opens jf res.2]
        rw [Draw.mean_congr _ hcongr_full, draw_mean_evalMean_comm]
        exact evalMean.congr _ ℓ fun ℓ₁ res => draw_mean_evalSimMean_comm _ _ _ _
      rw [Draw.mean_congr _ hinner, draw_mean_evalMean_comm]
    dsimp only at hsim_pull ⊢
    rw [hsim_pull]
    simp only [evalMean.bind_eq]
    rw [← evalMean.sub]
    refine (evalMean_abs_le_mean_abs _ _ _).trans ?_
    refine ((commitTree_everyLeaf_shape T hsep (depth jf) _ ℓ).evalMean_mono
      fun ℓ₁ res ⟨suf₁, hℓ₁, hsh₁, _⟩ => ?_).trans (evalMean.const _ _ _).le
    subst hℓ₁
    have hno_fs : ∀ e ∈ suf₁, e.idx ≠ .fs := by
      intro e he hfs
      rcases hsh₁ e he with hL | hn
      · have h1 := mem_leafKeys_idx T _ hL
        rw [hfs] at h1; cases h1
      · have h1 := isNodeEntry_idx T hn
        rw [hfs] at h1; cases h1
    have hfs₁ : fsStates (ℓ ++ suf₁) = fsStates ℓ := by
      rw [fsStates_append, fsStates_eq_of_no_fs hno_fs, Finset.union_empty]
    have hcard₁ : (fsStates (ℓ ++ suf₁)).card ≤ k := by rw [hfs₁]; exact hcard
    have hcv₁ : cv ∉ fsStates (ℓ ++ suf₁) := by rw [hfs₁]; exact hcv
    refine spec.runStageStepsReal_vs_sim x w r jf 0 (Nat.zero_le _) cv
      (spec.recordRoot jf st res.1) ρ_acc (ℓ ++ suf₁) hcard₁
      (fun h0 n hmem => hcv₁ (mem_fsStates_of_mem_keys _ hmem))
      (fun _ => hcv₁)
      (fun _ _ => evalMean_unit _ _ fun _ _ => hf _ _ _)
      (fun _ _ _ => draw_mean_unit _ fun _ _ => evalSimMean_unit _ _ fun _ _ => hf _ _ _)
      (spec.stagesStepErr_nonneg (j + 1) h (k + K jf))
      fun ρ₂ ℓ₂ cv₂ wire₂ hcv₂ hcard₂ => by
        simpa [Nat.sub_zero] using spec.runStagesReal_vs_chain x w r trDummy (j + 1) h cv₂ wire₂
          (updateFin opens jf (some res.2)) ρ₂ ℓ₂ (by simpa using hcard₂) hcv₂ hf
  · rw [Draw.mean_pure]
    unfold stagesMerkleChain
    simp only [h, ↓reduceDIte, MerkleChain.toReal, Pure.pure, evalMean, evalSimMean, sub_self, abs_zero]
    exact le_rfl
termination_by (s + 1) - j

/-- **Pointwise Hop `prove` → `stagesMerkleChain.toReal`:**
when Stage 0's root `res₀.1 ∉ fsRootSet extractRoot ℓ₀`, step `(0, 0)` has 100% fresh `.fs` keys,
so `runStageStepsReal` + `runStagesReal` transitions to `tapeDraw` + `stagesMerkleChain.toReal`
within `stagesStepErr 0 _ (fsStates ℓ₀).card`! -/
private theorem prove_vs_game1_pointwise
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (trDummy : Tr) (r : R) (ℓ₀ : Log spec.Oracle)
    (D : Proof Digest depth Tr WireSt → PAlgo spec.Oracle Bool) :
    let j₀ : Fin (s + 1) := ⟨0, Nat.zero_lt_succ s⟩
    let T₀ := chainedStageTree Digest depth Payload Block SQ j₀
    let W₀ : BitPath (depth j₀) → BitPath (depth j₀) × Payload j₀ :=
      fun p => (p, spec.leaf x w spec.defaultTape j₀ p r)
    let pReal : ℝ :=
      evalMean (commitTree T₀ (depth j₀) W₀) ℓ₀ fun ℓ₁ res₀ =>
        evalMean (spec.runStageStepsReal x w r j₀ 0 (Nat.zero_le _) spec.s₀
            (spec.recordRoot j₀ (spec.initWire x) res₀.1) spec.defaultTape) ℓ₁ fun ℓ₂ sr =>
          evalMean (spec.runStagesReal x w r 1 (Nat.succ_le_of_lt (Nat.zero_lt_succ s))
              sr.1 sr.2.1 (updateFin (fun _ => none) j₀ (some res₀.2)) sr.2.2) ℓ₂ fun ℓ₃ out =>
            evalProb (D (spec.trOf x w out.2.2.2 r, out.2.1,
              spec.restrictAllOpens x out.2.2.2 out.2.2.1)) ℓ₃ (fun _ b => b = true)
    let pGame1 : ℝ :=
      spec.tapeDraw.mean fun ρ =>
        evalSimProb ((spec.stagesMerkleChain x w r trDummy ρ (spec.blkReal x w r) 0 (Nat.zero_le _)).toReal
            (spec.s₀, spec.initWire x, fun _ _ => none) >>= fun cst =>
          SimAlgo.ofPAlgo (D (spec.trOf x w ρ r, cst.2.1, cst.2.2)))
          ℓ₀ (fun _ b => b = true)
    |pReal - pGame1| ≤
      evalProb (commitTree T₀ (depth j₀) W₀) ℓ₀ (fun _ res₀ => res₀.1 ∈ fsRootSet spec.extractRoot ℓ₀) +
      spec.stagesStepErr 0 (Nat.zero_le _) (fsStates ℓ₀).card := by
  intro j₀ T₀ W₀ pReal pGame1
  have hsep₀ : ∀ v hL hR, (⟨T₀.leafIdx, T₀.encodeLeaf v⟩ : Oracles.Key spec.Oracle) ≠
      ⟨T₀.nodeIdx, T₀.encodeNode (hL, hR)⟩ := by intro _ _ _ hc; cases hc
  let f₀ : Log spec.Oracle → WireSt × ProofOpens Digest depth → Tape s K Out → ℝ :=
    fun ℓ₃ pair ρ_full =>
      evalProb (D (spec.trOf x w ρ_full r, pair.1, pair.2)) ℓ₃ (fun _ b => b = true)
  have hf₀ : ∀ ℓ₃ pair ρ_full, 0 ≤ f₀ ℓ₃ pair ρ_full ∧ f₀ ℓ₃ pair ρ_full ≤ 1 :=
    fun _ _ _ => ⟨evalProb_nonneg _ _ _, evalProb_le_one _ _ _⟩
  -- Pull `commitTree T₀` outside `tapeDraw` in `pGame1`:
  have hG1 : pGame1 = evalMean (commitTree T₀ (depth j₀) W₀) ℓ₀ fun ℓ₁ res₀ =>
      (spec.stageTailDraw j₀ 0 (Nat.zero_le _) spec.defaultTape).mean fun ρ₁ =>
        evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) j₀ 0 (Nat.zero_le _)
            spec.s₀ (spec.recordRoot j₀ (spec.initWire x) res₀.1) ρ₁) ℓ₁ fun ℓ₂ cw₂ =>
          (spec.stagesTailDraw 1 (Nat.succ_le_of_lt (Nat.zero_lt_succ s)) ρ₁).mean fun ρ_full =>
            evalSimMean ((spec.stagesMerkleChain x w r trDummy ρ_full (spec.blkReal x w r) 1
                (Nat.succ_le_of_lt (Nat.zero_lt_succ s))).toReal
              (cw₂.1, cw₂.2, spec.restrictAllOpens x ρ_full (updateFin (fun _ => none) j₀ (some res₀.2)))) ℓ₂
              (fun ℓ₃ cst => f₀ ℓ₃ (cst.2.1, cst.2.2) ρ_full) := by
    dsimp only [pGame1, tapeDraw]
    conv_lhs => unfold stagesTailDraw
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Draw.mean_bind]
    have hinner : ∀ ρ₁ ∈ (spec.stageTailDraw j₀ 0 (Nat.zero_le _) spec.defaultTape).support,
        (spec.stagesTailDraw 1 (Nat.succ_le_of_lt (Nat.zero_lt_succ s)) ρ₁).mean (fun ρ =>
          evalSimProb ((spec.stagesMerkleChain x w r trDummy ρ (spec.blkReal x w r) 0 (Nat.zero_le _)).toReal
              (spec.s₀, spec.initWire x, fun _ _ => none) >>= fun cst =>
            SimAlgo.ofPAlgo (D (spec.trOf x w ρ r, cst.2.1, cst.2.2)))
            ℓ₀ (fun _ b => b = true)) =
        evalMean (commitTree T₀ (depth j₀) W₀) ℓ₀ fun ℓ₁ res₀ =>
          evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) j₀ 0 (Nat.zero_le _)
              spec.s₀ (spec.recordRoot j₀ (spec.initWire x) res₀.1) ρ₁) ℓ₁ fun ℓ₂ cw₂ =>
            (spec.stagesTailDraw 1 (Nat.succ_le_of_lt (Nat.zero_lt_succ s)) ρ₁).mean fun ρ_full =>
              evalSimMean ((spec.stagesMerkleChain x w r trDummy ρ_full (spec.blkReal x w r) 1
                  (Nat.succ_le_of_lt (Nat.zero_lt_succ s))).toReal
                (cw₂.1, cw₂.2, spec.restrictAllOpens x ρ_full (updateFin (fun _ => none) j₀ (some res₀.2)))) ℓ₂
                (fun ℓ₃ cst => f₀ ℓ₃ (cst.2.1, cst.2.2) ρ_full) := by
      intro ρ₁ hρ₁
      have hcongr_f : ∀ ρ ∈ (spec.stagesTailDraw 1 (Nat.succ_le_of_lt (Nat.zero_lt_succ s)) ρ₁).support,
          evalSimProb ((spec.stagesMerkleChain x w r trDummy ρ (spec.blkReal x w r) 0 (Nat.zero_le _)).toReal
              (spec.s₀, spec.initWire x, fun _ _ => none) >>= fun cst =>
            SimAlgo.ofPAlgo (D (spec.trOf x w ρ r, cst.2.1, cst.2.2)))
            ℓ₀ (fun _ b => b = true) =
          evalMean (commitTree T₀ (depth j₀) W₀) ℓ₀ fun ℓ₁ res₀ =>
            evalSimMean (spec.runStageStepsSim (spec.blkReal x w r) j₀ 0 (Nat.zero_le _)
                spec.s₀ (spec.recordRoot j₀ (spec.initWire x) res₀.1) ρ₁) ℓ₁ fun ℓ₂ cw₂ =>
              evalSimMean ((spec.stagesMerkleChain x w r trDummy ρ (spec.blkReal x w r) 1
                  (Nat.succ_le_of_lt (Nat.zero_lt_succ s))).toReal
                (cw₂.1, cw₂.2, spec.restrictAllOpens x ρ (updateFin (fun _ => none) j₀ (some res₀.2)))) ℓ₂
                (fun ℓ₃ cst => f₀ ℓ₃ (cst.2.1, cst.2.2) ρ) := by
        intro ρ hρ
        have hpre_f := spec.mem_stagesTailDraw_prefix 1 (Nat.succ_le_of_lt (Nat.zero_lt_succ s)) ρ₁ ρ hρ
        have hL0 := spec.leaf_causal x w ρ spec.defaultTape j₀ (fun i hi => by dsimp [j₀] at hi; omega)
        have hword0 : (fun p => (p, spec.leaf x w ρ j₀ p r)) = W₀ := by
          funext p; dsimp only [W₀]; rw [hL0]
        conv_lhs => unfold stagesMerkleChain
        simp only [Nat.zero_lt_succ, ↓reduceDIte, MerkleChain.toReal, evalSimProb_bind,
          evalSimMean.bind_eq, evalSimMean.ofPAlgo_eq, Pure.pure, evalSimMean]
        change evalMean (commitTree T₀ (depth j₀) (fun p => (p, spec.leaf x w ρ j₀ p r))) ℓ₀ _ = _
        rw [hword0]
        refine evalMean.congr _ ℓ₀ fun ℓ₁ res₀ => ?_
        rw [spec.runStageStepsSim_congr_blk _ _ j₀ 0 (Nat.zero_le _) spec.s₀ _ ρ ρ₁
          (fun k' _ => hpre_f ⟨j₀, k'⟩ (by dsimp [j₀]; omega))
          (fun k' _ wire n => spec.blkReal_causal x w r ⟨j₀, k'⟩ wire ρ ρ₁ n fun t' ht' =>
            hpre_f t' (by rcases ht' with h1 | ⟨h1, _⟩ <;> dsimp [j₀] at h1 <;> omega))]
        refine evalSimMean.congr _ ℓ₁ fun ℓ₂ cw₂ => ?_
        have hnone : spec.restrictAllOpens x ρ (fun _ => none) = (fun _ _ => none) := rfl
        rw [spec.restrictAllOpens_updateFin x ρ (fun _ => none) j₀ res₀.2, hnone]
        exact evalSimMean.congr _ ℓ₂ fun ℓ₃ cst => evalSimProb_ofPAlgo _ _ _
      rw [Draw.mean_congr _ hcongr_f, draw_mean_evalMean_comm]
      exact evalMean.congr _ ℓ₀ fun ℓ₁ res₀ => draw_mean_evalSimMean_comm _ _ _ _
    rw [Draw.mean_congr _ hinner, draw_mean_evalMean_comm]
  rw [hG1]
  dsimp only [pReal]
  rw [← evalMean.sub, ← evalMean.const (commitTree T₀ (depth j₀) W₀) ℓ₀
    (spec.stagesStepErr 0 (Nat.zero_le _) (fsStates ℓ₀).card)]
  conv_rhs => unfold evalProb
  rw [← evalMean.add]
  refine (evalMean_abs_le_mean_abs _ _ _).trans ?_
  refine (commitTree_everyLeaf_shape T₀ hsep₀ (depth j₀) W₀ ℓ₀).evalMean_mono
    fun ℓ₁ res₀ ⟨suf₀, hℓ₁, hsh₀, _⟩ => ?_
  subst hℓ₁
  have hserr_nn := spec.stagesStepErr_nonneg 0 (Nat.zero_le _) (fsStates ℓ₀).card
  by_cases hhit : res₀.1 ∈ fsRootSet spec.extractRoot ℓ₀
  · simp only [hhit, ↓reduceIte]
    refine (abs_sub_le_one_of_unit ?_ ?_).trans (by linarith)
    · exact evalMean_unit _ _ fun _ _ => evalMean_unit _ _ fun _ _ =>
        ⟨evalProb_nonneg _ _ _, evalProb_le_one _ _ _⟩
    · exact draw_mean_unit _ fun _ _ => evalSimMean_unit _ _ fun _ _ =>
        draw_mean_unit _ fun ρ_full _ => evalSimMean_unit _ _ fun ℓ₃ cst =>
          hf₀ ℓ₃ (cst.2.1, cst.2.2) ρ_full
  · simp only [hhit, ↓reduceIte, zero_add]
    have hno_fs : ∀ e ∈ suf₀, e.idx ≠ .fs := by
      intro e he hfs
      rcases hsh₀ e he with hL | hn
      · have h1 := mem_leafKeys_idx T₀ W₀ hL
        rw [hfs] at h1; cases h1
      · have h1 := isNodeEntry_idx T₀ hn
        rw [hfs] at h1; cases h1
    have hfs₁ : fsStates (ℓ₀ ++ suf₀) = fsStates ℓ₀ := by
      rw [fsStates_append, fsStates_eq_of_no_fs hno_fs, Finset.union_empty]
    have hfresh0 : ∀ (h : 0 < K j₀) (n : ℕ),
        (⟨RealIdx.fs, (spec.s₀, spec.blkReal x w r ⟨j₀, ⟨0, h⟩⟩
          (spec.recordRoot j₀ (spec.initWire x) res₀.1) spec.defaultTape n)⟩ : Oracles.Key spec.Oracle) ∉
          Log.keysOf (ℓ₀ ++ suf₀) := by
      intro h n hmem
      rcases mem_keysOf_append_iff.mp hmem with hm0 | ⟨e, he, hke⟩
      · have hex : spec.extractRoot (spec.blkReal x w r ⟨j₀, ⟨0, h⟩⟩
            (spec.recordRoot j₀ (spec.initWire x) res₀.1) spec.defaultTape n) = some res₀.1 :=
          spec.extractRoot_step0 x w r res₀.1 spec.defaultTape n
        exact hhit (mem_fsRootSet_of_mem_keys spec.extractRoot ℓ₀ hex hm0)
      · exact hno_fs e he (entryKey_eq_idx hke)
    have herr_eq : spec.stagesStepErr 0 (Nat.zero_le _) (fsStates ℓ₀).card =
        spec.stageStepErr j₀ 0 (Nat.zero_le _) (fsStates ℓ₀).card +
        spec.stagesStepErr 1 (Nat.succ_le_of_lt (Nat.zero_lt_succ s)) ((fsStates ℓ₀).card + K j₀) := by
      conv_lhs => unfold stagesStepErr
      simp [j₀]
    rw [herr_eq]
    exact spec.runStageStepsReal_vs_sim x w r j₀ 0 (Nat.zero_le _) spec.s₀
      (spec.recordRoot j₀ (spec.initWire x) res₀.1) spec.defaultTape (ℓ₀ ++ suf₀)
      (by rw [hfs₁])
      hfresh0
      (fun hnot => absurd spec.hK0 hnot)
      (fun _ _ => evalMean_unit _ _ fun _ _ => ⟨evalProb_nonneg _ _ _, evalProb_le_one _ _ _⟩)
      (fun _ _ _ => draw_mean_unit _ fun ρ_full _ => evalSimMean_unit _ _ fun ℓ₃ cst =>
        hf₀ ℓ₃ (cst.2.1, cst.2.2) ρ_full)
      (spec.stagesStepErr_nonneg 1 (Nat.succ_le_of_lt (Nat.zero_lt_succ s)) ((fsStates ℓ₀).card + K j₀))
      fun ρ₂ ℓ₂ cv₂ wire₂ hcv₂ hcard₂ => by
        simpa [Nat.sub_zero] using spec.runStagesReal_vs_chain x w r trDummy 1
          (Nat.succ_le_of_lt (Nat.zero_lt_succ s)) cv₂ wire₂
          (updateFin (fun _ => none) j₀ (some res₀.2)) ρ₂ ℓ₂ (by simpa using hcard₂) hcv₂ (f := f₀) hf₀

/-! ## 7. Single-Leaf-Oracle `1 / |F|` Leaf-Guessing Lemmas Across All Stages -/

private theorem stagesMerkleChain_allUnopenedKeys_mem
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (r : R) (tr : Tr) (ρ : Tape s K Out) (blkOf)
    (j : ℕ) (hj : j ≤ s + 1)
    {i₀ : Fin (s + 1)} {vp : BitPath (depth i₀) × Payload i₀}
    (hmem : (⟨RealIdx.base BinaryIdx.leaf, ⟨i₀, vp⟩⟩ : Oracles.Key spec.Oracle) ∈
      (spec.stagesMerkleChain x w r tr ρ blkOf j hj).allUnopenedKeys) :
    j ≤ i₀.val ∧ ¬ spec.S_open x ρ i₀ vp.1 ∧
      spec.leaf x w ρ i₀ vp.1 r = vp.2 := by
  unfold stagesMerkleChain at hmem
  split_ifs at hmem with h
  · simp only [MerkleChain.allUnopenedKeys, Finset.mem_union] at hmem
    rcases hmem with hhead | htail
    · simp only [unopenedLeafKeys, chainedStageTree, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hhead
      rcases hhead with ⟨p, hnotS, hi, hvp_heq⟩
      subst hi
      have hvp : (p, spec.leaf x w ρ ⟨j, h⟩ p r) = vp :=
        eq_of_heq hvp_heq
      rcases Prod.mk.inj hvp with ⟨rfl, hval⟩
      exact ⟨le_rfl, hnotS, hval⟩
    · rcases spec.stagesMerkleChain_allUnopenedKeys_mem x w r tr ρ blkOf (j + 1) h htail
        with ⟨hi, hnotS, hval⟩
      exact ⟨by omega, hnotS, hval⟩
  · simp [MerkleChain.allUnopenedKeys] at hmem
termination_by (s + 1) - j

omit [Fintype Digest] [Nonempty Digest] in
private theorem allUnopenedKeys_sub_allLeafKeys {O : Oracles} {H : DigestHash O Digest}
    {St FinSt : Type} (ch : MerkleChain H St FinSt) :
    ch.allUnopenedKeys ⊆ ch.allLeafKeys := by
  induction ch with
  | nil => exact Finset.Subset.refl _
  | cons T' _ S' W' _ _ _ ihs =>
      exact Finset.union_subset_union (unopenedLeafKeys_subset_leafKeys T' S' W') ihs

private theorem stagesMerkleChain_leafHitCount_coset_mean_le
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    {x : X} {w : W x} (hRel : spec.Rel x w) {ρ : Tape s K Out}
    (tr : Tr) (hGood : spec.GoodRun x tr ρ) (j : ℕ) (hj : j ≤ s + 1) (ℓ : Log spec.Oracle) :
    let c := spec.center x w ρ tr
    let V := spec.V x tr ρ
    (uniformCoset c V).mean (fun r =>
      (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).leafHitCount ℓ) ≤
      (stageLeafCount (fun i => decide (j ≤ i.val)) ℓ : ℝ) * (1 / (Fintype.card F : ℝ)) := by
  intro c V
  have heq_all : (uniformCoset c V).mean (fun r =>
        (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).leafHitCount ℓ) =
      (uniformCoset c V).mean (fun r =>
        hitCount (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).allUnopenedKeys ℓ) := by
    refine (uniformCoset c V).mean_congr fun r hr => ?_
    rcases mem_uniformCoset_support hr with ⟨v, hv, rfl⟩
    have htr_r : spec.trOf x w ρ (c + v) = tr := spec.trOf_coset x w hRel ρ tr hGood v hv
    exact MerkleChain.leafHitCount_eq_hitCount_allUnopened _
      (spec.stagesMerkleChain_valid hRel htr_r hGood j hj) ℓ
  rw [heq_all]
  let wKey : Oracles.Key spec.Oracle → ℝ := fun k =>
    match k with
    | ⟨.base .leaf, ⟨i, _⟩⟩ => if decide (j ≤ i.val) then 1 / (Fintype.card F : ℝ) else 0
    | _ => 0
  refine (draw_mean_hitCount_key_le (uniformCoset c V)
    (fun r => (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).allUnopenedKeys)
    wKey (fun k => ?_) ℓ).trans ?_
  · rcases k with ⟨idx, inp⟩
    cases idx with
    | base b =>
        cases b with
        | leaf =>
            rcases inp with ⟨i₀, p₀, guess⟩
            dsimp only [wKey]
            by_cases hji : j ≤ i₀.val
            · simp only [decide_eq_true hji, ↓reduceIte]
              by_cases hS : spec.S_open x ρ i₀ p₀
              · have h0 : (uniformCoset c V).prob (fun r =>
                    (⟨RealIdx.base BinaryIdx.leaf, ⟨i₀, (p₀, guess)⟩⟩ : Oracles.Key spec.Oracle) ∈
                      (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).allUnopenedKeys) = 0 := by
                  unfold Draw.prob
                  refine ((uniformCoset c V).mean_congr fun r _ => ?_).trans ((uniformCoset c V).mean_const 0)
                  have hnot : (⟨RealIdx.base BinaryIdx.leaf, ⟨i₀, (p₀, guess)⟩⟩ : Oracles.Key spec.Oracle) ∉
                      (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).allUnopenedKeys :=
                    fun hm => (spec.stagesMerkleChain_allUnopenedKeys_mem x w r tr ρ (spec.blkSim x tr) j hj hm).2.1 hS
                  simp [hnot]
                rw [h0]; positivity
              · refine le_trans ?_ (spec.unopened_leaf_guess x w hRel ρ tr hGood i₀ p₀ hS guess)
                unfold Draw.prob
                refine (uniformCoset c V).mean_mono fun r _ => ?_
                by_cases hm : (⟨RealIdx.base BinaryIdx.leaf, ⟨i₀, (p₀, guess)⟩⟩ : Oracles.Key spec.Oracle) ∈
                    (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).allUnopenedKeys
                · have hval := (spec.stagesMerkleChain_allUnopenedKeys_mem x w r tr ρ (spec.blkSim x tr) j hj hm).2.2
                  simp [hm, hval]
                · simp only [hm, ↓reduceIte]; split_ifs <;> norm_num
            · simp only [decide_eq_false hji, Bool.false_eq_true, ↓reduceIte]
              unfold Draw.prob
              refine ((uniformCoset c V).mean_congr fun r _ => ?_).trans_le ((uniformCoset c V).mean_const 0).le
              have hnot : (⟨RealIdx.base BinaryIdx.leaf, ⟨i₀, (p₀, guess)⟩⟩ : Oracles.Key spec.Oracle) ∉
                  (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).allUnopenedKeys :=
                fun hm => hji (spec.stagesMerkleChain_allUnopenedKeys_mem x w r tr ρ (spec.blkSim x tr) j hj hm).1
              simp [hnot]
        | node =>
            dsimp only [wKey]; unfold Draw.prob
            refine ((uniformCoset c V).mean_congr fun r _ => ?_).trans_le ((uniformCoset c V).mean_const 0).le
            have hnot : (⟨RealIdx.base BinaryIdx.node, inp⟩ : Oracles.Key spec.Oracle) ∉
                (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).allUnopenedKeys := by
              intro hm
              have hsub := allUnopenedKeys_sub_allLeafKeys
                (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj)
              rcases spec.stagesMerkleChain_allLeafKeys_stage x w r tr ρ (spec.blkSim x tr) j hj (hsub hm)
                with ⟨_, _, _, hke⟩
              cases congrArg Sigma.fst hke
            simp [hnot]
    | fs =>
        dsimp only [wKey]; unfold Draw.prob
        refine ((uniformCoset c V).mean_congr fun r _ => ?_).trans_le ((uniformCoset c V).mean_const 0).le
        have hnot : (⟨RealIdx.fs, inp⟩ : Oracles.Key spec.Oracle) ∉
            (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj).allUnopenedKeys := by
          intro hm
          have hsub := allUnopenedKeys_sub_allLeafKeys
            (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) j hj)
          rcases spec.stagesMerkleChain_allLeafKeys_stage x w r tr ρ (spec.blkSim x tr) j hj (hsub hm)
            with ⟨_, _, _, hke⟩
          cases congrArg Sigma.fst hke
        simp [hnot]
  · refine le_of_eq ?_
    rw [← map_stageLeaf_sum_eq (fun i => decide (j ≤ i.val)) (1 / (Fintype.card F : ℝ)) ℓ]
    congr 1; refine List.map_congr_left fun e _ => ?_
    rcases e with ⟨idx, inp, out⟩
    cases idx with
    | base b => cases b <;> rfl
    | fs => rfl

private theorem stage0_not_disj_prob_le
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) (ℓ₀ : Log spec.Oracle) :
    let j₀ : Fin (s + 1) := ⟨0, Nat.zero_lt_succ s⟩
    let T₀ := chainedStageTree Digest depth Payload Block SQ j₀
    (Draw.uniform R).prob (fun r =>
      ¬ Disjoint (leafKeys T₀ (fun p => (p, spec.leaf x w spec.defaultTape j₀ p r))) (Log.keysOf ℓ₀)) ≤
      (stageLeafCount (fun i => decide (i.val = 0)) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) := by
  intro j₀ T₀
  have h1 : (Draw.uniform R).prob (fun r =>
        ¬ Disjoint (leafKeys T₀ (fun p => (p, spec.leaf x w spec.defaultTape j₀ p r))) (Log.keysOf ℓ₀)) ≤
      (Draw.uniform R).mean (fun r =>
        hitCount (leafKeys T₀ (fun p => (p, spec.leaf x w spec.defaultTape j₀ p r))) ℓ₀) := by
    unfold Draw.prob
    refine (Draw.uniform R).mean_mono fun r _ => ?_
    convert not_disjoint_le_hitCount _ ℓ₀
  refine h1.trans ?_
  let wKey : Oracles.Key spec.Oracle → ℝ := fun k =>
    match k with
    | ⟨.base .leaf, ⟨i, _⟩⟩ => if decide (i.val = 0) then 1 / (Fintype.card F : ℝ) else 0
    | _ => 0
  refine (draw_mean_hitCount_key_le (Draw.uniform R)
    (fun r => leafKeys T₀ (fun p => (p, spec.leaf x w spec.defaultTape j₀ p r)))
    wKey (fun k => ?_) ℓ₀).trans ?_
  · rcases k with ⟨idx, inp⟩
    cases idx with
    | base b =>
        cases b with
        | leaf =>
            rcases inp with ⟨i₀, p₀, guess⟩
            dsimp only [wKey]
            by_cases hi0 : i₀.val = 0
            · have hi_eq : i₀ = j₀ := Fin.ext hi0
              subst hi_eq
              simp only [decide_eq_true hi0, ↓reduceIte]
              refine le_trans ?_ (spec.stage0_leaf_guess x w p₀ guess)
              unfold Draw.prob
              refine (Draw.uniform R).mean_mono fun r _ => ?_
              by_cases hm : (⟨RealIdx.base BinaryIdx.leaf, ⟨j₀, (p₀, guess)⟩⟩ : Oracles.Key spec.Oracle) ∈
                  leafKeys T₀ (fun p => (p, spec.leaf x w spec.defaultTape j₀ p r))
              · simp only [hm, ↓reduceIte]
                simp only [leafKeys, T₀, chainedStageTree, Finset.mem_image, Finset.mem_univ,
                  true_and, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hm
                rcases hm with ⟨p', hp'⟩
                rcases Prod.mk.inj hp' with ⟨rfl, hval⟩
                change (1 : ℝ) ≤ if spec.leaf x w spec.defaultTape j₀ p' r = guess then 1 else 0
                rw [hval]; simp
              · simp only [hm, ↓reduceIte]; split_ifs <;> norm_num
            · simp only [decide_eq_false hi0, Bool.false_eq_true, ↓reduceIte]
              unfold Draw.prob
              refine ((Draw.uniform R).mean_congr fun r _ => ?_).trans_le
                ((Draw.uniform R).mean_const 0).le
              have hnot : (⟨RealIdx.base BinaryIdx.leaf, ⟨i₀, (p₀, guess)⟩⟩ : Oracles.Key spec.Oracle) ∉
                  leafKeys T₀ (fun p => (p, spec.leaf x w spec.defaultTape j₀ p r)) := by
                simp only [leafKeys, T₀, chainedStageTree, Finset.mem_image, Finset.mem_univ,
                  true_and, not_exists]
                intro p' hp'
                have : j₀ = i₀ := congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj_iff.mp hp').2)
                exact hi0 (congrArg Fin.val this).symm
              simp [hnot]
        | node =>
            dsimp only [wKey]; unfold Draw.prob
            refine ((Draw.uniform R).mean_congr fun r _ => ?_).trans_le
              ((Draw.uniform R).mean_const 0).le
            have hnot : (⟨RealIdx.base BinaryIdx.node, inp⟩ : Oracles.Key spec.Oracle) ∉
                leafKeys T₀ (fun p => (p, spec.leaf x w spec.defaultTape j₀ p r)) := by
              simp only [leafKeys, T₀, chainedStageTree, Finset.mem_image, Finset.mem_univ,
                true_and, not_exists]
              intro _ h; cases congrArg Sigma.fst h
            simp [hnot]
    | fs =>
        dsimp only [wKey]; unfold Draw.prob
        refine ((Draw.uniform R).mean_congr fun r _ => ?_).trans_le
          ((Draw.uniform R).mean_const 0).le
        have hnot : (⟨RealIdx.fs, inp⟩ : Oracles.Key spec.Oracle) ∉
            leafKeys T₀ (fun p => (p, spec.leaf x w spec.defaultTape j₀ p r)) := by
          simp only [leafKeys, T₀, chainedStageTree, Finset.mem_image, Finset.mem_univ,
            true_and, not_exists]
          intro _ h; cases congrArg Sigma.fst h
        simp [hnot]
  · refine le_of_eq ?_
    rw [← map_stageLeaf_sum_eq (fun i => decide (i.val = 0)) (1 / (Fintype.card F : ℝ)) ℓ₀]
    congr 1; refine List.map_congr_left fun e _ => ?_
    rcases e with ⟨idx, inp, out⟩
    cases idx with
    | base b => cases b <;> rfl
    | fs => rfl

private theorem totalWork_realIdx_decomp
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (cLeaf cNode cFS : ℝ) (ℓ : Log spec.Oracle) :
    totalWork (fun i : RealIdx BinaryIdx =>
      match i with | .base .leaf => cLeaf | .base .node => cNode | .fs => cFS) ℓ =
    (Log.freshCount (O := spec.Oracle) (.base .leaf) ℓ : ℝ) * cLeaf +
    (Log.freshCount (O := spec.Oracle) (.base .node) ℓ : ℝ) * cNode +
    (Log.freshCount (O := spec.Oracle) .fs ℓ : ℝ) * cFS := by
  induction ℓ with
  | nil => simp [totalWork, Log.freshCount]
  | cons e rest ih =>
      rcases e with ⟨idx, inp, out⟩
      cases idx with
      | base b =>
          cases b with
          | leaf =>
              rw [Log.freshCount_cons_eq, Log.freshCount_cons_ne (by intro h; cases h),
                  Log.freshCount_cons_ne (by intro h; cases h)]
              simp only [totalWork, List.map_cons, List.sum_cons] at ih ⊢
              push_cast; linarith
          | node =>
              rw [Log.freshCount_cons_ne (by intro h; cases h), Log.freshCount_cons_eq,
                  Log.freshCount_cons_ne (by intro h; cases h)]
              simp only [totalWork, List.map_cons, List.sum_cons] at ih ⊢
              push_cast; linarith
      | fs =>
          rw [Log.freshCount_cons_ne (by intro h; cases h),
              Log.freshCount_cons_ne (by intro h; cases h), Log.freshCount_cons_eq]
          simp only [totalWork, List.map_cons, List.sum_cons] at ih ⊢
          push_cast; linarith

/-! ## 8. End-to-End Multi-Stage Chained ROM Zero-Knowledge Theorem -/

/-- **Composable Multi-Stage Chained Adaptive ROM Zero Knowledge (`zeroKnowledgeFrom`):**
Proves `Drift.Core.ZeroKnowledgeFrom` directly on `Chained.realOracles` with:
- exact **`1 / |F|`** per-query leaf rate on `.base .leaf` (both pre-work and post-work,
  across ALL `s + 1` stages, with zero `2^d` factor, zero `(s + 1)` factor, and zero per-leaf salt),
- **`0`** post-work rate on `.fs`, and `1 / |Digest| + ∑_t pNext_t` pre-work rate on `.fs`
  (independent of PoW budget `B`). -/
theorem zeroKnowledgeFrom
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (εBadTape : ℝ)
    (hbad : ∀ x w, spec.Rel x w →
      spec.tapeDraw.mean (fun ρ =>
        (Draw.uniform R).prob (fun r => ¬ spec.GoodRun x (spec.trOf x w ρ r) ρ)) ≤ εBadTape) :
    ZeroKnowledgeFrom spec.Rel spec.prove spec.sim (spec.εStat εBadTape) spec.εPre spec.εPost := by
  intro x w hRel ℓ₀ _hnd D
  let H := chainedMerkleHash Digest depth Payload Block SQ
  have huni := chainedMerkleHash_uniform Digest depth Payload Block SQ
  have hHash := chainedMerkleHash_refs_le Digest depth Payload Block SQ
  let j₀ : Fin (s + 1) := ⟨0, Nat.zero_lt_succ s⟩
  let T₀ := chainedStageTree Digest depth Payload Block SQ j₀
  have hsep₀ : ∀ v hL hR, (⟨T₀.leafIdx, T₀.encodeLeaf v⟩ : Oracles.Key spec.Oracle) ≠
      ⟨T₀.nodeIdx, T₀.encodeNode (hL, hR)⟩ := by intro _ _ _ hc; cases hc
  let W₀ : R → BitPath (depth j₀) → BitPath (depth j₀) × Payload j₀ :=
    fun r p => (p, spec.leaf x w spec.defaultTape j₀ p r)
  let Disj0 : R → Prop := fun r => Disjoint (leafKeys T₀ (W₀ r)) (Log.keysOf ℓ₀)
  let RealR : R → ℝ := fun r =>
    evalMean (commitTree T₀ (depth j₀) (W₀ r)) ℓ₀ fun ℓ₁ res₀ =>
      evalMean (spec.runStageStepsReal x w r j₀ 0 (Nat.zero_le _) spec.s₀
          (spec.recordRoot j₀ (spec.initWire x) res₀.1) spec.defaultTape) ℓ₁ fun ℓ₂ sr =>
        evalMean (spec.runStagesReal x w r 1 (Nat.succ_le_of_lt (Nat.zero_lt_succ s))
            sr.1 sr.2.1 (updateFin (fun _ => none) j₀ (some res₀.2)) sr.2.2) ℓ₂ fun ℓ₃ out =>
          evalProb (D (spec.trOf x w out.2.2.2 r, out.2.1,
            spec.restrictAllOpens x out.2.2.2 out.2.2.1)) ℓ₃ (fun _ b => b = true)
  let G1 : Tape s K Out → R → ℝ := fun ρ r =>
    evalSimProb ((spec.stagesMerkleChain x w r (0 : Tr) ρ (spec.blkReal x w r) 0 (Nat.zero_le _)).toReal
        (spec.s₀, spec.initWire x, fun _ _ => none) >>= fun cst =>
      SimAlgo.ofPAlgo (D (spec.trOf x w ρ r, cst.2.1, cst.2.2)))
      ℓ₀ (fun _ b => b = true)
  let IdRhoTr : Tape s K Out → Tr → ℝ := fun ρ tr =>
    evalSimProb ((spec.simMerkleChain x tr ρ 0 (Nat.zero_le _)).toSim (Draw.uniform Digest)
        (spec.s₀, spec.initWire x, fun _ _ => none) >>= fun cst =>
      SimAlgo.ofPAlgo (D (tr, cst.2.1, cst.2.2)))
      ℓ₀ (fun _ b => b = true)
  let IdRho : Tape s K Out → ℝ := fun ρ => (Draw.uniform Tr).mean (IdRhoTr ρ)
  let Ideal : ℝ := spec.tapeDraw.mean IdRho
  let TargetAt : Tape s K Out → R → ℝ := fun ρ r =>
    if spec.GoodRun x (spec.trOf x w ρ r) ρ then IdRhoTr ρ (spec.trOf x w ρ r)
    else spec.fallbackMean x w ρ r (IdRhoTr ρ)
  let Target : R → ℝ := fun r => spec.tapeDraw.mean (fun ρ => TargetAt ρ r)
  have hreal_eq : evalProb (spec.prove x w >>= D) ℓ₀ (fun _ b => b = true) =
      (Draw.uniform R).mean RealR := by
    unfold prove evalProb
    simp only [PAlgo.draw, evalMean.bind_eq, evalMean, evalMean.pure_eq]
    rfl
  have hideal_eq : evalSimProb (spec.sim x >>= fun π => SimAlgo.ofPAlgo (D π)) ℓ₀ (fun _ b => b = true) =
      Ideal := by
    unfold sim evalSimProb
    simp only [SimAlgo.draw, evalSimMean.bind_eq, evalSimMean, Pure.pure, Ideal, IdRho, IdRhoTr]
    refine spec.tapeDraw.mean_congr fun ρ _ => (Draw.uniform Tr).mean_congr fun tr _ => ?_
    rw [evalSimProb, evalSimMean.bind_eq]
  have htarget_mean : (Draw.uniform R).mean Target = Ideal := by
    dsimp only [Target, Ideal]
    rw [Draw.mean_comm]
    refine spec.tapeDraw.mean_congr fun ρ _ => ?_
    dsimp only [TargetAt, IdRho]
    rw [spec.disintegrate x w hRel ρ (fun tr _ => IdRhoTr ρ tr) (IdRhoTr ρ)]
    refine (Draw.uniform Tr).mean_congr fun tr _ => ?_
    by_cases hG : spec.GoodRun x tr ρ <;> simp [hG, Draw.mean_const]
  have hsplit : (Draw.uniform R).mean RealR - Ideal =
      (Draw.uniform R).mean (fun r => if Disj0 r then RealR r - spec.tapeDraw.mean (fun ρ => G1 ρ r)
        else RealR r - Target r) +
      (Draw.uniform R).mean (fun r => if Disj0 r then spec.tapeDraw.mean (fun ρ => G1 ρ r) - Target r else 0) := by
    rw [← htarget_mean, ← Draw.mean_sub, ← Draw.mean_add]
    exact (Draw.uniform R).mean_congr fun r _ => by by_cases h : Disj0 r <;> simp [h]
  -- Term 1: Chained `.fs` + PoW pre-sampling on `Disj0 r` + `¬ Disj0 r` stage-0 leaf hit:
  have hterm1 :
      |(Draw.uniform R).mean (fun r => if Disj0 r then RealR r - spec.tapeDraw.mean (fun ρ => G1 ρ r)
          else RealR r - Target r)| ≤
      2 * treeCleanErr H 2 (depth j₀) +
      spec.stagesStepErr 0 (Nat.zero_le _) 0 +
      (Log.freshCount (O := spec.Oracle) .fs ℓ₀ : ℝ) * (H.pMax + spec.stagesPNextSum 0 (Nat.zero_le _)) +
      (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) * ((2 ^ depth j₀ - 1 : ℕ) : ℝ) * H.pMax +
      (stageLeafCount (fun i => decide (i.val = 0)) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) := by
    refine (Draw.abs_mean_le _ _).trans ?_
    let C₁ : ℝ :=
      2 * treeCleanErr H 2 (depth j₀) +
      spec.stagesStepErr 0 (Nat.zero_le _) 0 +
      (Log.freshCount (O := spec.Oracle) .fs ℓ₀ : ℝ) * (H.pMax + spec.stagesPNextSum 0 (Nat.zero_le _)) +
      (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) * ((2 ^ depth j₀ - 1 : ℕ) : ℝ) * H.pMax
    have hC₁_nn : 0 ≤ C₁ := by
      dsimp only [C₁]
      have h1 := treeCleanErr_nonneg H 2 (depth j₀)
      have h2 := spec.stagesStepErr_nonneg 0 (Nat.zero_le _) 0
      have h3 := mul_nonneg (Nat.cast_nonneg (Log.freshCount (O := spec.Oracle) .fs ℓ₀))
        (add_nonneg H.pMax_nonneg (spec.stagesPNextSum_nonneg 0 (Nat.zero_le _)))
      have h4 := mul_nonneg (mul_nonneg
        (Nat.cast_nonneg (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀))
        (Nat.cast_nonneg (2 ^ depth j₀ - 1))) H.pMax_nonneg
      linarith
    have hpt : (Draw.uniform R).mean (fun r =>
          |if Disj0 r then RealR r - spec.tapeDraw.mean (fun ρ => G1 ρ r) else RealR r - Target r|) ≤
        (Draw.uniform R).mean (fun r => C₁ + if ¬ Disj0 r then (1 : ℝ) else 0) := by
      refine (Draw.uniform R).mean_mono fun r _ => ?_
      by_cases hd : Disj0 r
      · simp only [hd, not_true_eq_false, ↓reduceIte, add_zero]
        have hp1 := spec.prove_vs_game1_pointwise x w (0 : Tr) r ℓ₀ D
        have hp2 := commitTree_root_in_set_le T₀ huni hHash hsep₀ (depth j₀)
          (fun _ _ hp => (Prod.mk.inj hp).1) ℓ₀ hd (fsRootSet spec.extractRoot ℓ₀)
        have hrc : ((fsRootSet spec.extractRoot ℓ₀).card : ℝ) ≤
            (Log.freshCount (O := spec.Oracle) .fs ℓ₀ : ℝ) := by
          exact_mod_cast fsRootSet_card_le spec.extractRoot ℓ₀
        have hsc : ((fsStates ℓ₀).card : ℝ) ≤ (Log.freshCount (O := spec.Oracle) .fs ℓ₀ : ℝ) := by
          exact_mod_cast fsStates_card_le ℓ₀
        have hserr : spec.stagesStepErr 0 (Nat.zero_le _) (fsStates ℓ₀).card ≤
            spec.stagesStepErr 0 (Nat.zero_le _) 0 +
            (Log.freshCount (O := spec.Oracle) .fs ℓ₀ : ℝ) * spec.stagesPNextSum 0 (Nat.zero_le _) := by
          have hadd : spec.stagesStepErr 0 (Nat.zero_le _) (fsStates ℓ₀).card =
              spec.stagesStepErr 0 (Nat.zero_le _) 0 +
              ((fsStates ℓ₀).card : ℝ) * spec.stagesPNextSum 0 (Nat.zero_le _) := by
            simpa only [Nat.add_zero] using spec.stagesStepErr_add 0 (Nat.zero_le _) (fsStates ℓ₀).card 0
          rw [hadd]
          linarith [mul_le_mul_of_nonneg_right hsc (spec.stagesPNextSum_nonneg 0 (Nat.zero_le _))]
        have hnc : (nodeEntryCount T₀ ℓ₀ : ℝ) ≤ (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) := by
          exact_mod_cast nodeEntryCount_le_freshCount T₀ ℓ₀
        have hm1 := mul_le_mul_of_nonneg_right hrc H.pMax_nonneg
        have hm2 : (nodeEntryCount T₀ ℓ₀ : ℝ) * ((2 ^ depth j₀ - 1 : ℕ) : ℝ) * H.pMax ≤
            (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) * ((2 ^ depth j₀ - 1 : ℕ) : ℝ) * H.pMax :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnc (Nat.cast_nonneg _)) H.pMax_nonneg
        dsimp only [C₁]
        linarith
      · simp only [hd, not_false_eq_true, ↓reduceIte]
        have habs : |RealR r - Target r| ≤ 1 := abs_sub_le_one_of_unit
          (evalMean_unit _ _ fun _ _ => evalMean_unit _ _ fun _ _ => evalMean_unit _ _ fun _ _ =>
            ⟨evalProb_nonneg _ _ _, evalProb_le_one _ _ _⟩)
          (draw_mean_unit _ fun ρ _ => by
            by_cases hG : spec.GoodRun x (spec.trOf x w ρ r) ρ
            · simp only [TargetAt, hG, ↓reduceIte]; exact ⟨evalSimProb_nonneg _ _ _, evalSimProb_le_one _ _ _⟩
            · simp only [TargetAt, hG, ↓reduceIte]
              exact spec.fallbackMean_unit x w ρ r (IdRhoTr ρ) fun _ =>
                ⟨evalSimProb_nonneg _ _ _, evalSimProb_le_one _ _ _⟩)
        linarith
    refine hpt.trans ?_
    rw [Draw.mean_add, Draw.mean_const]
    have hprob := spec.stage0_not_disj_prob_le x w ℓ₀
    unfold Draw.prob at hprob
    have hprob' : (Draw.uniform R).mean (fun r => if ¬ Disj0 r then (1 : ℝ) else 0) ≤
        (stageLeafCount (fun i => decide (i.val = 0)) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) := by
      refine ((Draw.uniform R).mean_congr fun r _ => ?_).trans_le hprob
      dsimp only [Disj0, W₀]; split_ifs <;> rfl
    dsimp only [C₁]; linarith
  -- Express `postWorkFrom spec.εPost (spec.sim x) ℓ₀ D` as `(ρ, tr)` average:
  have hpost_eq : postWorkFrom spec.εPost (spec.sim x) ℓ₀ D =
      spec.tapeDraw.mean fun ρ => (Draw.uniform Tr).mean fun tr =>
        evalSimMean ((spec.simMerkleChain x tr ρ 0 (Nat.zero_le _)).toSim (Draw.uniform Digest)
            (spec.s₀, spec.initWire x, fun _ _ => none)) ℓ₀ fun ℓ₁ cst =>
          evalMean (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun ℓ₂ _ =>
            totalWork spec.εPost ℓ₂ - totalWork spec.εPost ℓ₁ := by
    unfold postWorkFrom sim
    simp only [SimAlgo.draw, evalSimMean.bind_eq, evalSimMean, Pure.pure]
  -- Term 2: `GoodTape` split + `linear_surjection_top` + key-disjoint `merkle_chain_hiding_pointwise`:
  have hterm2 :
      |(Draw.uniform R).mean (fun r => if Disj0 r then spec.tapeDraw.mean (fun ρ => G1 ρ r) - Target r else 0)| ≤
      εBadTape +
      spec.stageChainStatErr 0 (Nat.zero_le _) +
      (stageLeafCount (fun i => decide (1 ≤ i.val)) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) +
      (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) * (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax +
      postWorkFrom spec.εPost (spec.sim x) ℓ₀ D := by
    have hcomm : (Draw.uniform R).mean (fun r => if Disj0 r then spec.tapeDraw.mean (fun ρ => G1 ρ r) - Target r else 0) =
        spec.tapeDraw.mean (fun ρ => (Draw.uniform R).mean (fun r => if Disj0 r then G1 ρ r - TargetAt ρ r else 0)) := by
      rw [Draw.mean_comm]
      refine (Draw.uniform R).mean_congr fun r _ => ?_
      by_cases hd : Disj0 r
      · simp only [hd, ↓reduceIte, Target, Draw.mean_sub]
      · simp only [hd, ↓reduceIte, Draw.mean_const]
    rw [hcomm]
    refine (Draw.abs_mean_le _ _).trans ?_
    have hper_rho :
        spec.tapeDraw.mean (fun ρ =>
          |(Draw.uniform R).mean (fun r => if Disj0 r then G1 ρ r - TargetAt ρ r else 0)|) ≤
        spec.tapeDraw.mean (fun ρ =>
          (Draw.uniform R).prob (fun r => ¬ spec.GoodRun x (spec.trOf x w ρ r) ρ) +
          spec.stageChainStatErr 0 (Nat.zero_le _) +
          (stageLeafCount (fun i => decide (1 ≤ i.val)) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) +
          (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) * (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax +
          (Draw.uniform Tr).mean fun tr =>
            evalSimMean ((spec.simMerkleChain x tr ρ 0 (Nat.zero_le _)).toSim (Draw.uniform Digest)
                (spec.s₀, spec.initWire x, fun _ _ => none)) ℓ₀ fun ℓ₁ cst =>
              evalMean (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun ℓ₂ _ =>
                totalWork spec.εPost ℓ₂ - totalWork spec.εPost ℓ₁) := by
      refine spec.tapeDraw.mean_mono fun ρ _ => ?_
      have hpost_tr_nn : ∀ tr : Tr,
          0 ≤ evalSimMean ((spec.simMerkleChain x tr ρ 0 (Nat.zero_le _)).toSim (Draw.uniform Digest)
              (spec.s₀, spec.initWire x, fun _ _ => none)) ℓ₀ fun ℓ₁ cst =>
            evalMean (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun ℓ₂ _ =>
              totalWork spec.εPost ℓ₂ - totalWork spec.εPost ℓ₁ := by
        intro tr
        refine (evalSimMean.const _ _ 0).symm.trans_le (evalSimMean.mono _ _ fun ℓ₁ cst =>
          (evalMean.const _ _ 0).symm.trans_le (evalMean.mono_suffix (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun suf _ => ?_))
        rw [totalWork_sub_append]
        refine totalWork_nonneg (fun i => ?_) suf
        cases i with
        | base b => cases b <;> unfold εPost <;> positivity
        | fs => unfold εPost; exact le_rfl
      have hstat_nn := spec.stageChainStatErr_nonneg 0 (Nat.zero_le _)
      have hleaf_nn : 0 ≤ (stageLeafCount (fun i => decide (1 ≤ i.val)) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) := by
        positivity
      have hnode_nn : 0 ≤ (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) *
          (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) H.pMax_nonneg
      let G1_tr : Tr → R → ℝ := fun tr r =>
        evalSimProb ((spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)).toReal
            (spec.s₀, spec.initWire x, fun _ _ => none) >>= fun cst =>
          SimAlgo.ofPAlgo (D (tr, cst.2.1, cst.2.2)))
            ℓ₀ (fun _ b => b = true)
      let g_good : R → ℝ := fun r =>
        if spec.GoodRun x (spec.trOf x w ρ r) ρ then
          (if Disj0 r then G1_tr (spec.trOf x w ρ r) r - IdRhoTr ρ (spec.trOf x w ρ r) else 0)
        else spec.fallbackMean x w ρ r (fun _ => 0)
      let g_bad : R → ℝ := fun r =>
        if ¬ spec.GoodRun x (spec.trOf x w ρ r) ρ then
          (if Disj0 r then G1 ρ r - TargetAt ρ r else 0)
        else 0
      have hsplit_r : (Draw.uniform R).mean (fun r => if Disj0 r then G1 ρ r - TargetAt ρ r else 0) =
          (Draw.uniform R).mean g_good + (Draw.uniform R).mean g_bad := by
        rw [← Draw.mean_add]
        refine (Draw.uniform R).mean_congr fun r _ => ?_
        by_cases hG : spec.GoodRun x (spec.trOf x w ρ r) ρ
        · have hG1_eq : G1 ρ r = G1_tr (spec.trOf x w ρ r) r := by
            dsimp only [G1, G1_tr]
            rw [spec.stagesMerkleChain_toReal_blkSim hRel r hG 0 (Nat.zero_le _) _]
          simp only [g_good, g_bad, TargetAt, hG, not_true_eq_false, ↓reduceIte, hG1_eq, add_zero]
        · simp only [g_good, g_bad, hG, not_false_eq_true, ↓reduceIte,
            spec.fallbackMean_zero x w ρ r, zero_add]
      rw [hsplit_r]
      refine (abs_add_le _ _).trans ?_
      have hbad_r : |(Draw.uniform R).mean g_bad| ≤
          (Draw.uniform R).prob (fun r => ¬ spec.GoodRun x (spec.trOf x w ρ r) ρ) := by
        unfold Draw.prob
        refine (Draw.abs_mean_le _ _).trans ((Draw.uniform R).mean_mono fun r _ => ?_)
        by_cases hG : spec.GoodRun x (spec.trOf x w ρ r) ρ
        · simp [g_bad, hG]
        · simp only [g_bad, hG, not_false_eq_true, ↓reduceIte]
          by_cases hd : Disj0 r
          · simp only [hd, ↓reduceIte]
            have h12 : 0 ≤ G1 ρ r ∧ G1 ρ r ≤ 1 := ⟨evalSimProb_nonneg _ _ _, evalSimProb_le_one _ _ _⟩
            have h34 : 0 ≤ TargetAt ρ r ∧ TargetAt ρ r ≤ 1 := by
              simp only [TargetAt, hG, ↓reduceIte]
              exact spec.fallbackMean_unit x w ρ r (IdRhoTr ρ) fun _ =>
                ⟨evalSimProb_nonneg _ _ _, evalSimProb_le_one _ _ _⟩
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · simp only [hd, ↓reduceIte, abs_zero]; norm_num
      have hlin : (Draw.uniform R).mean g_good =
          (Draw.uniform Tr).mean fun tr =>
            if spec.GoodRun x tr ρ then
              (uniformCoset (spec.center x w ρ tr) (spec.V x tr ρ)).mean fun r =>
                if Disj0 r then G1_tr tr r - IdRhoTr ρ tr else 0
            else 0 :=
        spec.disintegrate x w hRel ρ
          (fun tr r => if Disj0 r then G1_tr tr r - IdRhoTr ρ tr else 0) (fun _ => 0)
      have hgood_r : |(Draw.uniform R).mean g_good| ≤
          spec.stageChainStatErr 0 (Nat.zero_le _) +
          (stageLeafCount (fun i => decide (1 ≤ i.val)) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) +
          (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) * (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax +
          (Draw.uniform Tr).mean fun tr =>
            evalSimMean ((spec.simMerkleChain x tr ρ 0 (Nat.zero_le _)).toSim (Draw.uniform Digest)
                (spec.s₀, spec.initWire x, fun _ _ => none)) ℓ₀ fun ℓ₁ cst =>
              evalMean (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun ℓ₂ _ =>
                totalWork spec.εPost ℓ₂ - totalWork spec.εPost ℓ₁ := by
        rw [hlin]
        refine (Draw.abs_mean_le _ _).trans ?_
        have hper_tr :
            (Draw.uniform Tr).mean (fun tr =>
              |if spec.GoodRun x tr ρ then
                 (uniformCoset (spec.center x w ρ tr) (spec.V x tr ρ)).mean fun r =>
                   if Disj0 r then G1_tr tr r - IdRhoTr ρ tr else 0
               else 0|) ≤
            (Draw.uniform Tr).mean (fun tr =>
              spec.stageChainStatErr 0 (Nat.zero_le _) +
              (stageLeafCount (fun i => decide (1 ≤ i.val)) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) +
              (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) * (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax +
              evalSimMean ((spec.simMerkleChain x tr ρ 0 (Nat.zero_le _)).toSim (Draw.uniform Digest)
                  (spec.s₀, spec.initWire x, fun _ _ => none)) ℓ₀ fun ℓ₁ cst =>
                evalMean (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun ℓ₂ _ =>
                  totalWork spec.εPost ℓ₂ - totalWork spec.εPost ℓ₁) := by
          refine (Draw.uniform Tr).mean_mono fun tr _ => ?_
          by_cases hGood : spec.GoodRun x tr ρ
          · simp only [hGood, ↓reduceIte]
            let c := spec.center x w ρ tr
            let V := spec.V x tr ρ
            let st₀ : ChainSt Digest depth WireSt := (spec.s₀, spec.initWire x, fun _ _ => none)
            refine (Draw.abs_mean_le _ _).trans ?_
            have hcoset_pt :
                (uniformCoset c V).mean (fun r => |if Disj0 r then G1_tr tr r - IdRhoTr ρ tr else 0|) ≤
                (uniformCoset c V).mean (fun r =>
                  spec.stageChainStatErr 0 (Nat.zero_le _) +
                  (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) 1
                    (Nat.succ_le_of_lt (Nat.zero_lt_succ s))).leafHitCount ℓ₀ +
                  (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) * (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax +
                  evalSimMean ((spec.simMerkleChain x tr ρ 0 (Nat.zero_le _)).toSim (Draw.uniform Digest) st₀) ℓ₀
                    fun ℓ₁ cst => evalMean (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun ℓ₂ _ =>
                      ((spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)).leafHitCount ℓ₂ -
                       (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)).leafHitCount ℓ₁) +
                      ((Log.freshCount (O := spec.Oracle) (.base .node) ℓ₂ : ℝ) -
                       (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₁ : ℝ)) *
                        (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax) := by
              refine (uniformCoset c V).mean_mono fun r hr => ?_
              rcases mem_uniformCoset_support hr with ⟨v, hv, rfl⟩
              have htr_r : spec.trOf x w ρ (c + v) = tr := spec.trOf_coset x w hRel ρ tr hGood v hv
              have hchain_valid := spec.stagesMerkleChain_valid hRel htr_r hGood 0 (Nat.zero_le _)
              have hsim_eq := spec.stagesMerkleChain_toSim_eq_simMerkleChain x w (c + v) tr ρ 0 (Nat.zero_le _) st₀
              have hchain_stat := spec.stagesMerkleChain_chainStatErr x w (c + v) tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)
              have hchain_nodes := spec.stagesMerkleChain_totalNodes x w (c + v) tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)
              by_cases hd : Disj0 (c + v)
              · simp only [hd, ↓reduceIte]
                have hm := MerkleChain.merkle_chain_hiding_pointwise huni hHash
                  (IsAuxIdx := IsChainedFS) (nodeIdx := .base .node) (by intro hc; cases hc)
                  (spec.stagesMerkleChain x w (c + v) tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _))
                  hchain_valid st₀ ℓ₀ (fun cst => D (tr, cst.2.1, cst.2.2))
                rw [hsim_eq, hchain_stat, hchain_nodes] at hm
                have hhit0_zero :
                    (spec.stagesMerkleChain x w (c + v) tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)).leafHitCount ℓ₀ =
                    (spec.stagesMerkleChain x w (c + v) tr ρ (spec.blkSim x tr) 1
                      (Nat.succ_le_of_lt (Nat.zero_lt_succ s))).leafHitCount ℓ₀ := by
                  conv_lhs => unfold stagesMerkleChain
                  simp only [Nat.zero_lt_succ, ↓reduceDIte, MerkleChain.leafHitCount]
                  have hL0 := spec.leaf_causal x w ρ spec.defaultTape j₀ (fun i hi => by dsimp [j₀] at hi; omega)
                  have hzero : hitCount (unopenedLeafKeys T₀ (spec.S_open x ρ j₀)
                      (fun p => (p, spec.leaf x w ρ j₀ p (c + v)))) ℓ₀ = 0 := by
                    refine hitCount_eq_zero_of_disj fun e he hmem => ?_
                    have hmemL : Log.entryKey e ∈ leafKeys T₀ (W₀ (c + v)) := by
                      simp only [unopenedLeafKeys, leafKeys, Finset.mem_image, Finset.mem_filter,
                        Finset.mem_univ, true_and, W₀] at hmem ⊢
                      rcases hmem with ⟨p, _, hp⟩
                      exact ⟨p, by simpa [hL0] using hp⟩
                    exact Finset.disjoint_left.mp hd hmemL (by simp [Log.keysOf]; exact ⟨e, he, rfl⟩)
                  rw [hzero, zero_add]
                rw [hhit0_zero] at hm
                exact hm
              · simp only [hd, ↓reduceIte, abs_zero]
                have h1 := MerkleChain.leafHitCount_nonneg
                  (spec.stagesMerkleChain x w (c + v) tr ρ (spec.blkSim x tr) 1
                    (Nat.succ_le_of_lt (Nat.zero_lt_succ s))) ℓ₀
                have h2 : 0 ≤ evalSimMean ((spec.simMerkleChain x tr ρ 0 (Nat.zero_le _)).toSim (Draw.uniform Digest) st₀) ℓ₀
                    fun ℓ₁ cst => evalMean (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun ℓ₂ _ =>
                      ((spec.stagesMerkleChain x w (c + v) tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)).leafHitCount ℓ₂ -
                       (spec.stagesMerkleChain x w (c + v) tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)).leafHitCount ℓ₁) +
                      ((Log.freshCount (O := spec.Oracle) (.base .node) ℓ₂ : ℝ) -
                       (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₁ : ℝ)) *
                        (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax := by
                  refine (evalSimMean.const _ _ 0).symm.trans_le (evalSimMean.mono _ _ fun ℓ₁ cst =>
                    (evalMean.const _ _ 0).symm.trans_le (evalMean.mono_suffix (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun suf _ => ?_))
                  rw [MerkleChain.leafHitCount_append _ ℓ₁ suf, Log.freshCount_append, Nat.cast_add]
                  have h3 : 0 ≤ (Log.freshCount (O := spec.Oracle) (.base .node) suf : ℝ) *
                      (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax :=
                    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) H.pMax_nonneg
                  linarith [MerkleChain.leafHitCount_nonneg
                    (spec.stagesMerkleChain x w (c + v) tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)) suf]
                linarith
            refine hcoset_pt.trans ?_
            rw [Draw.mean_add, Draw.mean_add, Draw.mean_add, Draw.mean_const, Draw.mean_const]
            have hpre_rest := spec.stagesMerkleChain_leafHitCount_coset_mean_le hRel tr hGood 1
              (Nat.succ_le_of_lt (Nat.zero_lt_succ s)) ℓ₀
            have hpost_push :
                (uniformCoset c V).mean (fun r =>
                  evalSimMean ((spec.simMerkleChain x tr ρ 0 (Nat.zero_le _)).toSim (Draw.uniform Digest) st₀) ℓ₀
                    fun ℓ₁ cst => evalMean (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun ℓ₂ _ =>
                      ((spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)).leafHitCount ℓ₂ -
                       (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)).leafHitCount ℓ₁) +
                      ((Log.freshCount (O := spec.Oracle) (.base .node) ℓ₂ : ℝ) -
                       (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₁ : ℝ)) *
                        (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax) ≤
                evalSimMean ((spec.simMerkleChain x tr ρ 0 (Nat.zero_le _)).toSim (Draw.uniform Digest) st₀) ℓ₀
                  fun ℓ₁ cst => evalMean (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun ℓ₂ _ =>
                    totalWork spec.εPost ℓ₂ - totalWork spec.εPost ℓ₁ := by
              rw [draw_mean_evalSimMean_comm]
              refine evalSimMean.mono _ ℓ₀ fun ℓ₁ cst => ?_
              rw [draw_mean_evalMean_comm]
              refine evalMean.mono_suffix (D (tr, cst.2.1, cst.2.2)) ℓ₁ fun suf _ => ?_
              have hsub : (uniformCoset c V).mean (fun r =>
                    ((spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)).leafHitCount (ℓ₁ ++ suf) -
                     (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)).leafHitCount ℓ₁) +
                    ((Log.freshCount (O := spec.Oracle) (.base .node) (ℓ₁ ++ suf) : ℝ) -
                     (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₁ : ℝ)) *
                      (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax) =
                  (uniformCoset c V).mean (fun r =>
                    (spec.stagesMerkleChain x w r tr ρ (spec.blkSim x tr) 0 (Nat.zero_le _)).leafHitCount suf) +
                  (Log.freshCount (O := spec.Oracle) (.base .node) suf : ℝ) *
                    (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax := by
                rw [Draw.mean_add, Draw.mean_const]
                congr 1
                · refine (uniformCoset c V).mean_congr fun r _ => ?_
                  rw [MerkleChain.leafHitCount_append]; ring
                · rw [Log.freshCount_append, Nat.cast_add]; ring
              rw [hsub, totalWork_sub_append]
              have hpost_dec : totalWork spec.εPost suf =
                  (Log.freshCount (O := spec.Oracle) (.base .leaf) suf : ℝ) * (1 / (Fintype.card F : ℝ)) +
                  (Log.freshCount (O := spec.Oracle) (.base .node) suf : ℝ) *
                    ((sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) / (Fintype.card Digest : ℝ)) +
                  (Log.freshCount (O := spec.Oracle) .fs suf : ℝ) * 0 := by
                have hfun : spec.εPost = (fun i : RealIdx BinaryIdx =>
                  match i with
                  | .base .leaf => 1 / (Fintype.card F : ℝ)
                  | .base .node => (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) / (Fintype.card Digest : ℝ)
                  | .fs => 0) := by funext i; cases i with | base b => (cases b <;> rfl) | fs => rfl
                rw [hfun]; exact spec.totalWork_realIdx_decomp _ _ _ suf
              rw [hpost_dec, mul_zero, add_zero]
              have hleaf_s := spec.stagesMerkleChain_leafHitCount_coset_mean_le hRel tr hGood 0 (Nat.zero_le _) suf
              have hall_true : (fun i : Fin (s + 1) => decide (0 ≤ i.val)) = (fun _ => true) :=
                funext fun _ => decide_eq_true (Nat.zero_le _)
              rw [hall_true, stageLeafCount_all_eq_freshCount] at hleaf_s
              have hnode_eq : (Log.freshCount (O := spec.Oracle) (.base .node) suf : ℝ) *
                  (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax =
                  (Log.freshCount (O := spec.Oracle) (.base .node) suf : ℝ) *
                    ((sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) / (Fintype.card Digest : ℝ)) := by
                dsimp only [H, chainedMerkleHash]; ring
              linarith
            linarith
          · simp only [hGood, ↓reduceIte, abs_zero]
            linarith [hpost_tr_nn tr]
        refine hper_tr.trans ?_
        rw [Draw.mean_add, Draw.mean_add, Draw.mean_add, Draw.mean_const, Draw.mean_const, Draw.mean_const]
      linarith
    refine hper_rho.trans ?_
    rw [Draw.mean_add, Draw.mean_add, Draw.mean_add, Draw.mean_add,
        Draw.mean_const, Draw.mean_const, Draw.mean_const, ← hpost_eq]
    linarith [hbad x w hRel]
  -- Combine Term 1 + Term 2 into `εStat + totalWork εPre ℓ₀ + postWorkFrom εPost (sim x) ℓ₀ D`:
  rw [hreal_eq, hideal_eq, hsplit]
  have htri := abs_add_le
    ((Draw.uniform R).mean fun r => if Disj0 r then RealR r - spec.tapeDraw.mean (fun ρ => G1 ρ r)
      else RealR r - Target r)
    ((Draw.uniform R).mean fun r => if Disj0 r then spec.tapeDraw.mean (fun ρ => G1 ρ r) - Target r else 0)
  have hleaf_split :
      (stageLeafCount (fun i => decide (i.val = 0)) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) +
      (stageLeafCount (fun i => decide (1 ≤ i.val)) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) =
      (Log.freshCount (O := spec.Oracle) (.base .leaf) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) := by
    rw [← add_mul, ← Nat.cast_add, stageLeafCount_split]
  have hpre_eq : totalWork spec.εPre ℓ₀ =
      (Log.freshCount (O := spec.Oracle) (.base .leaf) ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) +
      (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) *
        ((((2 ^ depth j₀ - 1 : ℕ) : ℝ) + (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ)) / (Fintype.card Digest : ℝ)) +
      (Log.freshCount (O := spec.Oracle) .fs ℓ₀ : ℝ) *
        (1 / (Fintype.card Digest : ℝ) + spec.stagesPNextSum 0 (Nat.zero_le _)) := by
    have hfun : spec.εPre = (fun i : RealIdx BinaryIdx =>
      match i with
      | .base .leaf => 1 / (Fintype.card F : ℝ)
      | .base .node =>
          ((((2 ^ depth j₀ - 1 : ℕ) : ℝ) + (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ)) / (Fintype.card Digest : ℝ))
      | .fs => 1 / (Fintype.card Digest : ℝ) + spec.stagesPNextSum 0 (Nat.zero_le _)) := by
      funext i; cases i with | base b => (cases b <;> rfl) | fs => rfl
    rw [hfun]; exact spec.totalWork_realIdx_decomp _ _ _ ℓ₀
  have hnode_eq :
      (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) * ((2 ^ depth j₀ - 1 : ℕ) : ℝ) * H.pMax +
      (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) * (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ) * H.pMax =
      (Log.freshCount (O := spec.Oracle) (.base .node) ℓ₀ : ℝ) *
        ((((2 ^ depth j₀ - 1 : ℕ) : ℝ) + (sumNodesFrom depth 0 (Nat.zero_le _) : ℝ)) / (Fintype.card Digest : ℝ)) := by
    dsimp only [H, chainedMerkleHash]; ring
  have hpmax : H.pMax = 1 / (Fintype.card Digest : ℝ) := rfl
  unfold εStat
  rw [hpre_eq, ← hpmax]
  change |(_ : ℝ) + _| ≤
    εBadTape + 2 * treeCleanErr H 2 (depth j₀) +
    spec.stagesStepErr 0 (Nat.zero_le _) 0 +
    spec.stageChainStatErr 0 (Nat.zero_le _) + _ + _
  linarith

/-- **End-to-End Two-Phase Adaptive ROM Zero Knowledge on `Chained.realOracles` (`zeroKnowledge`):** -/
theorem zeroKnowledge
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (εBadTape : ℝ)
    (hbad : ∀ x w, spec.Rel x w →
      spec.tapeDraw.mean (fun ρ =>
        (Draw.uniform R).prob (fun r => ¬ spec.GoodRun x (spec.trOf x w ρ r) ρ)) ≤ εBadTape) :
    ZeroKnowledge spec.Rel spec.prove spec.sim (spec.εStat εBadTape) spec.εPre spec.εPost :=
  zeroKnowledge_of_zeroKnowledgeFrom (spec.zeroKnowledgeFrom εBadTape hbad)

end FiberMultiStageSpec

/-! ## 9. Linear-Affine Multi-Stage Protocol (`ChainedMultiStageSpec` & `ChainedMultiStageProto`) -/

/-- Unified `(s + 1)`-stage linear-affine Merkle + chained Fiat–Shamir + sequential PoW
specification running directly on `MultiStageChainedOracles Digest depth Payload Block SQ`. -/
structure ChainedMultiStageSpec (F : Type*) [Field F] [Fintype F]
    (Digest : Type) [Fintype Digest] [Nonempty Digest]
    (s : ℕ) (depth : Fin (s + 1) → ℕ) (Payload : Fin (s + 1) → Type)
    [∀ j, AddCommGroup (Payload j)] [∀ j, Module F (Payload j)]
    (K : Fin (s + 1) → ℕ)
    {Out : Type} (Block : Type) (SQ : SqueezeSpec Digest Out)
    (R Tr X WireSt : Type) {W : X → Type}
    [AddCommGroup R] [Module F R] [Fintype R]
    [AddCommGroup Tr] [Module F Tr] [Fintype Tr] where
  Rel : (x : X) → W x → Prop
  s₀ : Digest
  hK0 : 0 < K ⟨0, Nat.zero_lt_succ s⟩
  stepKind : (t : StageTag s K) → ChainedStepKind SQ
  defaultTape : StageTag s K → Out
  GoodTape : X → (StageTag s K → Out) → Prop
  initWire : X → WireSt
  recordRoot : (j : Fin (s + 1)) → WireSt → Digest → WireSt
  updSqueeze : (t : StageTag s K) → WireSt → Out → WireSt
  updGrind : (t : StageTag s K) → WireSt → Option (ℕ × Out) → WireSt
  tr₀ : (x : X) → W x → (StageTag s K → Out) → Tr
  L_tr : X → (StageTag s K → Out) → R →ₗ[F] Tr
  s_tr : X → (StageTag s K → Out) → Tr → R
  s_tr_right_inv : ∀ x ρ, GoodTape x ρ → ∀ tr, L_tr x ρ (s_tr x ρ tr) = tr
  base : (x : X) → W x → (StageTag s K → Out) → (j : Fin (s + 1)) → BitPath (depth j) → Payload j
  E : X → (StageTag s K → Out) → (j : Fin (s + 1)) → BitPath (depth j) → R →ₗ[F] Payload j
  base_causal : ∀ x w ρ₁ ρ₂ j, (∀ i : Fin (s + 1), i.val < j.val → ∀ k, ρ₁ ⟨i, k⟩ = ρ₂ ⟨i, k⟩) →
    base x w ρ₁ j = base x w ρ₂ j
  E_causal : ∀ x ρ₁ ρ₂ j, (∀ i : Fin (s + 1), i.val < j.val → ∀ k, ρ₁ ⟨i, k⟩ = ρ₂ ⟨i, k⟩) →
    E x ρ₁ j = E x ρ₂ j
  S_open : X → (StageTag s K → Out) → (j : Fin (s + 1)) → BitPath (depth j) → Prop
  simOpen : X → (StageTag s K → Out) → Tr → (j : Fin (s + 1)) → BitPath (depth j) → Payload j
  opened_determined : ∀ x w, Rel x w → ∀ ρ, GoodTape x ρ → ∀ r j p,
    S_open x ρ j p →
      base x w ρ j p + E x ρ j p r = simOpen x ρ (tr₀ x w ρ + L_tr x ρ r) j p
  blkReal : (x : X) → W x → R → (t : StageTag s K) → WireSt → (StageTag s K → Out) → ℕ → Block
  blkSim : X → Tr → (t : StageTag s K) → WireSt → (StageTag s K → Out) → ℕ → Block
  blkReal_causal : ∀ x w r t st ρ₁ ρ₂ n,
    (∀ t', tagLt t' t → ρ₁ t' = ρ₂ t') → blkReal x w r t st ρ₁ n = blkReal x w r t st ρ₂ n
  blkReal_grind_inj : ∀ x w r t st ρ B Accept hpos hfail pNext hnn hp,
    stepKind t = .grind B Accept hpos hfail pNext hnn hp →
    ∀ a b, a < B → b < B → blkReal x w r t st ρ a = blkReal x w r t st ρ b → a = b
  blk_determined : ∀ x w, Rel x w → ∀ ρ, GoodTape x ρ → ∀ r t st n,
    blkReal x w r t st ρ n = blkSim x (tr₀ x w ρ + L_tr x ρ r) t st ρ n
  extractRoot : Block → Option Digest
  extractRoot_step0 : ∀ x w r root₀ ρ n,
    extractRoot (blkReal x w r ⟨⟨0, Nat.zero_lt_succ s⟩, ⟨0, hK0⟩⟩
      (recordRoot ⟨0, Nat.zero_lt_succ s⟩ (initWire x) root₀) ρ n) = some root₀
  stage0_nonvanishing : ∀ x p, ∃ v : R, E x defaultTape ⟨0, Nat.zero_lt_succ s⟩ p v ≠ 0
  unopened_nonvanishing : ∀ x ρ, GoodTape x ρ → ∀ j p, ¬ S_open x ρ j p →
    ∃ v ∈ LinearMap.ker (L_tr x ρ), E x ρ j p v ≠ 0

namespace ChainedMultiStageSpec

variable {F : Type*} [Field F] [Fintype F]
  {Digest : Type} [Fintype Digest] [Nonempty Digest]
  {s : ℕ} {depth : Fin (s + 1) → ℕ} {Payload : Fin (s + 1) → Type}
  [∀ j, AddCommGroup (Payload j)] [∀ j, Module F (Payload j)]
  {K : Fin (s + 1) → ℕ}
  {Out Block : Type} {SQ : SqueezeSpec Digest Out}
  {R Tr X WireSt : Type} {W : X → Type}
  [AddCommGroup R] [Module F R] [Fintype R]
  [AddCommGroup Tr] [Module F Tr] [Fintype Tr]

/-- Canonical embedding of a linear-affine `ChainedMultiStageSpec` into `FiberMultiStageSpec`. -/
def toFiberSpec (spec : ChainedMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W)) :
    FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W) where
  Rel := spec.Rel
  s₀ := spec.s₀
  hK0 := spec.hK0
  stepKind := spec.stepKind
  defaultTape := spec.defaultTape
  GoodRun := fun x _ ρ => spec.GoodTape x ρ
  fallbackMean := fun _ _ _ _ f => (Draw.uniform Tr).mean f
  fallbackMean_zero := fun _ _ _ _ => (Draw.uniform Tr).mean_const 0
  fallbackMean_unit := fun _ _ _ _ _ hf => draw_mean_unit (Draw.uniform Tr) fun tr _ => hf tr
  initWire := spec.initWire
  recordRoot := spec.recordRoot
  updSqueeze := spec.updSqueeze
  updGrind := spec.updGrind
  trOf := fun x w ρ r => spec.tr₀ x w ρ + spec.L_tr x ρ r
  V := fun x _ ρ => LinearMap.ker (spec.L_tr x ρ)
  center := fun x w ρ tr => spec.s_tr x ρ (tr - spec.tr₀ x w ρ)
  trOf_coset := fun x w _ ρ _ hGood v hv => by
    rw [map_add, spec.s_tr_right_inv x ρ hGood, LinearMap.mem_ker.mp hv, add_zero, add_sub_cancel]
  disintegrate := fun x w _ ρ g f_bad => by
    by_cases hG : spec.GoodTape x ρ
    · simp only [hG, ↓reduceIte]
      exact linear_surjection_top (spec.L_tr x ρ) (spec.tr₀ x w ρ) (spec.s_tr x ρ)
        (spec.s_tr_right_inv x ρ hG) g
    · simp only [hG, ↓reduceIte, Draw.mean_const]
  leaf := fun x w ρ j p r => spec.base x w ρ j p + spec.E x ρ j p r
  leaf_causal := fun x w ρ₁ ρ₂ j hprev => by
    funext p r
    rw [spec.base_causal x w ρ₁ ρ₂ j hprev, spec.E_causal x ρ₁ ρ₂ j hprev]
  S_open := spec.S_open
  simOpen := spec.simOpen
  opened_determined := fun x w hRel ρ r hGood j p hS =>
    spec.opened_determined x w hRel ρ hGood r j p hS
  blkReal := spec.blkReal
  blkSim := spec.blkSim
  blkReal_causal := spec.blkReal_causal
  blkReal_grind_inj := spec.blkReal_grind_inj
  blk_determined := fun x w hRel ρ r hGood t st n =>
    spec.blk_determined x w hRel ρ hGood r t st n
  extractRoot := spec.extractRoot
  extractRoot_step0 := spec.extractRoot_step0
  stage0_leaf_guess := fun x w p₀ guess => by
    let j₀ : Fin (s + 1) := ⟨0, Nat.zero_lt_succ s⟩
    have hne : ∃ v ∈ (⊤ : Submodule F R), spec.E x spec.defaultTape j₀ p₀ v ≠ 0 := by
      rcases spec.stage0_nonvanishing x p₀ with ⟨v, hv⟩
      exact ⟨v, trivial, hv⟩
    have hprob : (Draw.uniform R).prob (fun r =>
          spec.base x w spec.defaultTape j₀ p₀ + spec.E x spec.defaultTape j₀ p₀ r = guess) =
        (uniformCoset (0 : R) (⊤ : Submodule F R)).prob (fun r =>
          spec.base x w spec.defaultTape j₀ p₀ + spec.E x spec.defaultTape j₀ p₀ r = guess) :=
      (mean_uniformCoset_top (F := F) (R := R) _).symm
    rw [hprob]
    exact residual_nonvanishing_prob_le (0 : R) (⊤ : Submodule F R)
      (spec.E x spec.defaultTape j₀ p₀) hne (spec.base x w spec.defaultTape j₀ p₀) guess
  unopened_leaf_guess := fun x w _ ρ tr hGood j p₀ hnotS guess =>
    residual_nonvanishing_prob_le (spec.s_tr x ρ (tr - spec.tr₀ x w ρ))
      (LinearMap.ker (spec.L_tr x ρ)) (spec.E x ρ j p₀)
      (spec.unopened_nonvanishing x ρ hGood j p₀ hnotS) (spec.base x w ρ j p₀) guess

abbrev Oracle (_spec : ChainedMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W)) : Oracles :=
  MultiStageChainedOracles Digest depth Payload Block SQ

abbrev Tape (s : ℕ) (K : Fin (s + 1) → ℕ) (Out : Type) := StageTag s K → Out
abbrev FullOpens (Digest : Type) {s : ℕ} (depth : Fin (s + 1) → ℕ) := FiberMultiStageSpec.FullOpens Digest depth
abbrev ProofOpens (Digest : Type) {s : ℕ} (depth : Fin (s + 1) → ℕ) := FiberMultiStageSpec.ProofOpens Digest depth
abbrev Proof (Digest : Type) {s : ℕ} (depth : Fin (s + 1) → ℕ) (Tr WireSt : Type) :=
  FiberMultiStageSpec.Proof Digest depth Tr WireSt

def tapeDraw (spec : ChainedMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W)) :
    Draw (Tape s K Out) :=
  spec.toFiberSpec.tapeDraw

def prove (spec : ChainedMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) (w : W x) : PAlgo spec.Oracle (Proof Digest depth Tr WireSt) :=
  spec.toFiberSpec.prove x w

def sim (spec : ChainedMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (x : X) : SimAlgo spec.Oracle (Proof Digest depth Tr WireSt) :=
  spec.toFiberSpec.sim x

def εPre (spec : ChainedMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W)) :
    RealIdx BinaryIdx → ℝ :=
  spec.toFiberSpec.εPre

def εPost (spec : ChainedMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W)) :
    RealIdx BinaryIdx → ℝ :=
  spec.toFiberSpec.εPost

def εStat (spec : ChainedMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (εBadTape : ℝ) : ℝ :=
  spec.toFiberSpec.εStat εBadTape

/-- **Composable Multi-Stage Chained Adaptive ROM Zero Knowledge (`zeroKnowledgeFrom`):** -/
theorem zeroKnowledgeFrom
    (spec : ChainedMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (εBadTape : ℝ)
    (hbad : ∀ x, spec.tapeDraw.prob (fun ρ => ¬ spec.GoodTape x ρ) ≤ εBadTape) :
    ZeroKnowledgeFrom spec.Rel spec.prove spec.sim (spec.εStat εBadTape) spec.εPre spec.εPost := by
  refine spec.toFiberSpec.zeroKnowledgeFrom εBadTape fun x _ _ => ?_
  have h1 : spec.toFiberSpec.tapeDraw.mean (fun ρ =>
        (Draw.uniform R).prob (fun _ => ¬ spec.GoodTape x ρ)) =
      spec.tapeDraw.prob (fun ρ => ¬ spec.GoodTape x ρ) := by
    unfold tapeDraw Draw.prob
    exact spec.toFiberSpec.tapeDraw.mean_congr fun ρ _ => (Draw.uniform R).mean_const _
  exact h1.trans_le (hbad x)

/-- **End-to-End Two-Phase Adaptive ROM Zero Knowledge on `Chained.realOracles` (`zeroKnowledge`):** -/
theorem zeroKnowledge
    (spec : ChainedMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (εBadTape : ℝ)
    (hbad : ∀ x, spec.tapeDraw.prob (fun ρ => ¬ spec.GoodTape x ρ) ≤ εBadTape) :
    ZeroKnowledge spec.Rel spec.prove spec.sim (spec.εStat εBadTape) spec.εPre spec.εPost :=
  zeroKnowledge_of_zeroKnowledgeFrom (spec.zeroKnowledgeFrom εBadTape hbad)

end ChainedMultiStageSpec

/-- Pure protocol description for a multi-stage chained Fiat–Shamir + PoW + Merkle protocol
running on `Chained.realOracles` (zero proof obligations). -/
structure ChainedMultiStageProto (F : Type*) [Field F] [Fintype F]
    (Digest : Type) [Fintype Digest] [Nonempty Digest]
    (s : ℕ) (depth : Fin (s + 1) → ℕ) (Payload : Fin (s + 1) → Type)
    [∀ j, AddCommGroup (Payload j)] [∀ j, Module F (Payload j)]
    (K : Fin (s + 1) → ℕ)
    {Out : Type} (Block : Type) (SQ : SqueezeSpec Digest Out)
    (R Tr X WireSt : Type) {W : X → Type}
    [AddCommGroup R] [Module F R] [Fintype R]
    [AddCommGroup Tr] [Module F Tr] [Fintype Tr] where
  Rel : (x : X) → W x → Prop
  s₀ : Digest
  hK0 : 0 < K ⟨0, Nat.zero_lt_succ s⟩
  stepKind : (t : StageTag s K) → ChainedStepKind SQ
  defaultTape : StageTag s K → Out
  initWire : X → WireSt
  recordRoot : (j : Fin (s + 1)) → WireSt → Digest → WireSt
  updSqueeze : (t : StageTag s K) → WireSt → Out → WireSt
  updGrind : (t : StageTag s K) → WireSt → Option (ℕ × Out) → WireSt
  tr₀ : (x : X) → W x → (StageTag s K → Out) → Tr
  L_tr : X → (StageTag s K → Out) → R →ₗ[F] Tr
  base : (x : X) → W x → (StageTag s K → Out) → (j : Fin (s + 1)) → BitPath (depth j) → Payload j
  E : X → (StageTag s K → Out) → (j : Fin (s + 1)) → BitPath (depth j) → R →ₗ[F] Payload j
  S_open : X → (StageTag s K → Out) → (j : Fin (s + 1)) → BitPath (depth j) → Prop
  simOpen : X → (StageTag s K → Out) → Tr → (j : Fin (s + 1)) → BitPath (depth j) → Payload j
  blkReal : (x : X) → W x → R → (t : StageTag s K) → WireSt → (StageTag s K → Out) → ℕ → Block
  blkSim : X → Tr → (t : StageTag s K) → WireSt → (StageTag s K → Out) → ℕ → Block

namespace ChainedMultiStageProto

variable {F : Type*} [Field F] [Fintype F]
  {Digest : Type} [Fintype Digest] [Nonempty Digest]
  {s : ℕ} {depth : Fin (s + 1) → ℕ} {Payload : Fin (s + 1) → Type}
  [∀ j, AddCommGroup (Payload j)] [∀ j, Module F (Payload j)]
  {K : Fin (s + 1) → ℕ}
  {Out Block : Type} {SQ : SqueezeSpec Digest Out}
  {R Tr X WireSt : Type} {W : X → Type}
  [AddCommGroup R] [Module F R] [Fintype R]
  [AddCommGroup Tr] [Module F Tr] [Fintype Tr]

/-- Pure algebraic & causal zero-knowledge certificate for `P : ChainedMultiStageProto`. -/
structure IsZK (P : ChainedMultiStageProto F Digest s depth Payload K Block SQ R Tr X WireSt (W := W)) where
  GoodTape : X → (StageTag s K → Out) → Prop
  s_tr : X → (StageTag s K → Out) → Tr → R
  s_tr_right_inv : ∀ x ρ, GoodTape x ρ → ∀ tr, P.L_tr x ρ (s_tr x ρ tr) = tr
  base_causal : ∀ x w ρ₁ ρ₂ j, (∀ i : Fin (s + 1), i.val < j.val → ∀ k, ρ₁ ⟨i, k⟩ = ρ₂ ⟨i, k⟩) →
    P.base x w ρ₁ j = P.base x w ρ₂ j
  E_causal : ∀ x ρ₁ ρ₂ j, (∀ i : Fin (s + 1), i.val < j.val → ∀ k, ρ₁ ⟨i, k⟩ = ρ₂ ⟨i, k⟩) →
    P.E x ρ₁ j = P.E x ρ₂ j
  opened_determined : ∀ x w, P.Rel x w → ∀ ρ, GoodTape x ρ → ∀ r j p,
    P.S_open x ρ j p →
      P.base x w ρ j p + P.E x ρ j p r = P.simOpen x ρ (P.tr₀ x w ρ + P.L_tr x ρ r) j p
  blkReal_causal : ∀ x w r t st ρ₁ ρ₂ n,
    (∀ t', tagLt t' t → ρ₁ t' = ρ₂ t') → P.blkReal x w r t st ρ₁ n = P.blkReal x w r t st ρ₂ n
  blkReal_grind_inj : ∀ x w r t st ρ B Accept hpos hfail pNext hnn hp,
    P.stepKind t = .grind B Accept hpos hfail pNext hnn hp →
    ∀ a b, a < B → b < B → P.blkReal x w r t st ρ a = P.blkReal x w r t st ρ b → a = b
  blk_determined : ∀ x w, P.Rel x w → ∀ ρ, GoodTape x ρ → ∀ r t st n,
    P.blkReal x w r t st ρ n = P.blkSim x (P.tr₀ x w ρ + P.L_tr x ρ r) t st ρ n
  extractRoot : Block → Option Digest
  extractRoot_step0 : ∀ x w r root₀ ρ n,
    extractRoot (P.blkReal x w r ⟨⟨0, Nat.zero_lt_succ s⟩, ⟨0, P.hK0⟩⟩
      (P.recordRoot ⟨0, Nat.zero_lt_succ s⟩ (P.initWire x) root₀) ρ n) = some root₀
  stage0_nonvanishing : ∀ x p, ∃ v : R, P.E x P.defaultTape ⟨0, Nat.zero_lt_succ s⟩ p v ≠ 0
  unopened_nonvanishing : ∀ x ρ, GoodTape x ρ → ∀ j p, ¬ P.S_open x ρ j p →
    ∃ v ∈ LinearMap.ker (P.L_tr x ρ), P.E x ρ j p v ≠ 0

def toSpec (P : ChainedMultiStageProto F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (hzk : P.IsZK) :
    ChainedMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W) where
  Rel := P.Rel
  s₀ := P.s₀
  hK0 := P.hK0
  stepKind := P.stepKind
  defaultTape := P.defaultTape
  GoodTape := hzk.GoodTape
  initWire := P.initWire
  recordRoot := P.recordRoot
  updSqueeze := P.updSqueeze
  updGrind := P.updGrind
  tr₀ := P.tr₀
  L_tr := P.L_tr
  s_tr := hzk.s_tr
  s_tr_right_inv := hzk.s_tr_right_inv
  base := P.base
  E := P.E
  base_causal := hzk.base_causal
  E_causal := hzk.E_causal
  S_open := P.S_open
  simOpen := P.simOpen
  opened_determined := hzk.opened_determined
  blkReal := P.blkReal
  blkSim := P.blkSim
  blkReal_causal := hzk.blkReal_causal
  blkReal_grind_inj := hzk.blkReal_grind_inj
  blk_determined := hzk.blk_determined
  extractRoot := hzk.extractRoot
  extractRoot_step0 := hzk.extractRoot_step0
  stage0_nonvanishing := hzk.stage0_nonvanishing
  unopened_nonvanishing := hzk.unopened_nonvanishing

theorem zeroKnowledgeFrom
    (P : ChainedMultiStageProto F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (hzk : P.IsZK) (εBadTape : ℝ)
    (hbad : ∀ x, (P.toSpec hzk).tapeDraw.prob (fun ρ => ¬ hzk.GoodTape x ρ) ≤ εBadTape) :
    ZeroKnowledgeFrom P.Rel (P.toSpec hzk).prove (P.toSpec hzk).sim
      ((P.toSpec hzk).εStat εBadTape) (P.toSpec hzk).εPre (P.toSpec hzk).εPost :=
  (P.toSpec hzk).zeroKnowledgeFrom εBadTape hbad

theorem zeroKnowledge
    (P : ChainedMultiStageProto F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (hzk : P.IsZK) (εBadTape : ℝ)
    (hbad : ∀ x, (P.toSpec hzk).tapeDraw.prob (fun ρ => ¬ hzk.GoodTape x ρ) ≤ εBadTape) :
    ZeroKnowledge P.Rel (P.toSpec hzk).prove (P.toSpec hzk).sim
      ((P.toSpec hzk).εStat εBadTape) (P.toSpec hzk).εPre (P.toSpec hzk).εPost :=
  (P.toSpec hzk).zeroKnowledge εBadTape hbad

end ChainedMultiStageProto

/-! ## 10. Block-Triangular OTP + Multi-Stage Protocol (`TriangularMultiStageProto` & `.IsZK`)

Compiles a composed `(Inner + Outer)` multi-stage protocol where:
1. Randomness is `(p, r) : Pads × R` (`p` = inner / tail one-time pads, `r` = outer linear masks).
2. Transcript is `(ct, y) : Pads × Tr` with block-triangular structure
   `(encPad x w ρ p, tr₀ x w p ρ + L_tr x (encPad x w ρ p) ρ r)` — where `encPad x w ρ : Pads ≃ Pads`
   is any one-time pad or lower-triangular pad bijection (`otpEquiv`, `triangularOtpEquiv`), `tr₀`
   may depend **arbitrarily nonlinearly** on `p` (e.g., Beaver `p_A · p_B`, Frobenius squares
   `p_{F,i}²`, and outer terminal-tail products), and `L_tr` may depend on the public wire
   ciphertexts `ct = encPad x w ρ p`!
3. Stage-`j` Merkle leaves are `base x w p ρ j pos + E x ρ j pos r` (arbitrary causal dependence
   on `(w, p)`, affine in `r` alone).
4. **Zero re-proof of outer rank or Merkle hiding:** `TriangularMultiStageProto.IsZK` requires ONLY
   outer's `s_tr_right_inv`, `stage0_nonvanishing`, and `unopened_nonvanishing` on `R`! -/

structure TriangularMultiStageProto (F : Type*) [Field F] [Fintype F]
    (Digest : Type) [Fintype Digest] [Nonempty Digest]
    (s : ℕ) (depth : Fin (s + 1) → ℕ) (Payload : Fin (s + 1) → Type)
    [∀ j, AddCommGroup (Payload j)] [∀ j, Module F (Payload j)]
    (K : Fin (s + 1) → ℕ)
    {Out : Type} (Block : Type) (SQ : SqueezeSpec Digest Out)
    (Pads R Tr X WireSt : Type) {W : X → Type}
    [AddCommGroup Pads] [Module F Pads] [Fintype Pads]
    [AddCommGroup R] [Module F R] [Fintype R]
    [AddCommGroup Tr] [Module F Tr] [Fintype Tr] where
  Rel : (x : X) → W x → Prop
  s₀ : Digest
  hK0 : 0 < K ⟨0, Nat.zero_lt_succ s⟩
  stepKind : (t : StageTag s K) → ChainedStepKind SQ
  defaultTape : StageTag s K → Out
  initWire : X → WireSt
  recordRoot : (j : Fin (s + 1)) → WireSt → Digest → WireSt
  updSqueeze : (t : StageTag s K) → WireSt → Out → WireSt
  updGrind : (t : StageTag s K) → WireSt → Option (ℕ × Out) → WireSt
  /-- Bijective pad encryption `p ↦ ct` (`otpEquiv m₀` or `triangularOtpEquiv m₁ m₂`). -/
  encPad : (x : X) → W x → (StageTag s K → Out) → (Pads ≃ Pads)
  /-- Outer transcript offset `tr₀ x w p ρ : Tr` (may be nonlinear/quadratic in `p : Pads`). -/
  tr₀ : (x : X) → W x → Pads → (StageTag s K → Out) → Tr
  /-- Outer linear mask map `L_tr x ct ρ : R →ₗ[F] Tr` (may depend on public ciphertexts `ct`). -/
  L_tr : X → Pads → (StageTag s K → Out) → R →ₗ[F] Tr
  /-- Stage-`j` base leaf payload (may depend arbitrarily on `(w, p)`). -/
  base : (x : X) → W x → Pads → (StageTag s K → Out) → (j : Fin (s + 1)) → BitPath (depth j) → Payload j
  /-- Stage-`j` outer linear leaf mask map on `R` alone. -/
  E : X → (StageTag s K → Out) → (j : Fin (s + 1)) → BitPath (depth j) → R →ₗ[F] Payload j
  S_open : X → (StageTag s K → Out) → (j : Fin (s + 1)) → BitPath (depth j) → Prop
  simOpen : X → (StageTag s K → Out) → Pads × Tr → (j : Fin (s + 1)) → BitPath (depth j) → Payload j
  blkReal : (x : X) → W x → Pads × R → (t : StageTag s K) → WireSt → (StageTag s K → Out) → ℕ → Block
  blkSim : X → Pads × Tr → (t : StageTag s K) → WireSt → (StageTag s K → Out) → ℕ → Block

namespace TriangularMultiStageProto

variable {F : Type*} [Field F] [Fintype F]
  {Digest : Type} [Fintype Digest] [Nonempty Digest]
  {s : ℕ} {depth : Fin (s + 1) → ℕ} {Payload : Fin (s + 1) → Type}
  [∀ j, AddCommGroup (Payload j)] [∀ j, Module F (Payload j)]
  {K : Fin (s + 1) → ℕ}
  {Out Block : Type} {SQ : SqueezeSpec Digest Out}
  {Pads R Tr X WireSt : Type} {W : X → Type}
  [AddCommGroup Pads] [Module F Pads] [Fintype Pads]
  [AddCommGroup R] [Module F R] [Fintype R]
  [AddCommGroup Tr] [Module F Tr] [Fintype Tr]

/-- Transcript map `(p, r) ↦ (encPad p, tr₀ p + L_tr (encPad p) r)` of `P`. -/
def trOf (P : TriangularMultiStageProto F Digest s depth Payload K Block SQ Pads R Tr X WireSt (W := W))
    (x : X) (w : W x) (ρ : StageTag s K → Out) (pr : Pads × R) : Pads × Tr :=
  let ct := P.encPad x w ρ pr.1
  (ct, P.tr₀ x w pr.1 ρ + P.L_tr x ct ρ pr.2)

/-- Pure algebraic & causal zero-knowledge certificate for `P : TriangularMultiStageProto`:
requires ONLY outer surjectivity & non-vanishing on `R`! `GoodTape x ct ρ` may depend on the
public wire ciphertexts `ct = P.encPad x w ρ pad`. -/
structure IsZK (P : TriangularMultiStageProto F Digest s depth Payload K Block SQ Pads R Tr X WireSt (W := W)) where
  GoodTape : X → Pads → (StageTag s K → Out) → Prop
  s_tr : X → Pads → (StageTag s K → Out) → Tr → R
  s_tr_right_inv : ∀ x ct ρ, GoodTape x ct ρ → ∀ y, P.L_tr x ct ρ (s_tr x ct ρ y) = y
  base_causal : ∀ x w pad ρ₁ ρ₂ j, (∀ i : Fin (s + 1), i.val < j.val → ∀ k, ρ₁ ⟨i, k⟩ = ρ₂ ⟨i, k⟩) →
    P.base x w pad ρ₁ j = P.base x w pad ρ₂ j
  E_causal : ∀ x ρ₁ ρ₂ j, (∀ i : Fin (s + 1), i.val < j.val → ∀ k, ρ₁ ⟨i, k⟩ = ρ₂ ⟨i, k⟩) →
    P.E x ρ₁ j = P.E x ρ₂ j
  opened_determined : ∀ x w, P.Rel x w → ∀ ρ (pr : Pads × R),
    GoodTape x (P.encPad x w ρ pr.1) ρ → ∀ j p,
    P.S_open x ρ j p →
      P.base x w pr.1 ρ j p + P.E x ρ j p pr.2 = P.simOpen x ρ (P.trOf x w ρ pr) j p
  blkReal_causal : ∀ x w pr t st ρ₁ ρ₂ n,
    (∀ t', tagLt t' t → ρ₁ t' = ρ₂ t') → P.blkReal x w pr t st ρ₁ n = P.blkReal x w pr t st ρ₂ n
  blkReal_grind_inj : ∀ x w pr t st ρ B Accept hpos hfail pNext hnn hp,
    P.stepKind t = .grind B Accept hpos hfail pNext hnn hp →
    ∀ a b, a < B → b < B → P.blkReal x w pr t st ρ a = P.blkReal x w pr t st ρ b → a = b
  blk_determined : ∀ x w, P.Rel x w → ∀ ρ (pr : Pads × R),
    GoodTape x (P.encPad x w ρ pr.1) ρ → ∀ t st n,
    P.blkReal x w pr t st ρ n = P.blkSim x (P.trOf x w ρ pr) t st ρ n
  extractRoot : Block → Option Digest
  extractRoot_step0 : ∀ x w pr root₀ ρ n,
    extractRoot (P.blkReal x w pr ⟨⟨0, Nat.zero_lt_succ s⟩, ⟨0, P.hK0⟩⟩
      (P.recordRoot ⟨0, Nat.zero_lt_succ s⟩ (P.initWire x) root₀) ρ n) = some root₀
  stage0_nonvanishing : ∀ x p, ∃ v : R, P.E x P.defaultTape ⟨0, Nat.zero_lt_succ s⟩ p v ≠ 0
  unopened_nonvanishing : ∀ x ct ρ, GoodTape x ct ρ → ∀ j p, ¬ P.S_open x ρ j p →
    ∃ v ∈ LinearMap.ker (P.L_tr x ct ρ), P.E x ρ j p v ≠ 0

/-- Compiles `TriangularMultiStageProto` + `IsZK` directly into `FiberMultiStageSpec`. -/
def toFiberSpec (P : TriangularMultiStageProto F Digest s depth Payload K Block SQ Pads R Tr X WireSt (W := W))
    (hzk : P.IsZK) :
    FiberMultiStageSpec F Digest s depth Payload K Block SQ (Pads × R) (Pads × Tr) X WireSt (W := W) where
  Rel := P.Rel
  s₀ := P.s₀
  hK0 := P.hK0
  stepKind := P.stepKind
  defaultTape := P.defaultTape
  GoodRun := fun x cty ρ => hzk.GoodTape x cty.1 ρ
  fallbackMean := fun x w ρ pr f => (Draw.uniform Tr).mean (fun y => f (P.encPad x w ρ pr.1, y))
  fallbackMean_zero := fun _ _ _ _ => (Draw.uniform Tr).mean_const 0
  fallbackMean_unit := fun _ _ _ _ _ hf => draw_mean_unit (Draw.uniform Tr) fun y _ => hf (_, y)
  initWire := P.initWire
  recordRoot := P.recordRoot
  updSqueeze := P.updSqueeze
  updGrind := P.updGrind
  trOf := P.trOf
  V := fun x cty ρ => kerTri (Pads := Pads) (P.L_tr x cty.1 ρ)
  center := fun x w ρ cty =>
    let pad := (P.encPad x w ρ).symm cty.1
    (pad, hzk.s_tr x cty.1 ρ (cty.2 - P.tr₀ x w pad ρ))
  trOf_coset := fun x w _ ρ cty hGood v hv =>
    triangular_coset_eval_good (P.encPad x w ρ) (fun pad => P.tr₀ x w pad ρ)
      (fun ct => P.L_tr x ct ρ) (fun ct => hzk.s_tr x ct ρ)
      (fun ct hG => hzk.s_tr_right_inv x ct ρ hG) cty hGood hv
  disintegrate := fun x w _ ρ g f_bad =>
    triangular_surjection_good (fun ct => hzk.GoodTape x ct ρ)
      (P.encPad x w ρ) (fun pad => P.tr₀ x w pad ρ)
      (fun ct => P.L_tr x ct ρ) (fun ct => hzk.s_tr x ct ρ)
      (fun ct hG => hzk.s_tr_right_inv x ct ρ hG) g f_bad
  leaf := fun x w ρ j p pr => P.base x w pr.1 ρ j p + P.E x ρ j p pr.2
  leaf_causal := fun x w ρ₁ ρ₂ j hprev => by
    funext p pr
    rw [hzk.base_causal x w pr.1 ρ₁ ρ₂ j hprev, hzk.E_causal x ρ₁ ρ₂ j hprev]
  S_open := P.S_open
  simOpen := P.simOpen
  opened_determined := fun x w hRel ρ pr hGood j p hS =>
    hzk.opened_determined x w hRel ρ pr hGood j p hS
  blkReal := P.blkReal
  blkSim := P.blkSim
  blkReal_causal := hzk.blkReal_causal
  blkReal_grind_inj := hzk.blkReal_grind_inj
  blk_determined := fun x w hRel ρ pr hGood t st n =>
    hzk.blk_determined x w hRel ρ pr hGood t st n
  extractRoot := hzk.extractRoot
  extractRoot_step0 := hzk.extractRoot_step0
  stage0_leaf_guess := fun x w p₀ guess => by
    let j₀ : Fin (s + 1) := ⟨0, Nat.zero_lt_succ s⟩
    rw [uniform_prod_prob]
    refine ((Draw.uniform Pads).mean_mono fun pad _ => ?_).trans
      ((Draw.uniform Pads).mean_const (1 / (Fintype.card F : ℝ))).le
    have hne : ∃ v ∈ (⊤ : Submodule F R), P.E x P.defaultTape j₀ p₀ v ≠ 0 := by
      rcases hzk.stage0_nonvanishing x p₀ with ⟨v, hv⟩
      exact ⟨v, trivial, hv⟩
    have hprob : (Draw.uniform R).prob (fun r =>
          P.base x w pad P.defaultTape j₀ p₀ + P.E x P.defaultTape j₀ p₀ r = guess) =
        (uniformCoset (0 : R) (⊤ : Submodule F R)).prob (fun r =>
          P.base x w pad P.defaultTape j₀ p₀ + P.E x P.defaultTape j₀ p₀ r = guess) :=
      (mean_uniformCoset_top (F := F) (R := R) _).symm
    rw [hprob]
    exact residual_nonvanishing_prob_le (0 : R) (⊤ : Submodule F R)
      (P.E x P.defaultTape j₀ p₀) hne (P.base x w pad P.defaultTape j₀ p₀) guess
  unopened_leaf_guess := fun x w _ ρ cty hGood j p₀ hnotS guess => by
    let pad := (P.encPad x w ρ).symm cty.1
    let c₀ := hzk.s_tr x cty.1 ρ (cty.2 - P.tr₀ x w pad ρ)
    change (uniformCoset (pad, c₀) (kerTri (Pads := Pads) (P.L_tr x cty.1 ρ))).prob
        (fun pr => P.base x w pr.1 ρ j p₀ + P.E x ρ j p₀ pr.2 = guess) ≤
      1 / (Fintype.card F : ℝ)
    rw [prob_uniformCoset_kerTri (P.L_tr x cty.1 ρ) pad c₀]
    exact residual_nonvanishing_prob_le c₀ (LinearMap.ker (P.L_tr x cty.1 ρ))
      (P.E x ρ j p₀) (hzk.unopened_nonvanishing x cty.1 ρ hGood j p₀ hnotS)
      (P.base x w pad ρ j p₀) guess

theorem zeroKnowledgeFrom
    (P : TriangularMultiStageProto F Digest s depth Payload K Block SQ Pads R Tr X WireSt (W := W))
    (hzk : P.IsZK) (εBadTape : ℝ)
    (hbad : ∀ x ct, (P.toFiberSpec hzk).tapeDraw.prob (fun ρ => ¬ hzk.GoodTape x ct ρ) ≤ εBadTape) :
    ZeroKnowledgeFrom P.Rel (P.toFiberSpec hzk).prove (P.toFiberSpec hzk).sim
      ((P.toFiberSpec hzk).εStat εBadTape) (P.toFiberSpec hzk).εPre (P.toFiberSpec hzk).εPost := by
  refine (P.toFiberSpec hzk).zeroKnowledgeFrom εBadTape fun x w _ => ?_
  have h1 : (P.toFiberSpec hzk).tapeDraw.mean (fun ρ =>
        (Draw.uniform (Pads × R)).prob (fun pr => ¬ hzk.GoodTape x (P.encPad x w ρ pr.1) ρ)) =
      (Draw.uniform Pads).mean (fun ct =>
        (P.toFiberSpec hzk).tapeDraw.prob (fun ρ => ¬ hzk.GoodTape x ct ρ)) := by
    have hrew : ∀ ρ,
        (Draw.uniform (Pads × R)).prob (fun pr => ¬ hzk.GoodTape x (P.encPad x w ρ pr.1) ρ) =
          (Draw.uniform Pads).prob (fun ct => ¬ hzk.GoodTape x ct ρ) :=
      fun ρ => triangular_bad_prob_eq (fun ct => ¬ hzk.GoodTape x ct ρ) (P.encPad x w ρ)
    simp_rw [hrew]
    unfold Draw.prob
    exact Draw.mean_comm _ _ _
  change ((P.toFiberSpec hzk).tapeDraw.mean fun ρ =>
      (Draw.uniform (Pads × R)).prob fun pr => ¬ hzk.GoodTape x (P.encPad x w ρ pr.1) ρ) ≤ εBadTape
  rw [h1]
  exact ((Draw.uniform Pads).mean_mono fun ct _ => hbad x ct).trans_eq
    ((Draw.uniform Pads).mean_const εBadTape)

theorem zeroKnowledge
    (P : TriangularMultiStageProto F Digest s depth Payload K Block SQ Pads R Tr X WireSt (W := W))
    (hzk : P.IsZK) (εBadTape : ℝ)
    (hbad : ∀ x ct, (P.toFiberSpec hzk).tapeDraw.prob (fun ρ => ¬ hzk.GoodTape x ct ρ) ≤ εBadTape) :
    ZeroKnowledge P.Rel (P.toFiberSpec hzk).prove (P.toFiberSpec hzk).sim
      ((P.toFiberSpec hzk).εStat εBadTape) (P.toFiberSpec hzk).εPre (P.toFiberSpec hzk).εPost :=
  zeroKnowledge_of_zeroKnowledgeFrom (P.zeroKnowledgeFrom hzk εBadTape hbad)

end TriangularMultiStageProto

end ChainedMultiStage

end
end Drift.LinearZK
