import Drift.Core.Spec.Protocol
import Drift.Core.SoundSpec

/-!
# Overlap-Capable Chained Sponge Compiler & Direct `CleanSeed` Soundness (`Drift.Core.Chained`)

Compiles any high-level `Interact Base α` protocol + `SoundCert` directly to **one shared
chained Fiat–Shamir oracle** `.fs : (Digest × Block) → Out` on `Chained.realOracles Base Block SQ`
(matching `Drift.LinearZK.MultiStage`'s exact `Oracles` instance, with **zero** round labels,
**zero** ideal per-step oracles, and **zero** order-cleanliness scaffolding):

1. **Overlap-Capable `SqueezeSpec Digest Out` (`uniformId`, `uniformProd`, `ofUniformEquiv`):**
   Challenges, PoW tags, and nonces may read **any** projection of `Out` (overlapping or disjoint
   from `nextState : Out → Digest`, e.g., `768b → 512b` BLAKE3 chaining).
2. **Direct `CleanSeed` Sponge Tree Soundness (`AtomicPlan`, `AtomicCert`, `atomic_sound_at_seed`):**
   On any log `ℓR` satisfying `Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ) ℓR`, `.fs`
   edges form an acyclic forest where `s₀` has in-degree `0`, every digest has in-degree `≤ 1`,
   and every fresh `.fs` output has out-degree `0` — eliminating out-of-order sponge attacks
   completely and bounding total soundness drift by `N_fs * rateFS`!
3. **High-Level `SpongePlan` Handler (`bind`, `loop`, `dloop`, `reindex`):**
   Defined by structural recursion on `Interact Base α` (with flat `Proof` types via `Equiv`),
   supporting `(L + 1)`-block message absorption, `(S + 1)`-block continuation squeezes (paying
   `0` error on continuation calls via Doob conditional expectation), and PoW scaling (`scale ≤ 1`),
   compiling directly to `KnowledgeSound`, `AdaptiveKnowledgeSound`, `Sound`, and `AdaptiveSound`!
-/

namespace Drift.Core

open Finset
open scoped BigOperators Classical

noncomputable section

/-! ## 1. Sequential Product Draws (`Draw.vec`) -/

namespace Draw

/-- `k`-fold independent product distribution on `Fin k → Ω`. -/
def vec {Ω : Type*} : (k : ℕ) → Draw Ω → Draw (Fin k → Ω)
  | 0, _ => Draw.pure Fin.elim0
  | k + 1, d => d.bind (fun head => (vec k d).map (fun tail => Fin.cons head tail))

@[simp] theorem mean_vec_zero {Ω : Type*} (d : Draw Ω) (f : (Fin 0 → Ω) → ℝ) :
    (vec 0 d).mean f = f Fin.elim0 := by
  simp [vec]

@[simp] theorem mean_vec_succ {Ω : Type*} (k : ℕ) (d : Draw Ω) (f : (Fin (k + 1) → Ω) → ℝ) :
    (vec (k + 1) d).mean f =
      d.mean (fun head => (vec k d).mean (fun tail => f (Fin.cons head tail))) := by
  simp [vec]

end Draw

namespace Chained

/-! ## 2. Overlap-Capable `SqueezeSpec` & `realOracles` / `realHash` -/

/-- Specification of a chained Fiat–Shamir output distribution `dist : Draw Out` together with
its chaining-state projection `nextState : Out → Digest` and collision cap `pState`. -/
structure SqueezeSpec (Digest Out : Type) where
  dist : Draw Out
  nextState : Out → Digest
  pState : ℝ
  pState_nonneg : 0 ≤ pState
  state_prob_le : ∀ d : Digest, dist.prob (fun y => nextState y = d) ≤ pState

namespace SqueezeSpec

/-- Standard narrow compression (`Out = Digest`, uniform on `Digest`, `pState = |Digest|⁻¹`). -/
def uniformId (Digest : Type) [Fintype Digest] [Nonempty Digest] :
    SqueezeSpec Digest Digest where
  dist := Draw.uniform Digest
  nextState := id
  pState := (Fintype.card Digest : ℝ)⁻¹
  pState_nonneg := by positivity
  state_prob_le d := by
    have h := (Draw.uniform Digest).prob_eq_pmf d
    rw [Draw.pmf_uniform] at h
    exact h.le

/-- Wide product output `Out = Digest × Extra` (`nextState = Prod.fst`, `pState = |Digest|⁻¹`). -/
def uniformProd (Digest Extra : Type) [Fintype Digest] [Nonempty Digest]
    [Fintype Extra] [Nonempty Extra] :
    SqueezeSpec Digest (Digest × Extra) where
  dist := Draw.uniform (Digest × Extra)
  nextState := Prod.fst
  pState := (Fintype.card Digest : ℝ)⁻¹
  pState_nonneg := by positivity
  state_prob_le d := (Draw.prob_uniform_fst d).le

/-- Wide output `Out` equipped with any bijection `e : Out ≃ Digest × Extra`
(e.g., `BitVec 512 ≃ BitVec 256 × BitVec 256` for BLAKE3 `768b → 512b`). -/
def ofUniformEquiv {Digest Extra Out : Type}
    [Fintype Digest] [Nonempty Digest] [Fintype Extra] [Nonempty Extra]
    [Fintype Out] [Nonempty Out] (e : Out ≃ Digest × Extra) :
    SqueezeSpec Digest Out where
  dist := Draw.uniform Out
  nextState y := (e y).1
  pState := (Fintype.card Digest : ℝ)⁻¹
  pState_nonneg := by positivity
  state_prob_le d := by
    have hcard : Fintype.card Out = Fintype.card Digest * Fintype.card Extra := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    rw [← Draw.prob_uniform_fst (Ω := Digest) (Ω' := Extra) d]
    unfold Draw.prob Draw.mean Draw.uniform
    have hsum : ∑ x : Out, (Fintype.card Out : ℝ)⁻¹ * (if (e x).1 = d then (1 : ℝ) else 0) =
        ∑ p : Digest × Extra,
          (Fintype.card (Digest × Extra) : ℝ)⁻¹ * (if p.1 = d then (1 : ℝ) else 0) := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      rw [Fintype.card_prod]
      push_cast [hcard]
      rfl
    exact hsum.le

end SqueezeSpec

/-- Real oracle index family: base oracles `Base.Idx` plus **one** shared chained FS oracle `.fs`. -/
inductive RealIdx (BaseIdx : Type) : Type where
  | base (i : BaseIdx) : RealIdx BaseIdx
  | fs : RealIdx BaseIdx
  deriving DecidableEq

/-- **Concrete Single-Oracle Chained ROM:** `Base` oracles + ONE shared chained oracle
`.fs : (Digest × Block) → Out` distributed according to `SQ.dist`. -/
abbrev realOracles {Digest Out : Type} (Base : Oracles) (Block : Type)
    (SQ : SqueezeSpec Digest Out) : Oracles where
  Idx := RealIdx Base.Idx
  In
    | .base i => Base.In i
    | .fs => Digest × Block
  Out
    | .base i => Base.Out i
    | .fs => Out
  dist
    | .base i, x => Base.dist i x
    | .fs, _ => SQ.dist

/-- Extend `BaseH : DigestHash Base Digest` to `realOracles`, marking `.fs` as a hash oracle with
`outDigest := SQ.nextState` and `refs .fs (cv, blk) := insert cv (blockRefs blk)`. -/
def realHash {Base : Oracles} {Digest Block Out : Type}
    (BaseH : DigestHash Base Digest) (blockRefs : Block → Finset Digest)
    (SQ : SqueezeSpec Digest Out) :
    DigestHash (realOracles Base Block SQ) Digest where
  IsHash
    | .base i => BaseH.IsHash i
    | .fs => True
  outDigest
    | .base i, hi, y => BaseH.outDigest i hi y
    | .fs, _, out => SQ.nextState out
  refs
    | .base i, k => BaseH.refs i k
    | .fs, (cv, blk) => insert cv (blockRefs blk)
  pMax := max BaseH.pMax SQ.pState
  pMax_nonneg := le_max_of_le_left BaseH.pMax_nonneg
  digest_prob_le
    | .base i, hi, k, d => (BaseH.digest_prob_le i hi k d).trans (le_max_left _ _)
    | .fs, _, _, d => (SQ.state_prob_le d).trans (le_max_right _ _)

theorem realHash_hMax {Base : Oracles} {Digest Block Out : Type}
    (BaseH : DigestHash Base Digest) (blockRefs : Block → Finset Digest)
    (SQ : SqueezeSpec Digest Out) {hMax : ℕ}
    (hBase : ∀ i, BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ hMax)
    (hBlk : ∀ blk, 1 + (blockRefs blk).card ≤ hMax) :
    ∀ i, (realHash BaseH blockRefs SQ).IsHash i → ∀ k,
      ((realHash BaseH blockRefs SQ).refs i k).card ≤ hMax := by
  intro i hi k
  cases i with
  | base b => exact hBase b hi k
  | fs =>
      rcases k with ⟨cv, blk⟩
      dsimp [realHash]
      exact (Finset.card_insert_le cv (blockRefs blk)).trans (by linarith [hBlk blk])

theorem realHash_rMax {Base : Oracles} {Digest Block Out : Type}
    (BaseH : DigestHash Base Digest) (blockRefs : Block → Finset Digest)
    (SQ : SqueezeSpec Digest Out) {rMax : ℕ}
    (hOther : ∀ i, ¬ BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ rMax) :
    ∀ i, ¬ (realHash BaseH blockRefs SQ).IsHash i → ∀ k,
      ((realHash BaseH blockRefs SQ).refs i k).card ≤ rMax := by
  intro i hnh k
  cases i with
  | base b => exact hOther b hnh k
  | fs => exact False.elim (hnh trivial)

/-- Closed-form ROM soundness error bound on `ℓR : Log (realOracles Base Block SQ)` combining
per-`.fs`-query soundness loss `rateFS` with `CleanSeed` hash/sponge collision probability! -/
def spongeError {Base : Oracles} {Digest Block Out : Type}
    (BaseH : DigestHash Base Digest) (blockRefs : Block → Finset Digest)
    (SQ : SqueezeSpec Digest Out) (hMax rMax : ℕ) (rateFS : ℝ)
    (ℓR : Log (realOracles Base Block SQ)) : ℝ :=
  let H := realHash BaseH blockRefs SQ
  (Log.freshCount (O := realOracles Base Block SQ) .fs ℓR : ℝ) * rateFS +
    Merkle.collisionBound H hMax rMax ℓR +
    (Merkle.hashCount H ℓR : ℝ) * H.pMax

/-! ## 3. Base-Log Projection (`projBase`) & `Clean` / `VAlgo` Compatibility -/

section BaseProj

variable {Base : Oracles} {Digest Block Out : Type} {SQ : SqueezeSpec Digest Out}

/-- Canonical oracle embedding `Base → realOracles Base Block SQ`. -/
def baseHom (Base : Oracles) (Block : Type) (SQ : SqueezeSpec Digest Out) :
    Oracles.Hom Base (realOracles Base Block SQ) where
  mapIdx := RealIdx.base
  mapIn _ x := x
  mapOut _ y := y

/-- Project `.base` entries out of a `realOracles` query log. -/
def projBase : Log (realOracles Base Block SQ) → Log Base
  | [] => []
  | Entry.mk (.base i) x y :: rest => Entry.mk i x y :: projBase rest
  | Entry.mk .fs _ _ :: rest => projBase rest

@[simp] theorem projBase_nil : projBase ([] : Log (realOracles Base Block SQ)) = [] := rfl

theorem projBase_append (ℓ₁ ℓ₂ : Log (realOracles Base Block SQ)) :
    projBase (ℓ₁ ++ ℓ₂) = projBase ℓ₁ ++ projBase ℓ₂ := by
  induction ℓ₁ with
  | nil => rfl
  | cons e _ ih =>
      rcases e with ⟨i | _, x, y⟩ <;> simp [projBase, ih]

@[simp] theorem projBase_snoc_base (ℓR : Log (realOracles Base Block SQ))
    (i : Base.Idx) (x : Base.In i) (y : Base.Out i) :
    projBase (Log.snoc ℓR (.base i) x y) = Log.snoc (projBase ℓR) i x y := by
  simp [Log.snoc, projBase_append, projBase]

@[simp] theorem projBase_snoc_fs (ℓR : Log (realOracles Base Block SQ))
    (k : Digest × Block) (out : Out) :
    projBase (Log.snoc ℓR .fs k out) = projBase ℓR := by
  simp [Log.snoc, projBase_append, projBase]

theorem lookup_projBase (ℓR : Log (realOracles Base Block SQ)) (i : Base.Idx) (x : Base.In i) :
    Log.lookup (projBase ℓR) i x = Log.lookup ℓR (.base i) x := by
  induction ℓR with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨j | _, x', y'⟩
      · change Log.lookup (Entry.mk j x' y' :: projBase rest) i x =
            Log.lookup ((Entry.mk (.base j) x' y' : Entry (realOracles Base Block SQ)) :: rest)
              (.base i) x
        simp only [Log.lookup]
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceDIte]
          let x'' : Base.In j := x'
          change (if x'' = x then some y' else Log.lookup (projBase rest) j x) =
            (if x'' = x then some y' else Log.lookup rest (.base j) x)
          by_cases hx : x'' = x
          · simp [hx]
          · simp [hx, ih]
        · have hj' : (RealIdx.base j : RealIdx Base.Idx) ≠ .base i := fun h => hj (RealIdx.base.inj h)
          simp [hj, hj', ih]
      · change Log.lookup (projBase rest) i x =
            Log.lookup ((Entry.mk .fs x' y' : Entry (realOracles Base Block SQ)) :: rest) (.base i) x
        have hj' : (RealIdx.fs : RealIdx Base.Idx) ≠ .base i := by rintro ⟨⟩
        simp [Log.lookup, hj', ih]

theorem runOnLog_liftBase {α : Type} (ℓR : Log (realOracles Base Block SQ)) (v : VAlgo Base α) :
    Log.runOnLog ℓR (VAlgo.lift (baseHom Base Block SQ) v) = Log.runOnLog (projBase ℓR) v := by
  induction v with
  | pure _ => rfl
  | query i x k ih =>
      simp only [VAlgo.lift, baseHom, Log.runOnLog, lookup_projBase]
      cases Log.lookup ℓR (.base i) x with
      | none => rfl
      | some y => exact ih y

private theorem mem_map_entryKey_projBase (ℓR : Log (realOracles Base Block SQ))
    (k : Oracles.Key Base) :
    k ∈ (projBase ℓR).map Log.entryKey →
      (⟨.base k.1, k.2⟩ : Oracles.Key (realOracles Base Block SQ)) ∈ ℓR.map Log.entryKey := by
  induction ℓR with
  | nil => intro h; cases h
  | cons e rest ih =>
      rcases e with ⟨j | _, x, y⟩
      · simp only [projBase, List.map_cons, List.mem_cons, Log.entryKey]
        rintro (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (ih h)
      · simp only [projBase, List.map_cons, List.mem_cons]
        exact fun h => Or.inr (ih h)

theorem nodupKeys_projBase {ℓR : Log (realOracles Base Block SQ)} (hnd : Log.NodupKeys ℓR) :
    Log.NodupKeys (projBase ℓR) := by
  induction ℓR with
  | nil => exact Log.nodupKeys_nil
  | cons e rest ih =>
      simp only [Log.NodupKeys, List.map_cons, List.nodup_cons] at hnd
      rcases e with ⟨i | _, x, y⟩
      · simp only [projBase, Log.NodupKeys, List.map_cons, List.nodup_cons]
        exact ⟨fun hmem => hnd.1 (mem_map_entryKey_projBase rest ⟨i, x⟩ hmem), ih hnd.2⟩
      · exact ih hnd.2

theorem seen_projBase_subset (BaseH : DigestHash Base Digest)
    (blockRefs : Block → Finset Digest) (ℓR : Log (realOracles Base Block SQ)) :
    Merkle.seen BaseH (projBase ℓR) ⊆ Merkle.seen (realHash BaseH blockRefs SQ) ℓR := by
  induction ℓR with
  | nil => exact Subset.rfl
  | cons e rest ih =>
      rcases e with ⟨i | _, x, y⟩
      · simp only [projBase, Merkle.seen]
        refine Finset.union_subset_union ?_ ih
        unfold Merkle.entryDigests realHash
        split_ifs <;> exact Subset.rfl
      · simp only [projBase, Merkle.seen]
        exact ih.trans Finset.subset_union_right

theorem clean_projBase (BaseH : DigestHash Base Digest)
    (blockRefs : Block → Finset Digest) {ℓR : Log (realOracles Base Block SQ)}
    (hcl : Merkle.Clean (realHash BaseH blockRefs SQ) ℓR) :
    Merkle.Clean BaseH (projBase ℓR) := by
  induction ℓR using List.reverseRecOn with
  | nil => trivial
  | append_singleton pref e ih =>
      rcases e with ⟨i | _, x, y⟩
      · rw [show pref ++ [Entry.mk (O := realOracles Base Block SQ) (.base i) x y] =
            Log.snoc pref (.base i) x y from rfl] at hcl ⊢
        rw [projBase_snoc_base]
        have ⟨hcl_pref, hstep⟩ := (Merkle.clean_snoc _ pref (.base i) x y).mp hcl
        refine (Merkle.clean_snoc BaseH (projBase pref) i x y).mpr ⟨ih hcl_pref, fun hi hmem => ?_⟩
        apply hstep hi
        exact Finset.union_subset_union (seen_projBase_subset BaseH blockRefs pref) Subset.rfl hmem
      · rw [show pref ++ [Entry.mk (O := realOracles Base Block SQ) .fs x y] =
            Log.snoc pref .fs x y from rfl] at hcl ⊢
        rw [projBase_snoc_fs]
        exact ih ((Merkle.clean_snoc _ pref .fs x y).mp hcl).1

theorem cleanStepAvoiding_of_base_snoc (BaseH : DigestHash Base Digest)
    (blockRefs : Block → Finset Digest) {roots : Finset Digest}
    {ℓR : Log (realOracles Base Block SQ)} {i : Base.Idx} {x : Base.In i} {y : Base.Out i}
    (hnd : Log.NodupKeys ℓR)
    (hlook : Log.lookup ℓR (.base i) x = none)
    (hroots : roots ⊆ Merkle.seen (realHash BaseH blockRefs SQ) ℓR)
    (hcl' : Merkle.Clean (realHash BaseH blockRefs SQ) (Log.snoc ℓR (.base i) x y)) :
    CleanStepAvoiding BaseH roots (projBase ℓR) i x y := by
  refine ⟨nodupKeys_projBase hnd, by rwa [lookup_projBase],
    by simpa [projBase_snoc_base] using clean_projBase BaseH blockRefs hcl', fun hi hmem => ?_⟩
  have hstep := ((Merkle.clean_snoc _ ℓR (.base i) x y).mp hcl').2
  exact hstep hi (Finset.mem_union_left _ (hroots hmem))

end BaseProj

/-! ## 4. Forest Structure of `.fs` Edges Under `Merkle.Clean` -/

section Forest

variable {Base : Oracles} {Digest Block Out : Type} {SQ : SqueezeSpec Digest Out}

/-- Directed `.fs` transition edge in `ℓR`: `(u, blk) ↦ out` with `SQ.nextState out = v`. -/
def FsEdge (ℓR : Log (realOracles Base Block SQ)) (u v : Digest) : Prop :=
  ∃ blk out, Entry.mk (O := realOracles Base Block SQ) .fs (u, blk) out ∈ ℓR ∧ SQ.nextState out = v

/-- Reflexive-transitive `.fs` reachability in `ℓR`. -/
abbrev FsReach (ℓR : Log (realOracles Base Block SQ)) : Digest → Digest → Prop :=
  Relation.ReflTransGen (FsEdge ℓR)

/-- Non-empty (≥ 1 step) `.fs` reachability in `ℓR`. -/
abbrev FsReachPlus (ℓR : Log (realOracles Base Block SQ)) : Digest → Digest → Prop :=
  Relation.TransGen (FsEdge ℓR)

private theorem fsEdge_mem_seen (BaseH : DigestHash Base Digest)
    (blockRefs : Block → Finset Digest) {ℓR : Log (realOracles Base Block SQ)} {u v : Digest}
    (h : FsEdge ℓR u v) :
    u ∈ Merkle.seen (realHash BaseH blockRefs SQ) ℓR ∧
      v ∈ Merkle.seen (realHash BaseH blockRefs SQ) ℓR := by
  rcases h with ⟨blk, out, hmem, rfl⟩
  refine ⟨(Merkle.mem_seen_iff _ ℓR u).mpr ⟨_, hmem, ?_⟩,
    (Merkle.mem_seen_iff _ ℓR _).mpr ⟨_, hmem, ?_⟩⟩
  · simp [Merkle.entryDigests, realHash]
  · simp [Merkle.entryDigests, realHash]

private theorem fsReachPlus_mem_seen (BaseH : DigestHash Base Digest)
    (blockRefs : Block → Finset Digest) {ℓR : Log (realOracles Base Block SQ)} {u v : Digest}
    (h : FsReachPlus ℓR u v) :
    u ∈ Merkle.seen (realHash BaseH blockRefs SQ) ℓR ∧
      v ∈ Merkle.seen (realHash BaseH blockRefs SQ) ℓR := by
  induction h with
  | single he => exact fsEdge_mem_seen BaseH blockRefs he
  | tail hprev he ih => exact ⟨ih.1, (fsEdge_mem_seen BaseH blockRefs he).2⟩

/-- Any newly squeezed state `d' := SQ.nextState out` on a clean fresh `.fs` step has **zero**
outgoing `.fs` edges in `snoc ℓR .fs (cv_q, blk_q) out`! -/
theorem clean_fs_new_no_outgoing (BaseH : DigestHash Base Digest)
    (blockRefs : Block → Finset Digest) {ℓR : Log (realOracles Base Block SQ)}
    {cv_q : Digest} {blk_q : Block} {out : Out}
    (hcl' : Merkle.Clean (realHash BaseH blockRefs SQ) (Log.snoc ℓR .fs (cv_q, blk_q) out)) :
    ∀ blk : Block,
      Log.lookup (Log.snoc ℓR .fs (cv_q, blk_q) out) .fs (SQ.nextState out, blk) = none := by
  have hstep := ((Merkle.clean_snoc _ ℓR .fs (cv_q, blk_q) out).mp hcl').2 trivial
  intro blk
  rw [Log.lookup_eq_none_iff]
  intro out' hmem
  rcases List.mem_append.mp hmem with hold | hsing
  · have hseen : SQ.nextState out ∈ Merkle.seen (realHash BaseH blockRefs SQ) ℓR :=
      (fsEdge_mem_seen BaseH blockRefs ⟨blk, out', hold, rfl⟩).1
    exact hstep (Finset.mem_union_left _ hseen)
  · simp only [List.mem_singleton] at hsing
    have heq : (cv_q, blk_q) = (SQ.nextState out, blk) := by
      cases hsing; rfl
    have hcv : SQ.nextState out = cv_q := (Prod.mk.inj heq).1.symm
    exact hstep (Finset.mem_union_right _ (by simp [realHash, hcv]))

/-- **Acyclicity of `.fs` on `Clean` logs:** no state can reach itself in `≥ 1` `.fs` steps! -/
theorem clean_fsReachPlus_irrefl (BaseH : DigestHash Base Digest)
    (blockRefs : Block → Finset Digest) {ℓR : Log (realOracles Base Block SQ)}
    (hcl : Merkle.Clean (realHash BaseH blockRefs SQ) ℓR) :
    ∀ {u v : Digest}, FsReachPlus ℓR u v → u ≠ v := by
  induction ℓR using List.reverseRecOn with
  | nil =>
      intro u v h
      cases h with
      | single he => rcases he with ⟨_, _, hm, _⟩; cases hm
      | tail _ he => rcases he with ⟨_, _, hm, _⟩; cases hm
  | append_singleton pref e ih =>
      rcases e with ⟨idx, inp, out⟩
      rw [show pref ++ [Entry.mk idx inp out] = Log.snoc pref idx inp out from rfl] at hcl ⊢
      have ⟨hcl_pref, hstep⟩ := (Merkle.clean_snoc _ pref idx inp out).mp hcl
      cases idx with
      | base b =>
          have hsame : ∀ x y, FsEdge (Log.snoc pref (.base b) inp out) x y ↔ FsEdge pref x y := by
            intro x y; unfold FsEdge Log.snoc
            simp only [List.mem_append, List.mem_singleton]
            constructor
            · rintro ⟨blk, o, hm | hs, rfl⟩
              · exact ⟨blk, o, hm, rfl⟩
              · cases hs
            · rintro ⟨blk, o, hm, rfl⟩
              exact ⟨blk, o, Or.inl hm, rfl⟩
          intro u v hplus
          have hp : FsReachPlus pref u v := by
            induction hplus with
            | single he => exact .single ((hsame _ _).mp he)
            | tail _ he ihp => exact .tail ihp ((hsame _ _).mp he)
          exact ih hcl_pref hp
      | fs =>
          rcases inp with ⟨cv_q, blk_q⟩
          have hno_out := clean_fs_new_no_outgoing BaseH blockRefs hcl
          have hnot_edge_from_new : ∀ w,
              ¬ FsEdge (Log.snoc pref .fs (cv_q, blk_q) out) (SQ.nextState out) w := by
            rintro w ⟨blk, o, hmem, _⟩
            exact Log.lookup_eq_none_iff.mp (hno_out blk) o hmem
          -- Every path in `snoc` either stays wholly in `pref` or ends at `SQ.nextState out`!
          have hsplit : ∀ {a b}, FsReachPlus (Log.snoc pref .fs (cv_q, blk_q) out) a b →
              FsReachPlus pref a b ∨
                (b = SQ.nextState out ∧
                  a ∈ Merkle.seen (realHash BaseH blockRefs SQ) pref ∪
                    (realHash BaseH blockRefs SQ).refs .fs (cv_q, blk_q)) := by
            intro a b hp
            induction hp with
            | single he =>
                rcases he with ⟨blk, o, hmem, rfl⟩
                rcases List.mem_append.mp hmem with hold | hsing
                · exact Or.inl (.single ⟨blk, o, hold, rfl⟩)
                · simp only [List.mem_singleton] at hsing
                  cases hsing
                  exact Or.inr ⟨rfl, Finset.mem_union_right _ (by simp [realHash])⟩
            | tail hprev he ihp =>
                rcases ihp with hprev_old | ⟨hb_eq, _⟩
                · rcases he with ⟨blk, o, hmem, rfl⟩
                  rcases List.mem_append.mp hmem with hold | hsing
                  · exact Or.inl (.tail hprev_old ⟨blk, o, hold, rfl⟩)
                  · simp only [List.mem_singleton] at hsing
                    cases hsing
                    have ha_seen := (fsReachPlus_mem_seen BaseH blockRefs hprev_old).1
                    exact Or.inr ⟨rfl, Finset.mem_union_left _ ha_seen⟩
                · exact False.elim (hnot_edge_from_new _ (hb_eq ▸ he))
          intro u v hp
          rcases hsplit hp with hold | ⟨rfl, hu_mem⟩
          · exact ih hcl_pref hold
          · intro heq
            have hmem : SQ.nextState out ∈
                Merkle.seen (realHash BaseH blockRefs SQ) pref ∪
                  (realHash BaseH blockRefs SQ).refs .fs (cv_q, blk_q) :=
              heq ▸ hu_mem
            exact hstep trivial hmem

private theorem fsEdge_reach_plus {ℓR : Log (realOracles Base Block SQ)} {a b c : Digest}
    (hab : FsEdge ℓR a b) (hbc : FsReach ℓR b c) : FsReachPlus ℓR a c := by
  induction hbc with
  | refl => exact .single hab
  | tail _ hcd ih => exact .tail ih hcd

/-- **Unique Incoming `.fs` Edge on `Clean` Logs:** -/
theorem clean_fs_unique_in (BaseH : DigestHash Base Digest)
    (blockRefs : Block → Finset Digest) {ℓR : Log (realOracles Base Block SQ)}
    (hcl : Merkle.Clean (realHash BaseH blockRefs SQ) ℓR)
    {u₁ u₂ : Digest} {b₁ b₂ : Block} {o₁ o₂ : Out}
    (h₁ : Entry.mk (O := realOracles Base Block SQ) .fs (u₁, b₁) o₁ ∈ ℓR)
    (h₂ : Entry.mk (O := realOracles Base Block SQ) .fs (u₂, b₂) o₂ ∈ ℓR)
    (heq : SQ.nextState o₁ = SQ.nextState o₂) :
    u₁ = u₂ ∧ b₁ = b₂ ∧ o₁ = o₂ := by
  have hp₁ := Merkle.clean_lookupPreimage_of_mem (realHash BaseH blockRefs SQ) hcl h₁ trivial
  have hp₂ := Merkle.clean_lookupPreimage_of_mem (realHash BaseH blockRefs SQ) hcl h₂ trivial
  dsimp [realHash] at hp₁ hp₂
  rw [heq, hp₂] at hp₁
  injection hp₁ with he
  injection he with _ h_in h_out
  rcases Prod.mk.inj h_in.symm with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, h_out.symm⟩

/-- **Subtree Disjointness on `Clean` Logs:**
two distinct `.fs` edges `(cv, b₁) ↦ o₁` and `(cv, b₂) ↦ o₂` (`b₁ ≠ b₂`) from the same `cv`
have strictly disjoint `FsReach` subtrees! -/
theorem clean_fsReach_disjoint_children (BaseH : DigestHash Base Digest)
    (blockRefs : Block → Finset Digest) {ℓR : Log (realOracles Base Block SQ)}
    (hcl : Merkle.Clean (realHash BaseH blockRefs SQ) ℓR)
    {cv : Digest} {b₁ b₂ : Block} {o₁ o₂ : Out} (hb : b₁ ≠ b₂)
    (h₁ : Entry.mk (O := realOracles Base Block SQ) .fs (cv, b₁) o₁ ∈ ℓR)
    (h₂ : Entry.mk (O := realOracles Base Block SQ) .fs (cv, b₂) o₂ ∈ ℓR)
    {d : Digest}
    (hr₁ : FsReach ℓR (SQ.nextState o₁) d)
    (hr₂ : FsReach ℓR (SQ.nextState o₂) d) : False := by
  induction hr₁ with
  | refl =>
      rcases Relation.ReflTransGen.cases_tail hr₂ with heq | ⟨u, hu_reach, blk, out, hm, hout⟩
      · exact hb (clean_fs_unique_in BaseH blockRefs hcl h₁ h₂ heq).2.1
      · rcases clean_fs_unique_in BaseH blockRefs hcl hm h₁ hout with ⟨rfl, _, _⟩
        exact clean_fsReachPlus_irrefl BaseH blockRefs hcl
          (fsEdge_reach_plus ⟨b₂, o₂, h₂, rfl⟩ hu_reach) rfl
  | @tail w d hreach_w he₁ ih =>
      rcases he₁ with ⟨blk₁, out₁, hm₁, hout₁⟩
      rcases Relation.ReflTransGen.cases_tail hr₂ with heq | ⟨u, hu_reach, blk₂, out₂, hm₂, hout₂⟩
      · rcases clean_fs_unique_in BaseH blockRefs hcl hm₁ h₂ (hout₁.trans heq) with ⟨rfl, _, _⟩
        exact clean_fsReachPlus_irrefl BaseH blockRefs hcl
          (fsEdge_reach_plus ⟨b₁, o₁, h₁, rfl⟩ hreach_w) rfl
      · rcases clean_fs_unique_in BaseH blockRefs hcl hm₁ hm₂ (hout₁.trans hout₂.symm) with ⟨rfl, _, _⟩
        exact ih hu_reach

theorem clean_not_fsReach_parent (BaseH : DigestHash Base Digest)
    (blockRefs : Block → Finset Digest) {ℓR : Log (realOracles Base Block SQ)}
    (hcl : Merkle.Clean (realHash BaseH blockRefs SQ) ℓR)
    {cv : Digest} {blk : Block} {out : Out}
    (hmem : Entry.mk (O := realOracles Base Block SQ) .fs (cv, blk) out ∈ ℓR) :
    ¬ FsReach ℓR (SQ.nextState out) cv := by
  intro hr
  exact clean_fsReachPlus_irrefl BaseH blockRefs hcl
    (fsEdge_reach_plus ⟨blk, out, hmem, rfl⟩ hr) rfl

end Forest

/-! ## 5. Atomic 1-Block / 1-Squeeze Plans (`AtomicPlan`) & Certificates (`AtomicCert`) -/

/-- Atomic lowered sponge verifier plan: each `.step` absorbs 1 `Block` and squeezes 1 `Out`. -/
inductive AtomicPlan (Base : Oracles) (Block Out : Type) :
    (Proof α : Type) → Type 1 where
  | ret {Proof α : Type} (a : α) :
      AtomicPlan Base Block Out Proof α
  | check {Proof Aux P' α : Type}
      (split : Proof → Option (Aux × P'))
      (chk : Aux → VAlgo Base Bool)
      (rest : AtomicPlan Base Block Out P' α) :
      AtomicPlan Base Block Out Proof α
  | step {Proof Raw P' α : Type}
      (split : Proof → Option (Raw × P'))
      (encode : Raw → Block)
      (encode_inj : Function.Injective encode)
      (accept : Raw → Out → Bool)
      (rest : Raw → Out → AtomicPlan Base Block Out P' α) :
      AtomicPlan Base Block Out Proof α

namespace AtomicPlan

/-- Streaming single-oracle `.fs` verifier executing `ap` from chaining state `cv`. -/
def streamVerify {Base : Oracles} {Digest Block Out : Type}
    (SQ : SqueezeSpec Digest Out) :
    {Proof α : Type} → AtomicPlan Base Block Out Proof α →
    Digest → Proof → VAlgo (realOracles Base Block SQ) (Option α)
  | _, _, .ret a, _, _ => pure (some a)
  | _, _, .check split chk rest, cv, π =>
      match split π with
      | none => pure none
      | some (aux, π') => do
          if ← VAlgo.lift (baseHom Base Block SQ) (chk aux) then
            rest.streamVerify SQ cv π'
          else
            pure none
  | _, _, .step split encode _ accept rest, cv, π =>
      match split π with
      | none => pure none
      | some (r, π') => do
          let out ← VAlgo.call (O := realOracles Base Block SQ) .fs (cv, encode r)
          if accept r out then
            (rest r out).streamVerify SQ (SQ.nextState out) π'
          else
            pure none

end AtomicPlan

/-- Soundness certificate for `AtomicPlan` at per-`.fs`-query error rate `rateFS`. -/
inductive AtomicCert {Base : Oracles} {Digest Block Out : Type}
    (BaseH : DigestHash Base Digest) (blockRefs : Block → Finset Digest)
    (SQ : SqueezeSpec Digest Out) (rateFS : ℝ) :
    {Proof α : Type} → (inRoots : Finset Digest) →
    Pot Base → (α → Pot Base) →
    AtomicPlan Base Block Out Proof α → Type 1 where
  | ret {Proof α : Type} {inRoots : Finset Digest} {P : Pot Base} {Q : α → Pot Base} (a : α)
      (hfrozen : P.Frozen BaseH inRoots)
      (hle : ∀ ℓB, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
        (Q a).σ ℓB ≤ P.σ ℓB ∧ (Q a).δ ℓB ≤ P.δ ℓB) :
      AtomicCert BaseH blockRefs SQ rateFS inRoots P Q (.ret (Proof := Proof) a)
  | check {Proof Aux P' α : Type} {inRoots : Finset Digest}
      {P : Pot Base} {Q : α → Pot Base}
      {split : Proof → Option (Aux × P')}
      {chk : Aux → VAlgo Base Bool}
      {rest : AtomicPlan Base Block Out P' α}
      (PM : Pot Base)
      (hfrozen : P.Frozen BaseH inRoots)
      (hbackward : ∀ ℓB i x y aux,
        CleanStepAvoiding BaseH inRoots ℓB i x y →
        Log.runOnLog (Log.snoc ℓB i x y) (chk aux) = some true →
        Log.runOnLog ℓB (chk aux) = some true)
      (hle : ∀ ℓB, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
        (∃ aux : Aux, Log.runOnLog ℓB (chk aux) = some true) →
        PM.σ ℓB ≤ P.σ ℓB ∧ PM.δ ℓB ≤ P.δ ℓB)
      (hcont : AtomicCert BaseH blockRefs SQ rateFS inRoots PM Q rest) :
      AtomicCert BaseH blockRefs SQ rateFS inRoots P Q (.check split chk rest)
  | step {Proof Raw P' α : Type} {inRoots : Finset Digest}
      {P : Pot Base} {Q : α → Pot Base}
      {split : Proof → Option (Raw × P')}
      {encode : Raw → Block} {encode_inj : Function.Injective encode}
      {accept : Raw → Out → Bool}
      {rest : Raw → Out → AtomicPlan Base Block Out P' α}
      (PM : Raw → Out → Pot Base)
      (δ_raw : Log Base → Raw → ℝ)
      (hδ_nonneg : ∀ ℓB r, 0 ≤ δ_raw ℓB r)
      (hδ_sum : ∀ ℓB (S : Finset Raw), Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
        ∑ r ∈ S, δ_raw ℓB r ≤ P.δ ℓB)
      (hδ_frozen : ∀ r ℓB i x y,
        CleanStepAvoiding BaseH (inRoots ∪ blockRefs (encode r)) ℓB i x y →
        δ_raw (Log.snoc ℓB i x y) r = δ_raw ℓB r)
      (hfrozen : P.Frozen BaseH inRoots)
      (hdrift : ∀ ℓB r, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
        SQ.dist.mean (fun out =>
          if accept r out then max ((PM r out).σ ℓB - P.σ ℓB) 0 + (PM r out).δ ℓB else 0) ≤
        rateFS + δ_raw ℓB r)
      (hcont : ∀ r out,
        AtomicCert BaseH blockRefs SQ rateFS (inRoots ∪ blockRefs (encode r))
          (PM r out) Q (rest r out)) :
      AtomicCert BaseH blockRefs SQ rateFS inRoots P Q
        (.step split encode encode_inj accept rest)

/-! ## 6. Direct `CleanSeed` Martingale Engine on `AtomicCert` -/

section AtomicEngine

variable {Base : Oracles} {Digest Block Out : Type}
  {BaseH : DigestHash Base Digest} {blockRefs : Block → Finset Digest}
  {SQ : SqueezeSpec Digest Out} {rateFS : ℝ}

/-- Partial inverse of an injective `encode : Raw → Block`. -/
private def decodeRaw {Raw : Type} (encode : Raw → Block) (blk : Block) : Option Raw :=
  if h : ∃ r : Raw, encode r = blk then some (Classical.choose h) else none

private theorem decodeRaw_encode {Raw : Type} {encode : Raw → Block}
    (hinj : Function.Injective encode) (r : Raw) :
    decodeRaw encode (encode r) = some r := by
  unfold decodeRaw
  split_ifs with h
  · exact congrArg some (hinj (Classical.choose_spec h))
  · exact absurd ⟨r, rfl⟩ h

private theorem encode_of_decodeRaw {Raw : Type} {encode : Raw → Block} {blk : Block} {r : Raw}
    (h : decodeRaw encode blk = some r) : encode r = blk := by
  unfold decodeRaw at h
  split_ifs at h with hex
  · cases h; exact Classical.choose_spec hex

/-- Finite set of `r : Raw` for which `(cv, encode r)` has been queried in `ℓR`. -/
def queriedRaws {Raw : Type} (encode : Raw → Block)
    (ℓR : Log (realOracles Base Block SQ)) (cv : Digest) : Finset Raw :=
  (ℓR.filterMap fun e =>
    match e with
    | Entry.mk .fs (cv', blk) _ => if cv' = cv then decodeRaw encode blk else none
    | Entry.mk (.base _) _ _ => none).toFinset

theorem mem_queriedRaws_iff {Raw : Type} {encode : Raw → Block}
    (hinj : Function.Injective encode)
    {ℓR : Log (realOracles Base Block SQ)} (hnd : Log.NodupKeys ℓR)
    (cv : Digest) (r : Raw) :
    r ∈ queriedRaws encode ℓR cv ↔
      ∃ out : Out, Log.lookup ℓR .fs (cv, encode r) = some out := by
  simp only [queriedRaws, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hdec⟩
    rcases e with ⟨i | _, inp, out⟩
    · simp at hdec
    · rcases inp with ⟨cv', blk⟩
      simp only at hdec
      split_ifs at hdec with hcv
      subst hcv
      have hblk := encode_of_decodeRaw hdec
      subst hblk
      exact ⟨out, (Log.lookup_eq_some_iff_mem hnd).mpr he⟩
  · rintro ⟨out, hlook⟩
    exact ⟨Entry.mk .fs (cv, encode r) out, Log.lookup_eq_some_mem hlook,
      by simp [decodeRaw_encode hinj r]⟩

/-- Maximum over a `Finset` with floor `base : ℝ` (`Finset.sup'` analog on `ℝ`). -/
def foldMax {ι : Type} (base : ℝ) (S : Finset ι) (f : ι → ℝ) : ℝ :=
  S.fold max base f

theorem base_le_foldMax {ι : Type} (base : ℝ) (S : Finset ι) (f : ι → ℝ) :
    base ≤ foldMax base S f := by
  induction S using Finset.cons_induction with
  | empty => exact le_rfl
  | cons a s ha ih =>
      simp only [foldMax, Finset.fold_cons]
      exact ih.trans (le_max_right _ _)

theorem le_foldMax_of_mem {ι : Type} (base : ℝ) {S : Finset ι} {f : ι → ℝ}
    {a : ι} (ha : a ∈ S) : f a ≤ foldMax base S f := by
  induction S using Finset.cons_induction with
  | empty => cases ha
  | cons b s hb ih =>
      simp only [foldMax, Finset.fold_cons]
      rcases Finset.mem_cons.mp ha with rfl | hs
      · exact le_max_left _ _
      · exact (ih hs).trans (le_max_right _ _)

theorem foldMax_le {ι : Type} {base B : ℝ} {S : Finset ι} {f : ι → ℝ}
    (hbase : base ≤ B) (hf : ∀ a ∈ S, f a ≤ B) :
    foldMax base S f ≤ B := by
  induction S using Finset.cons_induction with
  | empty => exact hbase
  | cons a s ha ih =>
      simp only [foldMax, Finset.fold_cons]
      exact max_le (hf a (Finset.mem_cons_self a s))
        (ih fun x hx => hf x (Finset.mem_cons_of_mem hx))

theorem foldMax_congr {ι : Type} {base₁ base₂ : ℝ} (hb : base₁ = base₂)
    {S₁ S₂ : Finset ι} (hS : S₁ = S₂) {f₁ f₂ : ι → ℝ}
    (hf : ∀ a ∈ S₁, f₁ a = f₂ a) :
    foldMax base₁ S₁ f₁ = foldMax base₂ S₂ f₂ := by
  subst hb hS
  apply le_antisymm
  · exact foldMax_le (base_le_foldMax _ _ _) fun a ha =>
      (hf a ha).le.trans (le_foldMax_of_mem _ ha)
  · exact foldMax_le (base_le_foldMax _ _ _) fun a ha =>
      (hf a ha).symm.le.trans (le_foldMax_of_mem _ ha)

theorem foldMax_insert {ι : Type} (base : ℝ) (S : Finset ι) (a : ι) (f : ι → ℝ) :
    foldMax base (insert a S) f = max (f a) (foldMax base S f) := by
  simp [foldMax, Finset.fold_insert_idem]

/-- Two-part potential `(bestScore, remRisk)` evaluated recursively over `AtomicCert`. -/
def evalCert :
    {Proof α : Type} → {inRoots : Finset Digest} → {P : Pot Base} → {Q : α → Pot Base} →
    {ap : AtomicPlan Base Block Out Proof α} →
    AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap →
    Log (realOracles Base Block SQ) → Digest → ℝ × ℝ
  | _, _, _, P, _, _, .ret _ _ _, ℓR, _ =>
      (P.σ (projBase ℓR), P.δ (projBase ℓR))
  | _, _, _, _, _, _, .check (chk := chk) _ _ _ _ hcont, ℓR, cv =>
      if ∃ aux, Log.runOnLog (projBase ℓR) (chk aux) = some true then
        evalCert hcont ℓR cv
      else
        (0, 0)
  | _, _, _, P, _, _,
    .step (encode := encode) (accept := accept) _ δ_raw _ _ _ _ _ hcont, ℓR, cv =>
      let ℓB := projBase ℓR
      let qRaws := queriedRaws encode ℓR cv
      let childVal := fun r =>
        match Log.lookup ℓR .fs (cv, encode r) with
        | some out =>
            if accept r out then evalCert (hcont r out) ℓR (SQ.nextState out) else (0, 0)
        | none => (0, 0)
      let score := foldMax (P.σ ℓB) qRaws (fun r => (childVal r).1)
      let risk := max (P.δ ℓB - ∑ r ∈ qRaws, δ_raw ℓB r) 0 +
        ∑ r ∈ qRaws, (childVal r).2
      (score, risk)

theorem evalCert_nonneg
    {Proof α : Type} {inRoots : Finset Digest} {P : Pot Base} {Q : α → Pot Base}
    {ap : AtomicPlan Base Block Out Proof α}
    (ac : AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap)
    (ℓR : Log (realOracles Base Block SQ)) (cv : Digest) :
    0 ≤ (evalCert ac ℓR cv).1 ∧ 0 ≤ (evalCert ac ℓR cv).2 := by
  induction ac generalizing cv with
  | @ret _ _ _ P_cur _ _ _ _ => exact ⟨P_cur.σ_nonneg _, P_cur.δ_nonneg _⟩
  | check _ _ _ _ _ ih =>
      simp only [evalCert]
      split_ifs
      · exact ih cv
      · exact ⟨le_rfl, le_rfl⟩
  | @step _ _ _ _ _ P_step _ _ encode _ accept _ _ _ _ _ _ _ _ _ ih =>
      simp only [evalCert]
      refine ⟨(P_step.σ_nonneg _).trans (base_le_foldMax _ _ _),
        add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun r _ => ?_)⟩
      cases Log.lookup ℓR .fs (cv, encode r) with
      | none => exact le_rfl
      | some out =>
          dsimp only
          split_ifs
          · exact (ih r out _).2
          · exact le_rfl

/-- **Lemma A (`evalCert_untouched_le`):** at any state `cv` with zero outgoing `.fs` queries,
`evalCert ac ℓR cv ≤ (P.σ ℓB, P.δ ℓB)`. -/
theorem evalCert_untouched_le
    {Proof α : Type} {inRoots : Finset Digest} {P : Pot Base} {Q : α → Pot Base}
    {ap : AtomicPlan Base Block Out Proof α}
    (ac : AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap)
    {ℓR : Log (realOracles Base Block SQ)} (hnd : Log.NodupKeys ℓR)
    (hcl : Merkle.Clean (realHash BaseH blockRefs SQ) ℓR)
    {cv : Digest} (hno : ∀ blk, Log.lookup ℓR .fs (cv, blk) = none) :
    (evalCert ac ℓR cv).1 ≤ P.σ (projBase ℓR) ∧
      (evalCert ac ℓR cv).2 ≤ P.δ (projBase ℓR) := by
  have hndB := nodupKeys_projBase hnd
  have hclB := clean_projBase BaseH blockRefs hcl
  induction ac with
  | ret _ _ _ => exact ⟨le_rfl, le_rfl⟩
  | @check _ _ _ _ _ P_cur _ _ _ _ _ _ _ hle _ ih =>
      simp only [evalCert]
      split_ifs with hex
      · exact ⟨ih.1.trans (hle _ hndB hclB hex).1, ih.2.trans (hle _ hndB hclB hex).2⟩
      · exact ⟨P_cur.σ_nonneg _, P_cur.δ_nonneg _⟩
  | @step _ _ _ _ _ P_step _ _ encode encode_inj _ _ _ _ _ _ _ _ _ _ _ =>
      have hempty : queriedRaws encode ℓR cv = ∅ := by
        ext r
        rw [mem_queriedRaws_iff encode_inj hnd]
        simp [hno (encode r)]
      simp only [evalCert, hempty, foldMax, Finset.fold_empty, Finset.sum_empty, sub_zero,
        add_zero, max_eq_left (P_step.δ_nonneg (projBase ℓR))]
      exact ⟨le_rfl, le_rfl⟩

/-- **Lemma B (`streamVerify_le_evalCert`):** accepting under `ap.streamVerify SQ cv π`
guarantees `(Q a).σ (projBase ℓR) ≤ (evalCert ac ℓR cv).1`! -/
theorem streamVerify_le_evalCert
    {Proof α : Type} {inRoots : Finset Digest} {P : Pot Base} {Q : α → Pot Base}
    {ap : AtomicPlan Base Block Out Proof α}
    (ac : AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap)
    {ℓR : Log (realOracles Base Block SQ)} (hnd : Log.NodupKeys ℓR)
    (hcl : Merkle.Clean (realHash BaseH blockRefs SQ) ℓR)
    {cv : Digest} {π : Proof} {a : α}
    (hver : Log.runOnLog ℓR (ap.streamVerify SQ cv π) = some (some a)) :
    (Q a).σ (projBase ℓR) ≤ (evalCert ac ℓR cv).1 := by
  have hndB := nodupKeys_projBase hnd
  have hclB := clean_projBase BaseH blockRefs hcl
  induction ac generalizing cv with
  | ret a' _ hle =>
      simp only [AtomicPlan.streamVerify, Pure.pure, Log.runOnLog, Option.some.injEq] at hver
      subst hver
      exact (hle _ hndB hclB).1
  | @check _ _ _ _ _ _ _ split chk _ _ _ _ _ _ ih =>
      simp only [AtomicPlan.streamVerify] at hver
      cases hsp : split π with
      | none => simp [hsp, Pure.pure, Log.runOnLog] at hver
      | some pair =>
          rcases pair with ⟨aux, π'⟩
          simp only [hsp, Log.runOnLog_bind, runOnLog_liftBase] at hver
          cases hchk : Log.runOnLog (projBase ℓR) (chk aux) with
          | none => simp [hchk] at hver
          | some b =>
              cases b with
              | false => simp [hchk, Pure.pure, Log.runOnLog] at hver
              | true =>
                  simp only [hchk, Option.bind_some, ↓reduceIte] at hver
                  have hex : ∃ aux', Log.runOnLog (projBase ℓR) (chk aux') = some true := ⟨aux, hchk⟩
                  simp only [evalCert, hex, ↓reduceIte]
                  exact ih hver
  | @step _ _ _ _ _ _ _ split encode encode_inj accept _ _ _ _ _ _ _ _ _ ih =>
      simp only [AtomicPlan.streamVerify] at hver
      cases hsp : split π with
      | none => simp [hsp, Pure.pure, Log.runOnLog] at hver
      | some pair =>
          rcases pair with ⟨r, π'⟩
          simp only [hsp, Log.runOnLog_bind, VAlgo.call, Log.runOnLog] at hver
          cases hlook : Log.lookup ℓR .fs (cv, encode r) with
          | none => simp [hlook] at hver
          | some out =>
              simp only [hlook, Option.bind_some] at hver
              by_cases hacc : accept r out = true
              · simp only [hacc, ↓reduceIte] at hver
                have hmem_q : r ∈ queriedRaws encode ℓR cv :=
                  (mem_queriedRaws_iff encode_inj hnd cv r).mpr ⟨out, hlook⟩
                refine (ih r out hver).trans ?_
                simp only [evalCert]
                refine le_trans ?_ (le_foldMax_of_mem _ hmem_q)
                simp [hlook, hacc]
              · simp [hacc, Pure.pure, Log.runOnLog] at hver

/-- **Lemma C (`evalCert_base_snoc_eq`):** any clean fresh `.base` query avoiding `inRoots`
leaves `evalCert` **100% unchanged**! -/
theorem evalCert_base_snoc_eq
    {Proof α : Type} {inRoots : Finset Digest} {P : Pot Base} {Q : α → Pot Base}
    {ap : AtomicPlan Base Block Out Proof α}
    (ac : AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap)
    {ℓR : Log (realOracles Base Block SQ)} (hnd : Log.NodupKeys ℓR)
    {i : Base.Idx} {x : Base.In i} {y : Base.Out i}
    (hlook : Log.lookup ℓR (.base i) x = none)
    (hroots : inRoots ⊆ Merkle.seen (realHash BaseH blockRefs SQ) ℓR)
    (hcl' : Merkle.Clean (realHash BaseH blockRefs SQ) (Log.snoc ℓR (.base i) x y))
    (cv : Digest) :
    evalCert ac (Log.snoc ℓR (.base i) x y) cv = evalCert ac ℓR cv := by
  have hc_avoid := cleanStepAvoiding_of_base_snoc BaseH blockRefs hnd hlook hroots hcl'
  induction ac generalizing cv with
  | ret _ hfrozen _ =>
      have ⟨hσ, hδ⟩ := hfrozen (projBase ℓR) i x y hc_avoid
      simp [evalCert, projBase_snoc_base, hσ, hδ]
  | @check _ _ _ _ _ _ _ _ chk _ _ _ hbackward _ _ ih =>
      have hiff : (∃ aux, Log.runOnLog (projBase (Log.snoc ℓR (.base i) x y)) (chk aux) = some true) ↔
          (∃ aux, Log.runOnLog (projBase ℓR) (chk aux) = some true) := by
        rw [projBase_snoc_base]
        exact ⟨fun ⟨aux, h⟩ => ⟨aux, hbackward _ i x y aux hc_avoid h⟩,
          fun ⟨aux, h⟩ => ⟨aux, Log.runOnLog_append_of_some h⟩⟩
      simp only [evalCert]
      by_cases hex : ∃ aux, Log.runOnLog (projBase ℓR) (chk aux) = some true
      · have hex' : ∃ aux, Log.runOnLog (projBase (Log.snoc ℓR (.base i) x y)) (chk aux) = some true :=
          hiff.mpr hex
        simp only [hex, hex', ↓reduceIte]
        exact ih hroots cv hc_avoid
      · have hex' : ¬ ∃ aux, Log.runOnLog (projBase (Log.snoc ℓR (.base i) x y)) (chk aux) = some true :=
          fun h => hex (hiff.mp h)
        simp only [hex, hex', ↓reduceIte]
  | @step _ _ _ _ inRoots_cur _ _ _ encode encode_inj accept _ _ δ_raw _ _ hδ_fr hfrozen _ hcont ih =>
      have ⟨hσ, hδ⟩ := hfrozen (projBase ℓR) i x y hc_avoid
      have hqR : queriedRaws encode (Log.snoc ℓR (.base i) x y) cv = queriedRaws encode ℓR cv := by
        simp [queriedRaws, Log.snoc, List.filterMap_append]
      have hlook_fs : ∀ r,
          Log.lookup (Log.snoc ℓR (.base i) x y) .fs (cv, encode r) =
            Log.lookup ℓR .fs (cv, encode r) := fun r =>
        Log.lookup_snoc_ne (by intro h; cases Sigma.mk.inj_iff.mp h |>.1)
      have hchild : ∀ r,
          (match Log.lookup (Log.snoc ℓR (.base i) x y) .fs (cv, encode r) with
          | some out =>
              if accept r out then evalCert (hcont r out) (Log.snoc ℓR (.base i) x y) (SQ.nextState out)
              else (0, 0)
          | none => (0, 0)) =
          (match Log.lookup ℓR .fs (cv, encode r) with
          | some out =>
              if accept r out then evalCert (hcont r out) ℓR (SQ.nextState out) else (0, 0)
          | none => (0, 0)) := by
        intro r
        rw [hlook_fs r]
        cases hl : Log.lookup ℓR .fs (cv, encode r) with
        | none => rfl
        | some out =>
            dsimp only
            split_ifs with hacc
            · have hmem := Log.lookup_eq_some_mem hl
              have hrefs_sub : blockRefs (encode r) ⊆ Merkle.seen (realHash BaseH blockRefs SQ) ℓR := by
                intro d hd
                exact (Merkle.mem_seen_iff _ ℓR d).mpr ⟨_, hmem,
                  Merkle.refs_subset_entryDigests _ _ (Finset.mem_insert_of_mem hd)⟩
              have hroots' : inRoots_cur ∪ blockRefs (encode r) ⊆
                  Merkle.seen (realHash BaseH blockRefs SQ) ℓR :=
                Finset.union_subset hroots hrefs_sub
              exact ih r out hroots' (SQ.nextState out)
                (cleanStepAvoiding_of_base_snoc BaseH blockRefs hnd hlook hroots' hcl')
            · rfl
      have hsum_δ : ∑ r ∈ queriedRaws encode ℓR cv, δ_raw (projBase (Log.snoc ℓR (.base i) x y)) r =
          ∑ r ∈ queriedRaws encode ℓR cv, δ_raw (projBase ℓR) r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rcases (mem_queriedRaws_iff encode_inj hnd cv r).mp hr with ⟨out, hl⟩
        have hmem := Log.lookup_eq_some_mem hl
        have hrefs_sub : blockRefs (encode r) ⊆ Merkle.seen (realHash BaseH blockRefs SQ) ℓR := by
          intro d hd
          exact (Merkle.mem_seen_iff _ ℓR d).mpr ⟨_, hmem,
            Merkle.refs_subset_entryDigests _ _ (Finset.mem_insert_of_mem hd)⟩
        have hroots' := Finset.union_subset hroots hrefs_sub
        rw [projBase_snoc_base]
        exact hδ_fr r (projBase ℓR) i x y
          (cleanStepAvoiding_of_base_snoc BaseH blockRefs hnd hlook hroots' hcl')
      simp only [evalCert]
      rw [hqR, projBase_snoc_base, hσ, hδ]
      rw [show (∑ r ∈ queriedRaws encode ℓR cv, δ_raw (Log.snoc (projBase ℓR) i x y) r) =
          ∑ r ∈ queriedRaws encode ℓR cv, δ_raw (projBase ℓR) r by
            simpa [projBase_snoc_base] using hsum_δ]
      exact Prod.mk.injEq _ _ _ _ |>.mpr
        ⟨foldMax_congr rfl rfl fun r _ => congrArg Prod.fst (hchild r),
         congrArg (max _ 0 + ·) (Finset.sum_congr rfl fun r _ => congrArg Prod.snd (hchild r))⟩

/-- On a fresh `.fs (cv_q, blk_q)` query where `cv_q` is NOT reachable from `cv` in `ℓR`,
`evalCert` at `cv` is **100% unchanged**! -/
private theorem evalCert_fs_snoc_not_reach
    {Proof α : Type} {inRoots : Finset Digest} {P : Pot Base} {Q : α → Pot Base}
    {ap : AtomicPlan Base Block Out Proof α}
    (ac : AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap)
    {ℓR : Log (realOracles Base Block SQ)}
    {cv_q : Digest} {blk_q : Block} (out_q : Out) {cv : Digest}
    (hnot_reach : ¬ FsReach ℓR cv cv_q) :
    evalCert ac (Log.snoc ℓR .fs (cv_q, blk_q) out_q) cv = evalCert ac ℓR cv := by
  induction ac generalizing cv with
  | ret _ _ _ => simp [evalCert]
  | check _ _ _ _ _ ih =>
      simp only [evalCert, projBase_snoc_fs]
      split_ifs
      · exact ih hnot_reach
      · rfl
  | @step _ _ _ _ _ _ _ _ encode _ accept _ _ _ _ _ _ _ _ hcont ih =>
      have hne_cv : cv_q ≠ cv := fun heq => hnot_reach (heq ▸ Relation.ReflTransGen.refl)
      have hqR : queriedRaws encode (Log.snoc ℓR .fs (cv_q, blk_q) out_q) cv =
          queriedRaws encode ℓR cv := by
        simp [queriedRaws, Log.snoc, List.filterMap_append, hne_cv]
      have hchild : ∀ r,
          (match Log.lookup (Log.snoc ℓR .fs (cv_q, blk_q) out_q) .fs (cv, encode r) with
          | some out =>
              if accept r out then
                evalCert (hcont r out) (Log.snoc ℓR .fs (cv_q, blk_q) out_q) (SQ.nextState out)
              else (0, 0)
          | none => (0, 0)) =
          (match Log.lookup ℓR .fs (cv, encode r) with
          | some out =>
              if accept r out then evalCert (hcont r out) ℓR (SQ.nextState out) else (0, 0)
          | none => (0, 0)) := by
        intro r
        have hne_key : (⟨RealIdx.fs, (cv_q, blk_q)⟩ : Oracles.Key (realOracles Base Block SQ)) ≠
            ⟨.fs, (cv, encode r)⟩ := fun h => hne_cv (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).1
        rw [Log.lookup_snoc_ne hne_key]
        cases hl : Log.lookup ℓR .fs (cv, encode r) with
        | none => rfl
        | some out =>
            dsimp only
            split_ifs with hacc
            · have hnr' : ¬ FsReach ℓR (SQ.nextState out) cv_q := fun hr =>
                hnot_reach (Relation.ReflTransGen.head ⟨encode r, out, Log.lookup_eq_some_mem hl, rfl⟩ hr)
              exact ih r out hnr'
            · rfl
      simp only [evalCert, projBase_snoc_fs, hqR]
      exact Prod.mk.injEq _ _ _ _ |>.mpr
        ⟨foldMax_congr rfl rfl fun r _ => congrArg Prod.fst (hchild r),
         congrArg (max _ 0 + ·) (Finset.sum_congr rfl fun r _ => congrArg Prod.snd (hchild r))⟩

/-- `bestScore` (`(evalCert ac ℓR cv).1`) never decreases on any fresh `.fs` snoc! -/
private theorem evalCert_fs_snoc_score_mono
    {Proof α : Type} {inRoots : Finset Digest} {P : Pot Base} {Q : α → Pot Base}
    {ap : AtomicPlan Base Block Out Proof α}
    (ac : AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap)
    {ℓR : Log (realOracles Base Block SQ)}
    {cv_q : Digest} {blk_q : Block} (out_q : Out)
    (cv : Digest) :
    (evalCert ac ℓR cv).1 ≤ (evalCert ac (Log.snoc ℓR .fs (cv_q, blk_q) out_q) cv).1 := by
  induction ac generalizing cv with
  | ret _ _ _ => simp [evalCert]
  | check _ _ _ _ _ ih =>
      simp only [evalCert, projBase_snoc_fs]
      split_ifs
      · exact ih cv
      · exact le_rfl
  | @step _ _ _ _ _ _ _ _ encode _ accept _ _ _ _ _ _ _ _ hcont ih =>
      simp only [evalCert, projBase_snoc_fs]
      refine foldMax_le (base_le_foldMax _ _ _) fun r hr => ?_
      have hmem_new : r ∈ queriedRaws encode (Log.snoc ℓR .fs (cv_q, blk_q) out_q) cv := by
        simp only [queriedRaws, Log.snoc, List.filterMap_append, List.toFinset_append,
          Finset.mem_union] at hr ⊢
        exact Or.inl hr
      have hstep_le :
          (match Log.lookup ℓR .fs (cv, encode r) with
            | some out => if accept r out then evalCert (hcont r out) ℓR (SQ.nextState out) else ((0 : ℝ), (0 : ℝ))
            | none => ((0 : ℝ), (0 : ℝ))).1 ≤
          (match Log.lookup (Log.snoc ℓR .fs (cv_q, blk_q) out_q) .fs (cv, encode r) with
            | some out =>
              if accept r out then
                evalCert (hcont r out) (Log.snoc ℓR .fs (cv_q, blk_q) out_q) (SQ.nextState out)
              else ((0 : ℝ), (0 : ℝ))
            | none => ((0 : ℝ), (0 : ℝ))).1 := by
        cases hl : Log.lookup ℓR .fs (cv, encode r) with
        | none =>
            dsimp only
            cases Log.lookup (Log.snoc ℓR .fs (cv_q, blk_q) out_q) .fs (cv, encode r) with
            | none => exact le_rfl
            | some o =>
                dsimp only
                split_ifs
                · exact (evalCert_nonneg _ _ _).1
                · exact le_rfl
        | some out =>
            have hl' : Log.lookup (Log.snoc ℓR .fs (cv_q, blk_q) out_q) .fs (cv, encode r) =
                some out := Log.lookup_append_of_some hl
            rw [hl']
            dsimp only
            split_ifs
            · exact ih r out (SQ.nextState out)
            · exact le_rfl
      exact hstep_le.trans (le_foldMax_of_mem _ hmem_new)

/-- Total potential `bestScore + remRisk`. -/
@[reducible] def certTotal
    {Proof α : Type} {inRoots : Finset Digest} {P : Pot Base} {Q : α → Pot Base}
    {ap : AtomicPlan Base Block Out Proof α}
    (ac : AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap)
    (ℓR : Log (realOracles Base Block SQ)) (cv : Digest) : ℝ :=
  (evalCert ac ℓR cv).1 + (evalCert ac ℓR cv).2

theorem certTotal_nonneg
    {Proof α : Type} {inRoots : Finset Digest} {P : Pot Base} {Q : α → Pot Base}
    {ap : AtomicPlan Base Block Out Proof α}
    (ac : AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap)
    (ℓR : Log (realOracles Base Block SQ)) (cv : Digest) :
    0 ≤ certTotal ac ℓR cv :=
  add_nonneg (evalCert_nonneg ac ℓR cv).1 (evalCert_nonneg ac ℓR cv).2

/-- **Lemma D (`certTotal_fs_snoc_drift`):** on any `CleanSeed s₀` log `ℓR`, every fresh `.fs`
query `(cv_q, blk_q)` increases `if CleanSeed s₀ ... then certTotal else 0` in expectation by
at most `rateFS`! -/
theorem certTotal_fs_snoc_drift (s₀ : Digest) (hrate0 : 0 ≤ rateFS)
    {Proof α : Type} {inRoots : Finset Digest} {P : Pot Base} {Q : α → Pot Base}
    {ap : AtomicPlan Base Block Out Proof α}
    (ac : AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap)
    {ℓR : Log (realOracles Base Block SQ)} (hnd : Log.NodupKeys ℓR)
    (hcs : Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ) ℓR)
    {cv_q : Digest} {blk_q : Block}
    (hlook_none : Log.lookup ℓR .fs (cv_q, blk_q) = none)
    (cv : Digest) :
    SQ.dist.mean (fun out =>
      (if Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ) (Log.snoc ℓR .fs (cv_q, blk_q) out) then
        certTotal ac (Log.snoc ℓR .fs (cv_q, blk_q) out) cv
      else 0) - certTotal ac ℓR cv) ≤ rateFS := by
  have hcl := Merkle.cleanSeed_clean s₀ _ hcs
  have hndB := nodupKeys_projBase hnd
  have hclB := clean_projBase BaseH blockRefs hcl
  induction ac generalizing cv with
  | @ret P_proof _ _ P_cur _ a' hfr hle =>
      refine (SQ.dist.mean_mono (g := fun _ => 0) fun out _ => ?_).trans
        (by rw [SQ.dist.mean_const]; exact hrate0)
      split_ifs
      · simp [certTotal, evalCert]
      · linarith [certTotal_nonneg (blockRefs := blockRefs) (rateFS := rateFS)
          (.ret (Proof := P_proof) a' hfr hle) ℓR cv]
  | @check _ _ _ _ _ _ _ _ chk _ _ _ _ _ _ ih =>
      by_cases hex : ∃ aux, Log.runOnLog (projBase ℓR) (chk aux) = some true
      · refine (SQ.dist.mean_congr fun out _ => ?_).le.trans (ih cv)
        simp only [certTotal, evalCert, projBase_snoc_fs, hex, ↓reduceIte]
      · refine (SQ.dist.mean_mono (g := fun _ => 0) fun out _ => ?_).trans
          (by rw [SQ.dist.mean_const]; exact hrate0)
        simp only [certTotal, evalCert, projBase_snoc_fs, hex, ↓reduceIte, add_zero, ite_self, sub_zero]
        exact le_rfl
  | @step _ Raw P' _ _ P_step _ split encode encode_inj accept rest PM δ_raw hδ_nn hδ_sum hδ_fr hfr hdrift hcont ih =>
      set ac_step := AtomicCert.step (BaseH := BaseH) (blockRefs := blockRefs) (SQ := SQ)
        (rateFS := rateFS) (split := split) (encode := encode) (encode_inj := encode_inj) (accept := accept)
        (rest := rest) PM δ_raw hδ_nn hδ_sum hδ_fr hfr hdrift hcont
      by_cases hreach : FsReach ℓR cv cv_q
      · by_cases hcv : cv_q = cv
        · -- Subcase 1: the fresh `.fs` query is right at `cv`!
          subst cv_q
          by_cases hdec_some : ∃ r₀ : Raw, encode r₀ = blk_q
          · rcases hdec_some with ⟨r₀, hblk⟩
            subst blk_q
            -- `r₀` was NOT previously queried at `cv`!
            have hr₀_not_mem : r₀ ∉ queriedRaws encode ℓR cv := by
              rw [mem_queriedRaws_iff encode_inj hnd]
              rintro ⟨_, h⟩
              rw [hlook_none] at h
              cases h
            have hsum_ins := hδ_sum (projBase ℓR) (insert r₀ (queriedRaws encode ℓR cv)) hndB hclB
            rw [Finset.sum_insert hr₀_not_mem] at hsum_ins
            have hsum_old : ∑ r ∈ queriedRaws encode ℓR cv, δ_raw (projBase ℓR) r ≤
                P_step.δ (projBase ℓR) := by
              linarith [hδ_nn (projBase ℓR) r₀]
            -- Pointwise bound for every `out`: bounded by `(if accept r₀ out then gain else 0) - δ_raw ℓB r₀`!
            have hpt : ∀ out,
                (if Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ)
                    (Log.snoc ℓR .fs (cv, encode r₀) out) then
                  certTotal ac_step
                    (Log.snoc ℓR .fs (cv, encode r₀) out) cv
                else 0) -
                certTotal ac_step ℓR cv ≤
                (if accept r₀ out then
                  max ((PM r₀ out).σ (projBase ℓR) - P_step.σ (projBase ℓR)) 0 +
                    (PM r₀ out).δ (projBase ℓR)
                else 0) - δ_raw (projBase ℓR) r₀ := by
              intro out
              set ℓR' := Log.snoc ℓR .fs (cv, encode r₀) out
              have hgain_nn : 0 ≤ (if accept r₀ out then
                  max ((PM r₀ out).σ (projBase ℓR) - P_step.σ (projBase ℓR)) 0 +
                    (PM r₀ out).δ (projBase ℓR)
                  else 0) := by
                split_ifs
                · exact add_nonneg (le_max_right _ _) ((PM r₀ out).δ_nonneg _)
                · exact le_rfl
              change (if Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ) ℓR' then
                  certTotal ac_step ℓR' cv else 0) - certTotal ac_step ℓR cv ≤ _
              by_cases hcs' : Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ) ℓR'
              · simp only [hcs', ↓reduceIte]
                have hcl' := Merkle.cleanSeed_clean s₀ _ hcs'
                have hnd' := Log.nodupKeys_snoc_fresh out hnd hlook_none
                -- `queriedRaws` on `ℓR'` is `insert r₀ (queriedRaws encode ℓR cv)`!
                have hqR' : queriedRaws encode ℓR' cv = insert r₀ (queriedRaws encode ℓR cv) := by
                  ext r
                  rw [mem_queriedRaws_iff encode_inj hnd', Finset.mem_insert,
                    mem_queriedRaws_iff encode_inj hnd]
                  by_cases hr : r = r₀
                  · subst hr
                    dsimp only [ℓR']
                    rw [Log.lookup_snoc_of_none out hlook_none]
                    simp
                  · have hne_k : (⟨RealIdx.fs, (cv, encode r₀)⟩ : Oracles.Key (realOracles Base Block SQ)) ≠
                        ⟨.fs, (cv, encode r)⟩ := fun h =>
                      hr (encode_inj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2).symm
                    dsimp only [ℓR']
                    rw [Log.lookup_snoc_ne hne_k]
                    simp [hr]
                -- Every existing `r ∈ queriedRaws encode ℓR cv` has unchanged `childVal`!
                have hold_eq : ∀ r ∈ queriedRaws encode ℓR cv,
                    (match Log.lookup ℓR' .fs (cv, encode r) with
                    | some o => if accept r o then evalCert (hcont r o) ℓR' (SQ.nextState o) else (0, 0)
                    | none => (0, 0)) =
                    (match Log.lookup ℓR .fs (cv, encode r) with
                    | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                    | none => (0, 0)) := by
                  intro r hr
                  have hne_r : r ≠ r₀ := fun h => hr₀_not_mem (h ▸ hr)
                  have hne_k : (⟨RealIdx.fs, (cv, encode r₀)⟩ : Oracles.Key (realOracles Base Block SQ)) ≠
                      ⟨.fs, (cv, encode r)⟩ := fun h =>
                    hne_r (encode_inj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2).symm
                  rw [Log.lookup_snoc_ne hne_k]
                  rcases (mem_queriedRaws_iff encode_inj hnd cv r).mp hr with ⟨o, hl⟩
                  rw [hl]
                  dsimp only
                  split_ifs with ha
                  · exact evalCert_fs_snoc_not_reach (hcont r o) out
                      (clean_not_fsReach_parent BaseH blockRefs hcl (Log.lookup_eq_some_mem hl))
                  · rfl
                -- Evaluate `evalCert` at `ℓR'` using `hqR'`, `foldMax_insert`, and `sum_insert`!
                have hpb' : projBase ℓR' = projBase ℓR := projBase_snoc_fs ℓR (cv, encode r₀) out
                simp only [certTotal, ac_step, evalCert, hpb', hqR', foldMax_insert,
                  Finset.sum_insert hr₀_not_mem]
                have hfold_eq : foldMax (P_step.σ (projBase ℓR)) (queriedRaws encode ℓR cv)
                    (fun r => (match Log.lookup ℓR' .fs (cv, encode r) with
                      | some o => if accept r o then evalCert (hcont r o) ℓR' (SQ.nextState o) else (0, 0)
                      | none => (0, 0)).1) =
                    foldMax (P_step.σ (projBase ℓR)) (queriedRaws encode ℓR cv)
                    (fun r => (match Log.lookup ℓR .fs (cv, encode r) with
                      | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                      | none => (0, 0)).1) :=
                  foldMax_congr rfl rfl fun r hr => congrArg Prod.fst (hold_eq r hr)
                have hsum_c_eq : ∑ r ∈ queriedRaws encode ℓR cv,
                    (match Log.lookup ℓR' .fs (cv, encode r) with
                      | some o => if accept r o then evalCert (hcont r o) ℓR' (SQ.nextState o) else (0, 0)
                      | none => (0, 0)).2 =
                    ∑ r ∈ queriedRaws encode ℓR cv,
                    (match Log.lookup ℓR .fs (cv, encode r) with
                      | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                      | none => (0, 0)).2 :=
                  Finset.sum_congr rfl fun r hr => congrArg Prod.snd (hold_eq r hr)
                rw [hfold_eq, hsum_c_eq, Log.lookup_snoc_of_none out hlook_none]
                have hmax_old : max (P_step.δ (projBase ℓR) -
                    ∑ r ∈ queriedRaws encode ℓR cv, δ_raw (projBase ℓR) r) 0 =
                    P_step.δ (projBase ℓR) -
                      ∑ r ∈ queriedRaws encode ℓR cv, δ_raw (projBase ℓR) r :=
                  max_eq_left (sub_nonneg.mpr hsum_old)
                have hmax_new : max (P_step.δ (projBase ℓR) -
                    (δ_raw (projBase ℓR) r₀ +
                      ∑ r ∈ queriedRaws encode ℓR cv, δ_raw (projBase ℓR) r)) 0 =
                    P_step.δ (projBase ℓR) -
                      (δ_raw (projBase ℓR) r₀ +
                        ∑ r ∈ queriedRaws encode ℓR cv, δ_raw (projBase ℓR) r) :=
                  max_eq_left (sub_nonneg.mpr hsum_ins)
                rw [hmax_old, hmax_new]
                have hbase_le : P_step.σ (projBase ℓR) ≤
                    foldMax (P_step.σ (projBase ℓR)) (queriedRaws encode ℓR cv)
                      (fun r => (match Log.lookup ℓR .fs (cv, encode r) with
                        | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                        | none => (0, 0)).1) :=
                  base_le_foldMax _ _ _
                by_cases hacc : accept r₀ out = true
                · simp only [hacc, ↓reduceIte]
                  -- Fresh output `SQ.nextState out` has ZERO outgoing `.fs` edges in `ℓR'`!
                  have hunt := evalCert_untouched_le (hcont r₀ out) hnd' hcl'
                    (clean_fs_new_no_outgoing BaseH blockRefs hcl')
                  rw [projBase_snoc_fs] at hunt
                  have hmax_gain : max (evalCert (hcont r₀ out) ℓR' (SQ.nextState out)).1
                      (foldMax (P_step.σ (projBase ℓR)) (queriedRaws encode ℓR cv)
                        (fun r => (match Log.lookup ℓR .fs (cv, encode r) with
                          | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                          | none => (0, 0)).1)) -
                      foldMax (P_step.σ (projBase ℓR)) (queriedRaws encode ℓR cv)
                        (fun r => (match Log.lookup ℓR .fs (cv, encode r) with
                          | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                          | none => (0, 0)).1) ≤
                      max ((PM r₀ out).σ (projBase ℓR) - P_step.σ (projBase ℓR)) 0 := by
                    rcases le_total (evalCert (hcont r₀ out) ℓR' (SQ.nextState out)).1
                      (foldMax (P_step.σ (projBase ℓR)) (queriedRaws encode ℓR cv) _) with hle | hge
                    · rw [max_eq_right hle, sub_self]; exact le_max_right _ _
                    · rw [max_eq_left hge]
                      exact le_trans (by linarith [hunt.1, hbase_le]) (le_max_left _ _)
                  linarith [hunt.2, hmax_gain]
                · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
                  have h0_le : 0 ≤ foldMax (P_step.σ (projBase ℓR)) (queriedRaws encode ℓR cv)
                      (fun r => (match Log.lookup ℓR .fs (cv, encode r) with
                        | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                        | none => (0, 0)).1) :=
                    (P_step.σ_nonneg _).trans hbase_le
                  rw [max_eq_right h0_le]
                  linarith
              · -- `¬ CleanSeed`: `0 - certTotal ≤ - δ_raw ℓB r₀ ≤ gain - δ_raw ℓB r₀`!
                simp only [hcs', ↓reduceIte]
                have hscore_nn : 0 ≤ (evalCert ac_step ℓR cv).1 :=
                  (evalCert_nonneg _ ℓR cv).1
                have hrisk_ge : δ_raw (projBase ℓR) r₀ ≤
                    (evalCert ac_step ℓR cv).2 := by
                  simp only [ac_step, evalCert]
                  have hc_nn : 0 ≤ ∑ r ∈ queriedRaws encode ℓR cv,
                      (match Log.lookup ℓR .fs (cv, encode r) with
                        | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                        | none => (0, 0)).2 := by
                    refine Finset.sum_nonneg fun r _ => ?_
                    cases Log.lookup ℓR .fs (cv, encode r) with
                    | none => exact le_rfl
                    | some o => dsimp only; split_ifs; exact (evalCert_nonneg _ _ _).2; exact le_rfl
                  have hm : δ_raw (projBase ℓR) r₀ ≤
                      max (P_step.δ (projBase ℓR) -
                        ∑ r ∈ queriedRaws encode ℓR cv, δ_raw (projBase ℓR) r) 0 :=
                    le_trans (by linarith) (le_max_left _ _)
                  linarith
                dsimp only [certTotal]
                linarith
            refine (SQ.dist.mean_mono fun out _ => hpt out).trans ?_
            rw [SQ.dist.mean_sub, SQ.dist.mean_const]
            linarith [hdrift (projBase ℓR) r₀ hndB hclB]
          · -- `blk_q` is NOT in `range encode`: `evalCert` at `cv` is unchanged!
            have hdec_none : decodeRaw encode blk_q = none := by
              unfold decodeRaw; simp [hdec_some]
            have hsame : ∀ out,
                evalCert ac_step
                  (Log.snoc ℓR .fs (cv, blk_q) out) cv =
                evalCert ac_step ℓR cv := by
              intro out
              have hqR : queriedRaws encode (Log.snoc ℓR .fs (cv, blk_q) out) cv =
                  queriedRaws encode ℓR cv := by
                simp [queriedRaws, Log.snoc, List.filterMap_append, hdec_none]
              have hchild : ∀ r,
                  (match Log.lookup (Log.snoc ℓR .fs (cv, blk_q) out) .fs (cv, encode r) with
                  | some o => if accept r o then evalCert (hcont r o) (Log.snoc ℓR .fs (cv, blk_q) out) (SQ.nextState o) else (0, 0)
                  | none => (0, 0)) =
                  (match Log.lookup ℓR .fs (cv, encode r) with
                  | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                  | none => (0, 0)) := by
                intro r
                have hne_b : blk_q ≠ encode r := fun hb => hdec_some ⟨r, hb.symm⟩
                have hne_k : (⟨RealIdx.fs, (cv, blk_q)⟩ : Oracles.Key (realOracles Base Block SQ)) ≠
                    ⟨.fs, (cv, encode r)⟩ := fun h =>
                  hne_b (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
                rw [Log.lookup_snoc_ne hne_k]
                cases hl : Log.lookup ℓR .fs (cv, encode r) with
                | none => rfl
                | some o =>
                    dsimp only; split_ifs
                    · exact evalCert_fs_snoc_not_reach (hcont r o) out
                        (clean_not_fsReach_parent BaseH blockRefs hcl (Log.lookup_eq_some_mem hl))
                    · rfl
              simp only [ac_step, evalCert, projBase_snoc_fs, hqR]
              exact Prod.mk.injEq _ _ _ _ |>.mpr
                ⟨foldMax_congr rfl rfl fun r _ => congrArg Prod.fst (hchild r),
                 congrArg (max _ 0 + ·) (Finset.sum_congr rfl fun r _ => congrArg Prod.snd (hchild r))⟩
            refine (SQ.dist.mean_mono (g := fun _ => 0) fun out _ => ?_).trans
              (by rw [SQ.dist.mean_const]; exact hrate0)
            split_ifs
            · simp [certTotal, hsame out]
            · linarith [certTotal_nonneg ac_step ℓR cv]
        · -- Subcase 2: `cv_q ≠ cv` and `FsReach ℓR cv cv_q`!
          -- Either some active child `(r₁, out₁)` reaches `cv_q` (and ALL other children do not!),
          -- or NO active child reaches `cv_q` (`evalCert` is completely unchanged!).
          have hne_cv : cv_q ≠ cv := hcv
          have hqR_eq : ∀ out, queriedRaws encode (Log.snoc ℓR .fs (cv_q, blk_q) out) cv =
              queriedRaws encode ℓR cv := fun out => by
            simp [queriedRaws, Log.snoc, List.filterMap_append, hne_cv]
          have hlook_eq : ∀ out r,
              Log.lookup (Log.snoc ℓR .fs (cv_q, blk_q) out) .fs (cv, encode r) =
                Log.lookup ℓR .fs (cv, encode r) := fun out r => by
            refine Log.lookup_snoc_ne fun h => hne_cv ?_
            exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).1
          by_cases hex_child : ∃ r₁ ∈ queriedRaws encode ℓR cv,
              ∃ out₁, Log.lookup ℓR .fs (cv, encode r₁) = some out₁ ∧
                accept r₁ out₁ = true ∧ FsReach ℓR (SQ.nextState out₁) cv_q
          · rcases hex_child with ⟨r₁, hr₁_mem, out₁, hl₁, hacc₁, hreach₁⟩
            -- Every `r ≠ r₁` in `queriedRaws` does NOT reach `cv_q` (by subtree disjointness!)
            have hother_eq : ∀ out r, r ∈ queriedRaws encode ℓR cv → r ≠ r₁ →
                (match Log.lookup (Log.snoc ℓR .fs (cv_q, blk_q) out) .fs (cv, encode r) with
                | some o => if accept r o then evalCert (hcont r o) (Log.snoc ℓR .fs (cv_q, blk_q) out) (SQ.nextState o) else (0, 0)
                | none => (0, 0)) =
                (match Log.lookup ℓR .fs (cv, encode r) with
                | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                | none => (0, 0)) := by
              intro out r hr hne_r
              rw [hlook_eq out r]
              rcases (mem_queriedRaws_iff encode_inj hnd cv r).mp hr with ⟨o, hlo⟩
              rw [hlo]
              dsimp only; split_ifs with ha
              · refine evalCert_fs_snoc_not_reach (hcont r o) out fun hr_o => ?_
                exact clean_fsReach_disjoint_children BaseH blockRefs hcl
                  (fun hb => hne_r (encode_inj hb))
                  (Log.lookup_eq_some_mem hlo) (Log.lookup_eq_some_mem hl₁) hr_o hreach₁
              · rfl
            -- Pointwise bound by child `(r₁, out₁)`'s `CleanSeed`-gated increment!
            refine (SQ.dist.mean_mono fun out _ => ?_).trans (ih r₁ out₁ (SQ.nextState out₁))
            set ℓR' := Log.snoc ℓR .fs (cv_q, blk_q) out
            split_ifs with hcs'
            · -- On `CleanSeed`: `score' - score ≤ childScore' - childScore` and `risk' - risk = childRisk' - childRisk`!
              set S_rest := (queriedRaws encode ℓR cv).erase r₁
              have hins_r₁ : insert r₁ S_rest = queriedRaws encode ℓR cv :=
                Finset.insert_erase hr₁_mem
              have hr₁_not_rest : r₁ ∉ S_rest := by simp [S_rest]
              have hpb' : projBase ℓR' = projBase ℓR := projBase_snoc_fs ℓR (cv_q, blk_q) out
              have hqR' : queriedRaws encode ℓR' cv = queriedRaws encode ℓR cv := hqR_eq out
              simp only [certTotal, ac_step, evalCert, hpb', hqR']
              rw [← hins_r₁, foldMax_insert, foldMax_insert,
                Finset.sum_insert hr₁_not_rest, Finset.sum_insert hr₁_not_rest,
                Finset.sum_insert hr₁_not_rest]
              have hrest_fold : foldMax (P_step.σ (projBase ℓR)) S_rest
                  (fun r => (match Log.lookup ℓR' .fs (cv, encode r) with
                    | some o => if accept r o then evalCert (hcont r o) ℓR' (SQ.nextState o) else (0, 0)
                    | none => (0, 0)).1) =
                  foldMax (P_step.σ (projBase ℓR)) S_rest
                  (fun r => (match Log.lookup ℓR .fs (cv, encode r) with
                    | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                    | none => (0, 0)).1) :=
                foldMax_congr rfl rfl fun r hr =>
                  congrArg Prod.fst (hother_eq out r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr))
              have hrest_sum : ∑ r ∈ S_rest,
                  (match Log.lookup ℓR' .fs (cv, encode r) with
                    | some o => if accept r o then evalCert (hcont r o) ℓR' (SQ.nextState o) else (0, 0)
                    | none => (0, 0)).2 =
                  ∑ r ∈ S_rest,
                  (match Log.lookup ℓR .fs (cv, encode r) with
                    | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                    | none => (0, 0)).2 :=
                Finset.sum_congr rfl fun r hr =>
                  congrArg Prod.snd (hother_eq out r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr))
              rw [hrest_fold, hrest_sum, hlook_eq out r₁, hl₁]
              simp only [hacc₁, ↓reduceIte]
              have hmono := evalCert_fs_snoc_score_mono (hcont r₁ out₁)
                (ℓR := ℓR) (cv_q := cv_q) (blk_q := blk_q) out (SQ.nextState out₁)
              -- For `x₀ ≤ x₁` and any `A`: `max x₁ A - max x₀ A ≤ x₁ - x₀`!
              set A := foldMax (P_step.σ (projBase ℓR)) S_rest
                (fun r => (match Log.lookup ℓR .fs (cv, encode r) with
                  | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                  | none => (0, 0)).1)
              have hmax_diff : max (evalCert (hcont r₁ out₁) ℓR' (SQ.nextState out₁)).1 A -
                  max (evalCert (hcont r₁ out₁) ℓR (SQ.nextState out₁)).1 A ≤
                  (evalCert (hcont r₁ out₁) ℓR' (SQ.nextState out₁)).1 -
                    (evalCert (hcont r₁ out₁) ℓR (SQ.nextState out₁)).1 := by
                rcases le_total (evalCert (hcont r₁ out₁) ℓR' (SQ.nextState out₁)).1 A with h1 | h1
                · rw [max_eq_right h1, max_eq_right (hmono.trans h1)]; linarith
                · rw [max_eq_left h1]
                  have hleA : (evalCert (hcont r₁ out₁) ℓR (SQ.nextState out₁)).1 ≤
                      max (evalCert (hcont r₁ out₁) ℓR (SQ.nextState out₁)).1 A := le_max_left _ _
                  linarith
              linarith
            · -- On `¬ CleanSeed`: `0 - certTotal parent ≤ 0 - certTotal child`!
              have hsc_le : (evalCert (hcont r₁ out₁) ℓR (SQ.nextState out₁)).1 ≤
                  (evalCert ac_step ℓR cv).1 := by
                simp only [ac_step, evalCert]
                refine le_trans ?_ (le_foldMax_of_mem _ hr₁_mem)
                simp [hl₁, hacc₁]
              have hrk_le : (evalCert (hcont r₁ out₁) ℓR (SQ.nextState out₁)).2 ≤
                  (evalCert ac_step ℓR cv).2 := by
                simp only [ac_step, evalCert]
                have hsingle : (evalCert (hcont r₁ out₁) ℓR (SQ.nextState out₁)).2 ≤
                    ∑ r ∈ queriedRaws encode ℓR cv,
                      (match Log.lookup ℓR .fs (cv, encode r) with
                        | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                        | none => (0, 0)).2 := by
                  refine le_trans ?_ (Finset.single_le_sum (f := fun r =>
                    (match Log.lookup ℓR .fs (cv, encode r) with
                      | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                      | none => (0, 0)).2) (fun r _ => ?_) hr₁_mem)
                  · simp [hl₁, hacc₁]
                  · cases Log.lookup ℓR .fs (cv, encode r) with
                    | none => exact le_rfl
                    | some o => dsimp only; split_ifs; exact (evalCert_nonneg _ _ _).2; exact le_rfl
                linarith [le_max_right (P_step.δ (projBase ℓR) -
                  ∑ r ∈ queriedRaws encode ℓR cv, δ_raw (projBase ℓR) r) 0]
              dsimp only [certTotal]
              linarith
          · -- No active child reaches `cv_q`: `evalCert` at `cv` is unchanged!
            have hsame : ∀ out,
                evalCert ac_step
                  (Log.snoc ℓR .fs (cv_q, blk_q) out) cv =
                evalCert ac_step ℓR cv := by
              intro out
              have hchild : ∀ r ∈ queriedRaws encode ℓR cv,
                  (match Log.lookup (Log.snoc ℓR .fs (cv_q, blk_q) out) .fs (cv, encode r) with
                  | some o => if accept r o then evalCert (hcont r o) (Log.snoc ℓR .fs (cv_q, blk_q) out) (SQ.nextState o) else (0, 0)
                  | none => (0, 0)) =
                  (match Log.lookup ℓR .fs (cv, encode r) with
                  | some o => if accept r o then evalCert (hcont r o) ℓR (SQ.nextState o) else (0, 0)
                  | none => (0, 0)) := by
                intro r hr
                rw [hlook_eq out r]
                rcases (mem_queriedRaws_iff encode_inj hnd cv r).mp hr with ⟨o, hlo⟩
                rw [hlo]
                dsimp only; split_ifs with ha
                · exact evalCert_fs_snoc_not_reach (hcont r o) out fun hro =>
                    hex_child ⟨r, hr, o, hlo, ha, hro⟩
                · rfl
              simp only [ac_step, evalCert, projBase_snoc_fs, hqR_eq out]
              exact Prod.mk.injEq _ _ _ _ |>.mpr
                ⟨foldMax_congr rfl rfl fun r hr => congrArg Prod.fst (hchild r hr),
                 congrArg (max _ 0 + ·) (Finset.sum_congr rfl fun r hr => congrArg Prod.snd (hchild r hr))⟩
            refine (SQ.dist.mean_mono (g := fun _ => 0) fun out _ => ?_).trans
              (by rw [SQ.dist.mean_const]; exact hrate0)
            split_ifs
            · simp [certTotal, hsame out]
            · linarith [certTotal_nonneg ac_step ℓR cv]
      · -- `¬ FsReach ℓR cv cv_q`: `evalCert` at `cv` is unchanged!
        refine (SQ.dist.mean_mono (g := fun _ => 0) fun out _ => ?_).trans
          (by rw [SQ.dist.mean_const]; exact hrate0)
        split_ifs
        · simp [certTotal, evalCert_fs_snoc_not_reach ac_step out hreach]
        · linarith [certTotal_nonneg ac_step ℓR cv]

/-- **Master `AtomicCert` Seeded Soundness Theorem (`atomic_sound_at_seed`):**
bounds the probability that any adaptive `PAlgo` `p` finishes on a `CleanSeed s₀` log where
`ap.streamVerify SQ s₀ π` returns `some a` with `1 ≤ (Q a).σ (projBase ℓR)`! -/
theorem atomic_sound_at_seed (s₀ : Digest) (hrate0 : 0 ≤ rateFS)
    {Proof α β : Type} {Q : α → Pot Base}
    {ap : AtomicPlan Base Block Out Proof α}
    (ac : AtomicCert BaseH blockRefs SQ rateFS ∅ Pot.zero Q ap)
    (proofOf : β → Proof)
    (p : PAlgo (realOracles Base Block SQ) β) :
    evalProb p [] (fun ℓR' res =>
      Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ) ℓR' ∧
      ∃ a : α,
        Log.runOnLog ℓR' (ap.streamVerify SQ s₀ (proofOf res)) = some (some a) ∧
        1 ≤ (Q a).σ (projBase ℓR')) ≤
    evalMean p [] (fun ℓR' _ =>
      (Log.freshCount (O := realOracles Base Block SQ) .fs ℓR' : ℝ) * rateFS) := by
  let pot : Log (realOracles Base Block SQ) → ℝ := fun ℓR =>
    if Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ) ℓR then certTotal ac ℓR s₀ else 0
  let rate : RealIdx Base.Idx → ℝ := fun i =>
    match i with
    | .base _ => 0
    | .fs => rateFS
  let w : (i : RealIdx Base.Idx) → Log (realOracles Base Block SQ) →
      (realOracles Base Block SQ).In i → ℝ := fun i _ _ => rate i
  have hdrift := supermartingale_drift_le (potential := pot) (w := w) (fun ℓR hnd idx inp hlook => by
    by_cases hcs : Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ) ℓR
    · cases idx with
      | base b =>
          dsimp only [pot, w, rate, realOracles]
          simp only [hcs, ↓reduceIte]
          refine ((Base.dist b inp).mean_mono (g := fun _ => 0) fun y _ => ?_).trans
            (by rw [(Base.dist b inp).mean_const])
          split_ifs with hcs'
          · have heq := evalCert_base_snoc_eq ac hnd hlook (Finset.empty_subset _)
              (Merkle.cleanSeed_clean s₀ _ hcs') s₀
            simp [certTotal, heq]
          · linarith [certTotal_nonneg ac ℓR s₀]
      | fs =>
          rcases inp with ⟨cv_q, blk_q⟩
          dsimp only [pot, w, rate, realOracles]
          simp only [hcs, ↓reduceIte]
          exact certTotal_fs_snoc_drift s₀ hrate0 ac hnd hcs hlook s₀
    · refine (((realOracles Base Block SQ).dist idx inp).mean_mono (g := fun _ => 0) fun y _ => ?_).trans ?_
      · have hnot' : ¬ Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ)
            (Log.snoc ℓR idx inp y) := fun h =>
          hcs ((Merkle.cleanSeed_snoc s₀ _ ℓR idx inp y).mp h).1
        dsimp only [pot]
        simp [hcs, hnot']
      · rw [((realOracles Base Block SQ).dist idx inp).mean_const]
        cases idx <;> [exact le_rfl; exact hrate0]) p
  have hpot0 : pot [] = 0 := by
    have hunt := evalCert_untouched_le ac Log.nodupKeys_nil trivial (fun _ => rfl) (cv := s₀)
    have hnn := evalCert_nonneg ac [] s₀
    have h1 : (evalCert ac [] s₀).1 ≤ 0 := hunt.1
    have h2 : (evalCert ac [] s₀).2 ≤ 0 := hunt.2
    have h3 : 0 ≤ (evalCert ac [] s₀).1 := hnn.1
    have h4 : 0 ≤ (evalCert ac [] s₀).2 := hnn.2
    have hcs0 : Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ) [] := trivial
    dsimp only [pot, certTotal]
    simp only [hcs0, ↓reduceIte]
    linarith
  rw [hpot0, sub_zero] at hdrift
  have hprob_le : evalProb p [] (fun ℓR' res =>
      Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ) ℓR' ∧
      ∃ a : α,
        Log.runOnLog ℓR' (ap.streamVerify SQ s₀ (proofOf res)) = some (some a) ∧
        1 ≤ (Q a).σ (projBase ℓR')) ≤
      evalMean p [] (fun ℓR' _ => pot ℓR') := by
    unfold evalProb
    refine evalMean.mono_ext p [] Log.nodupKeys_nil fun ℓR' res _ hnd' => ?_
    dsimp only [pot]
    split_ifs with hev hcs'
    · rcases hev with ⟨_, a, hver, h1⟩
      have hdom := streamVerify_le_evalCert ac hnd' (Merkle.cleanSeed_clean s₀ _ hcs') hver
      have hnn := (evalCert_nonneg ac ℓR' s₀).2
      dsimp only [certTotal]
      linarith
    · exact absurd hev.1 hcs'
    · exact certTotal_nonneg ac ℓR' s₀
    · exact le_rfl
  refine hprob_le.trans (hdrift.trans (evalMean.mono p [] fun ℓR' _ => ?_))
  rw [totalDrift_const]
  induction ℓR' using List.reverseRecOn with
  | nil => simp [totalWork, Log.freshCount]
  | append_singleton pref e ih =>
      rcases e with ⟨i | _, x, y⟩
      · rw [show pref ++ [Entry.mk (O := realOracles Base Block SQ) (.base i) x y] =
            Log.snoc pref (.base i) x y from rfl,
          totalWork_snoc, Log.freshCount_snoc]
        simp only [rate, reduceCtorEq, ↓reduceIte, add_zero]
        exact ih
      · rw [show pref ++ [Entry.mk (O := realOracles Base Block SQ) .fs x y] =
            Log.snoc pref .fs x y from rfl,
          totalWork_snoc, Log.freshCount_snoc]
        simp only [rate, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        linarith

end AtomicEngine

/-! ## 7. High-Level `SpongePlan` Handler & End-to-End ROM Soundness Theorems -/

section SpongeHandler

/-! ### 7.1 `AtomicPlan` / `AtomicCert` Structural Combinators -/

/-- Pull back the proof type of an `AtomicPlan` along a partial parser `g : P₂ → Option P₁`. -/
def AtomicPlan.filterMapProof {Base : Oracles} {Block Out P₁ P₂ α : Type}
    (g : P₂ → Option P₁) :
    AtomicPlan Base Block Out P₁ α → AtomicPlan Base Block Out P₂ α
  | .ret a => .ret a
  | .check split chk rest => .check (fun π₂ => (g π₂).bind split) chk rest
  | .step split encode encode_inj accept rest =>
      .step (fun π₂ => (g π₂).bind split) encode encode_inj accept rest

theorem AtomicPlan.streamVerify_filterMapProof {Base : Oracles} {Digest Block Out P₁ P₂ α : Type}
    (SQ : SqueezeSpec Digest Out) (g : P₂ → Option P₁)
    (ap : AtomicPlan Base Block Out P₁ α) (cv : Digest) {π₂ : P₂} {π₁ : P₁}
    (hg : g π₂ = some π₁) :
    (ap.filterMapProof g).streamVerify SQ cv π₂ = ap.streamVerify SQ cv π₁ := by
  cases ap <;> simp [AtomicPlan.filterMapProof, AtomicPlan.streamVerify, hg]

/-- Lift an `AtomicCert` along `AtomicPlan.filterMapProof g`. -/
def AtomicCert.filterMapProof {Base : Oracles} {Digest Block Out P₁ P₂ α : Type}
    {BaseH : DigestHash Base Digest} {blockRefs : Block → Finset Digest}
    {SQ : SqueezeSpec Digest Out} {rateFS : ℝ}
    {inRoots : Finset Digest} {P : Pot Base} {Q : α → Pot Base}
    (g : P₂ → Option P₁) {ap : AtomicPlan Base Block Out P₁ α} :
    AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap →
    AtomicCert BaseH blockRefs SQ rateFS inRoots P Q (ap.filterMapProof g)
  | .ret a hfr hle => .ret a hfr hle
  | .check PM hfr hback hle hcont => .check PM hfr hback hle hcont
  | .step PM δ_raw hδ_nn hδ_sum hδ_fr hfr hdrift hcont =>
      .step PM δ_raw hδ_nn hδ_sum hδ_fr hfr hdrift hcont

/-- Monotonicity of `AtomicCert` in `inRoots` (`r₁ ⊆ r₂`). -/
def AtomicCert.monoIn {Base : Oracles} {Digest Block Out Proof α : Type}
    {BaseH : DigestHash Base Digest} {blockRefs : Block → Finset Digest}
    {SQ : SqueezeSpec Digest Out} {rateFS : ℝ}
    {r₁ r₂ : Finset Digest} (hsub : r₁ ⊆ r₂)
    {P : Pot Base} {Q : α → Pot Base} {ap : AtomicPlan Base Block Out Proof α} :
    AtomicCert BaseH blockRefs SQ rateFS r₁ P Q ap →
    AtomicCert BaseH blockRefs SQ rateFS r₂ P Q ap
  | .ret a hfr hle => .ret a (hfr.mono hsub) hle
  | .check PM hfr hback hle hcont =>
      .check PM (hfr.mono hsub)
        (fun ℓB i x y aux hc => hback ℓB i x y aux (hc.mono hsub))
        hle (hcont.monoIn hsub)
  | .step PM δ_raw hδ_nn hδ_sum hδ_fr hfr hdrift hcont =>
      .step PM δ_raw hδ_nn hδ_sum
        (fun r ℓB i x y hc =>
          hδ_fr r ℓB i x y (hc.mono (Finset.union_subset_union_left hsub)))
        (hfr.mono hsub) hdrift
        (fun r out => (hcont r out).monoIn (Finset.union_subset_union_left hsub))

/-- Precondition strengthening `P' ≤ P` for `AtomicCert`. -/
def AtomicCert.conseqPre {Base : Oracles} {Digest Block Out Proof α : Type}
    {BaseH : DigestHash Base Digest} {blockRefs : Block → Finset Digest}
    {SQ : SqueezeSpec Digest Out} {rateFS : ℝ}
    {inRoots : Finset Digest} {P P' : Pot Base} {Q : α → Pot Base}
    {ap : AtomicPlan Base Block Out Proof α}
    (hfrozen : P.Frozen BaseH inRoots)
    (hleP : ∀ ℓB, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
      P'.σ ℓB ≤ P.σ ℓB ∧ P'.δ ℓB ≤ P.δ ℓB) :
    AtomicCert BaseH blockRefs SQ rateFS inRoots P' Q ap →
    AtomicCert BaseH blockRefs SQ rateFS inRoots P Q ap
  | .ret a _ hle =>
      .ret a hfrozen fun ℓB hnd hcl =>
        ⟨(hle ℓB hnd hcl).1.trans (hleP ℓB hnd hcl).1,
         (hle ℓB hnd hcl).2.trans (hleP ℓB hnd hcl).2⟩
  | .check PM _ hback hle hcont =>
      .check PM hfrozen hback
        (fun ℓB hnd hcl hex =>
          ⟨(hle ℓB hnd hcl hex).1.trans (hleP ℓB hnd hcl).1,
           (hle ℓB hnd hcl hex).2.trans (hleP ℓB hnd hcl).2⟩)
        hcont
  | .step PM δ_raw hδ_nn hδ_sum hδ_fr _ hdrift hcont =>
      .step PM δ_raw hδ_nn
        (fun ℓB S hnd hcl => (hδ_sum ℓB S hnd hcl).trans (hleP ℓB hnd hcl).2)
        hδ_fr hfrozen
        (fun ℓB r hnd hcl => by
          have hp := (hleP ℓB hnd hcl).1
          refine (SQ.dist.mean_mono fun out _ => ?_).trans (hdrift ℓB r hnd hcl)
          split_ifs
          · have hmax : max ((PM r out).σ ℓB - P.σ ℓB) 0 ≤
                max ((PM r out).σ ℓB - P'.σ ℓB) 0 :=
              max_le_max_right 0 (by linarith)
            linarith
          · exact le_rfl)
        hcont

/-! ### 7.2 `RoundPlan` & `SpongePlan` -/

/-- Concrete chained-sponge realization of a single `.round d accept` turnaround:
absorbs `L + 1` blocks encoding `(m, raw) : Msg × Raw`, squeezes `S` additional continuation
blocks, checks `powAccept`, and decodes `decode outs : Chal` with PoW scaling `scale ≤ 1`. -/
structure RoundPlan {Digest : Type} (Block Out : Type) (SQ : SqueezeSpec Digest Out)
    (Msg : Type) {Chal : Type} (d : Draw Chal) (accept : Chal → Bool) : Type 1 where
  Raw : Type := Unit
  L : ℕ := 0
  S : ℕ := 0
  encode : Msg → Raw → Fin (L + 1) → Block
  encode_inj : Function.Injective (fun mr : Msg × Raw => encode mr.1 mr.2)
  contBlock : Fin S → Block
  powAccept : (Fin (S + 1) → Out) → Bool := fun _ => true
  decode : (Fin (S + 1) → Out) → Chal
  scale : ℝ := 1
  scale_nonneg : 0 ≤ scale := by norm_num
  scale_le_one : scale ≤ 1 := by norm_num
  dist_le : ∀ (f : Chal → ℝ), (∀ c, accept c = true → 0 ≤ f c) →
    (Draw.vec (S + 1) SQ.dist).mean (fun outs =>
      if powAccept outs && accept (decode outs) then f (decode outs) else 0) ≤
    scale * d.mean (fun c => if accept c then f c else 0)

namespace RoundPlan

/-- Single-block absorb + single-block squeeze (`L = 0, S = 0, Raw = Unit`) where
`decode1 : Out → Chal` pushes `SQ.dist` forward to `d`. -/
def ofMap {Digest Block Out Msg Chal : Type} {SQ : SqueezeSpec Digest Out}
    {d : Draw Chal} {accept : Chal → Bool}
    (encode1 : Msg → Block) (encode1_inj : Function.Injective encode1)
    (decode1 : Out → Chal) (hmap : Draw.map decode1 SQ.dist = d) :
    RoundPlan Block Out SQ Msg d accept where
  Raw := Unit
  L := 0
  S := 0
  encode m _ _ := encode1 m
  encode_inj mr₁ mr₂ h := Prod.ext (encode1_inj (congrFun h 0)) (Subsingleton.elim _ _)
  contBlock := Fin.elim0
  decode outs := decode1 (outs 0)
  dist_le f _ := by
    subst hmap
    simp [Draw.mean_vec_succ, Draw.map]

/-- Multi-block message absorption (`L + 1` blocks, `Chal = Unit`, no challenge draw). -/
def absorb {Digest Block Out Msg : Type} {SQ : SqueezeSpec Digest Out}
    (L : ℕ) (encode : Msg → Fin (L + 1) → Block)
    (encode_inj : Function.Injective encode) :
    RoundPlan Block Out SQ Msg (Draw.pure ()) (fun _ => true) where
  Raw := Unit
  L := L
  S := 0
  encode m _ := encode m
  encode_inj mr₁ mr₂ h := Prod.ext (encode_inj h) (Subsingleton.elim _ _)
  contBlock := Fin.elim0
  decode _ := ()
  dist_le f _ := by simp

/-- Single-block verifier-only challenge draw (`Msg = Unit`, domain tag `tag : Block`). -/
def drawOfMap {Digest Block Out Chal : Type} {SQ : SqueezeSpec Digest Out}
    {d : Draw Chal} {accept : Chal → Bool}
    (tag : Block) (decode1 : Out → Chal) (hmap : Draw.map decode1 SQ.dist = d) :
    RoundPlan Block Out SQ Unit d accept :=
  ofMap (fun _ => tag) (fun _ _ _ => Subsingleton.elim _ _) decode1 hmap

end RoundPlan

/-- Chained Fiat–Shamir lowering plan defined by structural recursion on `Interact Base α`,
with flat proof types `Proof` connected via `Equiv`. -/
@[reducible] def SpongePlan {Base : Oracles} {Digest : Type}
    (Block Out : Type) (SQ : SqueezeSpec Digest Out) :
    (Proof : Type) → {α : Type} → Interact Base α → Type 1
  | Proof, _, .ret _ =>
      ULift.{1} (Proof ≃ Unit)
  | Proof, _, .round (Msg := Msg) d accept k =>
      Σ (P' : Type) (rp : RoundPlan Block Out SQ Msg d accept),
        ULift.{1} (Proof ≃ (Msg × rp.Raw) × P') ×
        (∀ m c, SpongePlan Block Out SQ P' (k m c))
  | Proof, _, .check (Aux := Aux) _ k =>
      Σ (P' : Type),
        ULift.{1} (Proof ≃ Aux × P') ×
        SpongePlan Block Out SQ P' k

namespace SpongePlan

variable {Base : Oracles} {Digest Block Out : Type} {SQ : SqueezeSpec Digest Out}

/-- Reindex the outer proof type of a `SpongePlan` along `e : P₂ ≃ P₁` in `O(1)` at the root. -/
def reindex {P₁ P₂ α : Type} (e : P₂ ≃ P₁) {p : Interact Base α}
    (sp : SpongePlan Block Out SQ P₁ p) : SpongePlan Block Out SQ P₂ p :=
  match p, sp with
  | .ret _, sp => ⟨e.trans sp.down⟩
  | .round _ _ _, sp => ⟨sp.1, sp.2.1, ⟨e.trans sp.2.2.1.down⟩, sp.2.2.2⟩
  | .check _ _, sp => ⟨sp.1, ⟨e.trans sp.2.1.down⟩, sp.2.2⟩

/-- Pure `.ret a` plan with `Proof = Unit`. -/
def ret {α : Type} (a : α) : SpongePlan Block Out SQ Unit (Interact.ret (Base := Base) a) :=
  ⟨Equiv.refl Unit⟩

/-- General `.round` plan with `Proof = (Msg × rp.Raw) × P'`. -/
def round {Msg Chal P' α : Type} {d : Draw Chal} {accept : Chal → Bool}
    {k : Msg → Chal → Interact Base α}
    (rp : RoundPlan Block Out SQ Msg d accept)
    (cont : ∀ m c, SpongePlan Block Out SQ P' (k m c)) :
    SpongePlan Block Out SQ ((Msg × rp.Raw) × P') (.round d accept k) :=
  ⟨P', rp, ⟨Equiv.refl _⟩, cont⟩

/-- Plan for `Interact.sendDraw Msg d accept` with `Proof = Msg × rp.Raw`. -/
def sendDraw {Msg Chal : Type} {d : Draw Chal} {accept : Chal → Bool}
    (rp : RoundPlan Block Out SQ Msg d accept) :
    SpongePlan Block Out SQ (Msg × rp.Raw) (Interact.sendDraw (Base := Base) Msg d accept) :=
  ⟨Unit, rp, ⟨(Equiv.prodPUnit (Msg × rp.Raw)).symm⟩, fun m c => ret (m, c)⟩

/-- Plan for `Interact.sendDraw Msg d accept` when `rp.Raw = Unit`, with flat `Proof = Msg`! -/
def sendDrawNoPow {Msg Chal : Type} {d : Draw Chal} {accept : Chal → Bool}
    (rp : RoundPlan Block Out SQ Msg d accept) [Unique rp.Raw] :
    SpongePlan Block Out SQ Msg (Interact.sendDraw (Base := Base) Msg d accept) :=
  (sendDraw rp).reindex
    { toFun := fun m => (m, default)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, r⟩ => Prod.ext rfl (Unique.eq_default r).symm }

/-- Plan for `Interact.draw d accept` when `rp.Raw` is `Unique` (e.g. `Unit`), with `Proof = Unit`. -/
def ofDraw {Chal : Type} {d : Draw Chal} {accept : Chal → Bool}
    (rp : RoundPlan Block Out SQ Unit d accept) [Unique rp.Raw] :
    SpongePlan Block Out SQ Unit (Interact.draw (Base := Base) d accept) :=
  ⟨Unit, rp,
   ⟨{ toFun := fun _ => (((), default), ())
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, r⟩, _⟩ =>
        Prod.ext (Prod.ext rfl (Unique.eq_default r).symm) rfl }⟩,
   fun _ c => ret c⟩

/-- Plan for `Interact.absorb Msg` (`L + 1` blocks) with flat `Proof = Msg`. -/
def ofAbsorb {Msg : Type} (L : ℕ) (encode : Msg → Fin (L + 1) → Block)
    (encode_inj : Function.Injective encode) :
    SpongePlan Block Out SQ Msg (Interact.absorb (Base := Base) Msg) :=
  ⟨Unit, RoundPlan.absorb L encode encode_inj,
   ⟨{ toFun := fun m => ((m, ()), ())
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }⟩,
   fun m _ => ret m⟩

/-- General `.check` plan with `Proof = Aux × P'`. -/
def check {Aux P' α : Type} {chk : Aux → VAlgo Base Bool} {k : Interact Base α}
    (cont : SpongePlan Block Out SQ P' k) :
    SpongePlan Block Out SQ (Aux × P') (.check chk k) :=
  ⟨P', ⟨Equiv.refl _⟩, cont⟩

/-- Plan for `Interact.untracked Aux chk` with flat `Proof = Aux`. -/
def untracked (Aux : Type) (chk : Aux → VAlgo Base Bool) :
    SpongePlan Block Out SQ Aux (Interact.untracked Aux chk) :=
  ⟨Unit, ⟨(Equiv.prodPUnit Aux).symm⟩, ret ()⟩

/-- Plan for `Interact.checkVAlgo v` with `Proof = Unit`. -/
def checkVAlgo (v : VAlgo Base Bool) :
    SpongePlan Block Out SQ Unit (Interact.checkVAlgo v) :=
  ⟨Unit, ⟨(Equiv.prodPUnit Unit).symm⟩, ret ()⟩

/-- Plan for `Interact.guard ok` with `Proof = Unit`. -/
def guard (ok : Bool) :
    SpongePlan Block Out SQ Unit (Interact.guard (Base := Base) ok) :=
  checkVAlgo (pure ok)

/-- **Monadic Composition (`SpongePlan.bind`):** combines `P₁` and `P₂` into `P₁ × P₂`! -/
def bind {P₁ P₂ α β : Type} {m : Interact Base α} {f : α → Interact Base β}
    (spm : SpongePlan Block Out SQ P₁ m)
    (spf : ∀ a, SpongePlan Block Out SQ P₂ (f a)) :
    SpongePlan Block Out SQ (P₁ × P₂) (m >>= f) :=
  match m, spm with
  | .ret a, spm =>
      (spf a).reindex ((Equiv.prodCongr spm.down (Equiv.refl P₂)).trans (Equiv.punitProd P₂))
  | .round _ _ _, spm =>
      ⟨spm.1 × P₂, spm.2.1,
       ⟨(Equiv.prodCongr spm.2.2.1.down (Equiv.refl P₂)).trans (Equiv.prodAssoc _ spm.1 P₂)⟩,
       fun msg c => bind (spm.2.2.2 msg c) spf⟩
  | .check _ _, spm =>
      ⟨spm.1 × P₂,
       ⟨(Equiv.prodCongr spm.2.1.down (Equiv.refl P₂)).trans (Equiv.prodAssoc _ spm.1 P₂)⟩,
       bind spm.2.2 spf⟩

/-- `bind` where the first phase has `Proof = Unit` (zero `Unit ×` clutter!). -/
def bindUnitLeft {P₂ α β : Type} {m : Interact Base α} {f : α → Interact Base β}
    (spm : SpongePlan Block Out SQ Unit m)
    (spf : ∀ a, SpongePlan Block Out SQ P₂ (f a)) :
    SpongePlan Block Out SQ P₂ (m >>= f) :=
  (spm.bind spf).reindex (Equiv.punitProd P₂).symm

/-- `bind` where the second phase has `Proof = Unit` (zero `× Unit` clutter!). -/
def bindUnitRight {P₁ α β : Type} {m : Interact Base α} {f : α → Interact Base β}
    (spm : SpongePlan Block Out SQ P₁ m)
    (spf : ∀ a, SpongePlan Block Out SQ Unit (f a)) :
    SpongePlan Block Out SQ P₁ (m >>= f) :=
  (spm.bind spf).reindex (Equiv.prodPUnit P₁).symm

/-- Fixed-state `n`-round loop plan with flat array proof `Fin n → StepP`! -/
def loop {S StepP : Type} :
    (n : ℕ) → {step : Fin n → S → Interact Base S} →
    (∀ (i : Fin n) (s : S), SpongePlan Block Out SQ StepP (step i s)) →
    (s₀ : S) → SpongePlan Block Out SQ (Fin n → StepP) (Interact.loop n step s₀)
  | 0, _, _, s₀ =>
      (ret s₀).reindex
        { toFun := fun _ => ()
          invFun := fun _ => Fin.elim0
          left_inv := fun f => funext fun i => Fin.elim0 i
          right_inv := fun _ => rfl }
  | n + 1, _, hstep, s₀ =>
      ((hstep 0 s₀).bind (fun s₁ =>
        loop n (fun i s => hstep i.succ s) s₁)).reindex
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }

/-- Dependently-indexed `n`-round `dloop` plan! -/
def dloopProof (StepP : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | k + 1 => StepP k × dloopProof StepP k

def dloop {X : ℕ → Type} {StepP : ℕ → Type}
    {step : (k : ℕ) → X (k + 1) → Interact Base (X k)}
    (hstep : ∀ (k : ℕ) (x : X (k + 1)), SpongePlan Block Out SQ (StepP k) (step k x)) :
    (n : ℕ) → (x : X n) → SpongePlan Block Out SQ (dloopProof StepP n) (Interact.dloop step n x)
  | 0, x => ret x
  | k + 1, x => (hstep k x).bind (dloop hstep k)

/-! ### 7.3 Streaming Verifier (`streamVerifyAt`, `streamVerify`, `verifyBool`) -/

/-- Absorb the first `k` prefix blocks `blks 0, …, blks (k - 1)` and return `(cv_k, blks k)`. -/
def runAbsorbPrefix (SQ : SqueezeSpec Digest Out) :
    (k : ℕ) → (Fin (k + 1) → Block) → Digest →
    VAlgo (realOracles Base Block SQ) (Digest × Block)
  | 0, blks, cv => pure (cv, blks 0)
  | k + 1, blks, cv => do
      let out ← VAlgo.call (O := realOracles Base Block SQ) .fs (cv, blks 0)
      runAbsorbPrefix SQ k (fun j => blks j.succ) (SQ.nextState out)

/-- Absorb `blk` at `cv` to obtain `out₀`, then squeeze `S` continuation blocks `contBlk`. -/
def runSqueeze (SQ : SqueezeSpec Digest Out) :
    (S : ℕ) → (Fin S → Block) → Digest → Block →
    VAlgo (realOracles Base Block SQ) ((Fin (S + 1) → Out) × Digest)
  | 0, _, cv, blk => do
      let out ← VAlgo.call (O := realOracles Base Block SQ) .fs (cv, blk)
      pure (Fin.cons out Fin.elim0, SQ.nextState out)
  | S + 1, contBlk, cv, blk => do
      let out₀ ← VAlgo.call (O := realOracles Base Block SQ) .fs (cv, blk)
      let (tail, cvFinal) ← runSqueeze SQ S (fun j => contBlk j.succ)
        (SQ.nextState out₀) (contBlk 0)
      pure (Fin.cons out₀ tail, cvFinal)

/-- Execute a `SpongePlan` verifier from chaining state `cv`, returning `some a` iff accepted. -/
def streamVerifyAt (SQ : SqueezeSpec Digest Out) :
    {Proof α : Type} → {p : Interact Base α} →
    Digest → SpongePlan Block Out SQ Proof p → Proof →
    VAlgo (realOracles Base Block SQ) (Option α)
  | _, _, .ret a, _, _, _ => pure (some a)
  | _, _, .round _ accept _, cv, sp, π => do
      let rp := sp.2.1
      let ((m, raw), π') := sp.2.2.1.down π
      let (cv_L, lastBlk) ← runAbsorbPrefix SQ rp.L (rp.encode m raw) cv
      let (outs, cvNext) ← runSqueeze SQ rp.S rp.contBlock cv_L lastBlk
      if rp.powAccept outs && accept (rp.decode outs) then
        streamVerifyAt SQ cvNext (sp.2.2.2 m (rp.decode outs)) π'
      else
        pure none
  | _, _, .check chk _, cv, sp, π => do
      let (aux, π') := sp.2.1.down π
      if ← VAlgo.lift (baseHom Base Block SQ) (chk aux) then
        streamVerifyAt SQ cv sp.2.2 π'
      else
        pure none

/-- Execute `sp` from initial domain-separator seed `s₀ : Digest`, returning `Option α`. -/
def streamVerify (SQ : SqueezeSpec Digest Out) (s₀ : Digest)
    {Proof α : Type} {p : Interact Base α}
    (sp : SpongePlan Block Out SQ Proof p) (π : Proof) :
    VAlgo (realOracles Base Block SQ) (Option α) :=
  streamVerifyAt SQ s₀ sp π

/-- Boolean ROM verifier (`VAlgo (realOracles Base Block SQ) Bool`) ready for `Spec/Protocol`. -/
def verifyBool (SQ : SqueezeSpec Digest Out) (s₀ : Digest)
    {Proof α : Type} {p : Interact Base α}
    (sp : SpongePlan Block Out SQ Proof p) (π : Proof) :
    VAlgo (realOracles Base Block SQ) Bool := do
  match ← sp.streamVerify SQ s₀ π with
  | some _ => pure true
  | none => pure false

theorem runOnLog_verifyBool_eq_true
    (SQ : SqueezeSpec Digest Out) (s₀ : Digest)
    {Proof α : Type} {p : Interact Base α}
    (sp : SpongePlan Block Out SQ Proof p) (π : Proof)
    (ℓR : Log (realOracles Base Block SQ)) :
    Log.runOnLog ℓR (sp.verifyBool SQ s₀ π) = some true ↔
      ∃ a : α, Log.runOnLog ℓR (sp.streamVerify SQ s₀ π) = some (some a) := by
  simp only [verifyBool, Log.runOnLog_bind]
  cases hsv : Log.runOnLog ℓR (sp.streamVerify SQ s₀ π) with
  | none => simp
  | some opt =>
      cases opt with
      | none => simp [Pure.pure, Log.runOnLog]
      | some a => simp [Pure.pure, Log.runOnLog]

theorem streamVerifyAt_reindex (SQ : SqueezeSpec Digest Out)
    {P₁ P₂ α : Type} (e : P₂ ≃ P₁) {p : Interact Base α}
    (sp : SpongePlan Block Out SQ P₁ p) (cv : Digest) (π₂ : P₂) :
    streamVerifyAt SQ cv (sp.reindex e) π₂ = streamVerifyAt SQ cv sp (e π₂) := by
  cases p with
  | ret _ => rcases sp with ⟨_⟩; rfl
  | round _ _ _ => rcases sp with ⟨_, _, ⟨_⟩, _⟩; rfl
  | check _ _ => rcases sp with ⟨_, ⟨_⟩, _⟩; rfl

theorem runOnLog_streamVerifyAt_bind (SQ : SqueezeSpec Digest Out)
    {P₁ P₂ α β : Type} {m : Interact Base α} {f : α → Interact Base β}
    (spm : SpongePlan Block Out SQ P₁ m)
    (spf : ∀ a, SpongePlan Block Out SQ P₂ (f a))
    (ℓR : Log (realOracles Base Block SQ)) (cv : Digest) (π : P₁ × P₂) (b : β)
    (h : Log.runOnLog ℓR (streamVerifyAt SQ cv (spm.bind spf) π) = some (some b)) :
    ∃ (a : α) (cv₁ : Digest),
      Log.runOnLog ℓR (streamVerifyAt SQ cv spm π.1) = some (some a) ∧
      Log.runOnLog ℓR (streamVerifyAt SQ cv₁ (spf a) π.2) = some (some b) := by
  induction m generalizing P₁ cv with
  | ret a =>
      rcases spm with ⟨eqv₁⟩
      refine ⟨a, cv, rfl, ?_⟩
      dsimp only [Interact.bind_def, Interact.bind, SpongePlan.bind] at h
      rw [streamVerifyAt_reindex] at h
      exact h
  | round d accept k ih =>
      rcases spm with ⟨P₁', rp, ⟨eqv₁⟩, cont₁⟩
      simp only [Interact.bind_def, Interact.bind, SpongePlan.bind, streamVerifyAt,
        Log.runOnLog_bind] at h ⊢
      have heqv : ((Equiv.prodCongr eqv₁ (Equiv.refl P₂)).trans (Equiv.prodAssoc _ P₁' P₂)) π =
          ((eqv₁ π.1).1, ((eqv₁ π.1).2, π.2)) := rfl
      rw [heqv] at h
      cases ha : Log.runOnLog ℓR (runAbsorbPrefix SQ rp.L _ cv) with
      | none => simp [ha] at h
      | some pa =>
          simp only [ha, Option.bind_some] at h ⊢
          cases hs : Log.runOnLog ℓR (runSqueeze SQ rp.S _ pa.1 pa.2) with
          | none => simp [hs] at h
          | some ps =>
              simp only [hs, Option.bind_some] at h ⊢
              split_ifs at h with hok
              · simp only [hok, ↓reduceIte]
                exact ih _ _ (cont₁ _ _) spf ps.2 ((eqv₁ π.1).2, π.2) h
              · simp [Pure.pure, Log.runOnLog] at h
  | check chk k ih =>
      rcases spm with ⟨P₁', ⟨eqv₁⟩, cont₁⟩
      simp only [Interact.bind_def, Interact.bind, SpongePlan.bind, streamVerifyAt,
        Log.runOnLog_bind] at h ⊢
      have heqv : ((Equiv.prodCongr eqv₁ (Equiv.refl P₂)).trans (Equiv.prodAssoc _ P₁' P₂)) π =
          ((eqv₁ π.1).1, ((eqv₁ π.1).2, π.2)) := rfl
      rw [heqv] at h
      cases hc : Log.runOnLog ℓR (VAlgo.lift _ (chk (eqv₁ π.1).1)) with
      | none => simp [hc] at h
      | some ok =>
          cases ok with
          | false => simp [hc, Pure.pure, Log.runOnLog] at h
          | true =>
              simp only [hc, Option.bind_some, ↓reduceIte] at h ⊢
              exact ih cont₁ spf cv ((eqv₁ π.1).2, π.2) h

end SpongePlan

/-! ### 7.4 Alignment Predicate (`SpongeAligned`) & Compositional Lemmas -/

/-- Alignment side-conditions pairing a high-level `SoundCert` with a concrete `SpongePlan`:
1. `rp.scale * ε ≤ rateFS` (every round's PoW-scaled soundness loss fits in `rateFS`),
2. `blockRefs (rp.contBlock j) = ∅` (continuation squeeze blocks carry no committed digests),
3. `digests m` are absorbed across the `rp.L + 1` message blocks `rp.encode m raw`,
4. Either `rp.L = 0` with `Subsingleton rp.Raw`, or `δ_msg = 0`. -/
@[reducible] def SpongeAligned {Base : Oracles} {Digest Block Out : Type}
    {BaseH : DigestHash Base Digest} (blockRefs : Block → Finset Digest)
    {SQ : SqueezeSpec Digest Out} (rateFS : ℝ) :
    {Proof α : Type} → {inRoots : Finset Digest} → {outRoots : α → Finset Digest} →
    {P : Pot Base} → {Q : α → Pot Base} → {p : Interact Base α} →
    SoundCert BaseH inRoots outRoots P Q p →
    SpongePlan Block Out SQ Proof p → Prop
  | _, _, _, _, _, _, _, .ret _ _ _ _, _ => True
  | _, _, _, _, _, _, _, .check _ _ _ _ hcont, sp =>
      SpongeAligned blockRefs rateFS hcont sp.2.2
  | _, _, _, _, _, _, _,
    .round ε _ digests _ δ_msg _ _ _ _ _ hcont, sp =>
      let rp := sp.2.1
      rp.scale * ε ≤ rateFS ∧
      (∀ j : Fin rp.S, blockRefs (rp.contBlock j) = ∅) ∧
      (∀ m raw, digests m ⊆ Finset.univ.biUnion (fun j : Fin (rp.L + 1) => blockRefs (rp.encode m raw j))) ∧
      ((rp.L = 0 ∧ Nonempty (Subsingleton rp.Raw)) ∨ (∀ ℓB m, δ_msg ℓB m = 0)) ∧
      (∀ m c, SpongeAligned blockRefs rateFS (hcont m c) (sp.2.2.2 m c))

namespace SpongeAligned

variable {Base : Oracles} {Digest Block Out : Type}
  {BaseH : DigestHash Base Digest} {blockRefs : Block → Finset Digest}
  {SQ : SqueezeSpec Digest Out} {rateFS : ℝ}

theorem reindex {P₁ P₂ α : Type} (e : P₂ ≃ P₁)
    {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    {sc : SoundCert BaseH inRoots outRoots P Q p}
    {sp : SpongePlan Block Out SQ P₁ p}
    (h : SpongeAligned blockRefs rateFS sc sp) :
    SpongeAligned blockRefs rateFS sc (sp.reindex e) := by
  cases sc <;> exact h

theorem monoIn {Proof α : Type} {r₁ r₂ : Finset Digest} (hsub : r₁ ⊆ r₂)
    {outRoots : α → Finset Digest} {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    {sc : SoundCert BaseH r₁ outRoots P Q p}
    {sp : SpongePlan Block Out SQ Proof p}
    (h : SpongeAligned blockRefs rateFS sc sp) :
    SpongeAligned blockRefs rateFS (sc.monoIn hsub) sp := by
  induction sc generalizing Proof r₂ with
  | ret _ _ _ _ => trivial
  | check _ _ _ _ _ ih => exact ih (sp := sp.2.2) hsub h
  | round _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        fun m c => ih m c (Finset.union_subset_union_left hsub) (sp := sp.2.2.2 m c) (h.2.2.2.2 m c)⟩

theorem conseqPre {Proof α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P P' : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (hfrozen : P.Frozen BaseH inRoots)
    (hleP : ∀ ℓB, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB → P'.σ ℓB ≤ P.σ ℓB ∧ P'.δ ℓB ≤ P.δ ℓB)
    {sc : SoundCert BaseH inRoots outRoots P' Q p}
    {sp : SpongePlan Block Out SQ Proof p}
    (h : SpongeAligned blockRefs rateFS sc sp) :
    SpongeAligned blockRefs rateFS (sc.conseqPre hfrozen hleP) sp := by
  cases sc <;> exact h

theorem conseqPost {Proof α : Type} {inRoots : Finset Digest}
    {outRoots outRoots' : α → Finset Digest}
    {P : Pot Base} {Q Q' : α → Pot Base} {p : Interact Base α}
    (hroots' : ∀ a, outRoots' a ⊆ outRoots a)
    (hleQ : ∀ a ℓB, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB → (Q' a).σ ℓB ≤ (Q a).σ ℓB ∧ (Q' a).δ ℓB ≤ (Q a).δ ℓB)
    {sc : SoundCert BaseH inRoots outRoots P Q p}
    {sp : SpongePlan Block Out SQ Proof p}
    (h : SpongeAligned blockRefs rateFS sc sp) :
    SpongeAligned blockRefs rateFS (sc.conseqPost hroots' hleQ) sp := by
  induction sc generalizing Proof with
  | ret _ _ _ _ => trivial
  | check _ _ _ _ _ ih => exact ih hroots' hleQ (sp := sp.2.2) h
  | round _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        fun m c => ih m c hroots' hleQ (sp := sp.2.2.2 m c) (h.2.2.2.2 m c)⟩

theorem zeroWhen {Proof α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (V : Log Base → Prop) (hV : PropFrozen BaseH inRoots V)
    {sc : SoundCert BaseH inRoots outRoots P Q p}
    {sp : SpongePlan Block Out SQ Proof p}
    (h : SpongeAligned blockRefs rateFS sc sp) :
    SpongeAligned blockRefs rateFS (sc.zeroWhen V hV) sp := by
  induction sc generalizing Proof with
  | ret _ _ _ _ => trivial
  | check _ _ _ _ _ ih => exact ih hV (sp := sp.2.2) h
  | round _ _ _ _ _ _ _ _ _ _ _ ih =>
      refine ⟨h.1, h.2.1, h.2.2.1, ?_,
        fun m c => ih m c (PropFrozen.mono Finset.subset_union_left hV) (sp := sp.2.2.2 m c) (h.2.2.2.2 m c)⟩
      rcases h.2.2.2.1 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr fun ℓB m => by simp [h2 ℓB m]

theorem bind {P₁ P₂ α β : Type} {inRoots : Finset Digest}
    {midRoots : α → Finset Digest} {outRoots : β → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {R : β → Pot Base}
    {m : Interact Base α} {f : α → Interact Base β}
    {cm : SoundCert BaseH inRoots midRoots P Q m}
    {cf : ∀ a, SoundCert BaseH (midRoots a) outRoots (Q a) R (f a)}
    {spm : SpongePlan Block Out SQ P₁ m}
    {spf : ∀ a, SpongePlan Block Out SQ P₂ (f a)}
    (hm : SpongeAligned blockRefs rateFS cm spm)
    (hf : ∀ a, SpongeAligned blockRefs rateFS (cf a) (spf a)) :
    SpongeAligned blockRefs rateFS (cm.bind cf) (spm.bind spf) := by
  induction cm generalizing P₁ with
  | ret a hroots hfrozen hle =>
      exact reindex ((Equiv.prodCongr spm.down (Equiv.refl P₂)).trans (Equiv.punitProd P₂))
        (conseqPre hfrozen hle (monoIn hroots (hf a)))
  | check _ _ _ _ _ ih => exact ih (spm := spm.2.2) hm hf
  | round _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
        fun msg c => ih msg c (spm := spm.2.2.2 msg c) (hm.2.2.2.2 msg c) hf⟩

theorem loop {S StepP : Type} (n : ℕ)
    {roots : Fin (n + 1) → S → Finset Digest}
    {P : Fin (n + 1) → S → Pot Base}
    {step : Fin n → S → Interact Base S}
    (hlast : ∀ s, (P (Fin.last n) s).Frozen BaseH (roots (Fin.last n) s))
    {cstep : ∀ (i : Fin n) (s : S),
      SoundCert BaseH (roots i.castSucc s) (roots i.succ) (P i.castSucc s) (P i.succ) (step i s)}
    {spstep : ∀ (i : Fin n) (s : S), SpongePlan Block Out SQ StepP (step i s)}
    (hstep : ∀ i s, SpongeAligned blockRefs rateFS (cstep i s) (spstep i s))
    (s₀ : S) :
    SpongeAligned blockRefs rateFS
      (SoundCert.loop n hlast cstep s₀) (SpongePlan.loop n spstep s₀) := by
  induction n generalizing s₀ with
  | zero => trivial
  | succ n ih =>
      exact reindex _ (bind (hstep 0 s₀) fun s₁ =>
        ih (fun s => hlast s) (fun i s => hstep i.succ s) s₁)

theorem dloop {X : ℕ → Type} {StepP : ℕ → Type}
    (roots : (k : ℕ) → X k → Finset Digest)
    (P : (k : ℕ) → X k → Pot Base)
    {step : (k : ℕ) → X (k + 1) → Interact Base (X k)}
    (h0 : ∀ x : X 0, (P 0 x).Frozen BaseH (roots 0 x))
    {cstep : ∀ (k : ℕ) (x : X (k + 1)),
      SoundCert BaseH (roots (k + 1) x) (roots k) (P (k + 1) x) (P k) (step k x)}
    {spstep : ∀ (k : ℕ) (x : X (k + 1)), SpongePlan Block Out SQ (StepP k) (step k x)}
    (hstep : ∀ k x, SpongeAligned blockRefs rateFS (cstep k x) (spstep k x)) :
    ∀ (n : ℕ) (x : X n),
      SpongeAligned blockRefs rateFS
        (SoundCert.dloop roots P step h0 cstep n x) (SpongePlan.dloop spstep n x)
  | 0, _ => trivial
  | k + 1, x => bind (hstep k x) (fun y => dloop roots P h0 hstep k y)

theorem conseq {Proof α : Type} {inRoots : Finset Digest}
    {outRoots outRoots' : α → Finset Digest}
    {P P' : Pot Base} {Q Q' : α → Pot Base} {p : Interact Base α}
    (hfrozen : P.Frozen BaseH inRoots)
    (hleP : ∀ ℓB, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB → P'.σ ℓB ≤ P.σ ℓB ∧ P'.δ ℓB ≤ P.δ ℓB)
    (hroots' : ∀ a, outRoots' a ⊆ outRoots a)
    (hleQ : ∀ a ℓB, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB → (Q' a).σ ℓB ≤ (Q a).σ ℓB ∧ (Q' a).δ ℓB ≤ (Q a).δ ℓB)
    {sc : SoundCert BaseH inRoots outRoots P' Q p}
    {sp : SpongePlan Block Out SQ Proof p}
    (h : SpongeAligned blockRefs rateFS sc sp) :
    SpongeAligned blockRefs rateFS (sc.conseq hfrozen hleP hroots' hleQ) sp :=
  conseqPre hfrozen hleP (conseqPost hroots' hleQ h)

theorem orBool {Proof α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (B : Log Base → Prop) (hB : PropFrozen BaseH inRoots B)
    {sc : SoundCert BaseH inRoots outRoots P Q p}
    {sp : SpongePlan Block Out SQ Proof p}
    (h : SpongeAligned blockRefs rateFS sc sp) :
    SpongeAligned blockRefs rateFS (sc.orBool B hB) sp := by
  induction sc generalizing Proof with
  | ret _ _ _ _ => trivial
  | check _ _ _ _ _ ih => exact ih hB (sp := sp.2.2) h
  | round _ _ _ _ _ _ _ _ _ _ _ ih =>
      refine ⟨h.1, h.2.1, h.2.2.1, ?_,
        fun m c => ih m c (PropFrozen.mono Finset.subset_union_left hB) (sp := sp.2.2.2 m c) (h.2.2.2.2 m c)⟩
      rcases h.2.2.2.1 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr fun ℓB m => by simp [h2 ℓB m]

theorem frame {Proof α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (B V : Log Base → Prop)
    (hB : PropFrozen BaseH inRoots B) (hV : PropFrozen BaseH inRoots V)
    {sc : SoundCert BaseH inRoots outRoots P Q p}
    {sp : SpongePlan Block Out SQ Proof p}
    (h : SpongeAligned blockRefs rateFS sc sp) :
    SpongeAligned blockRefs rateFS (sc.frame B V hB hV) sp :=
  orBool B hB (zeroWhen V hV h)

theorem bindUnitLeft {P₂ α β : Type} {inRoots : Finset Digest}
    {midRoots : α → Finset Digest} {outRoots : β → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {R : β → Pot Base}
    {m : Interact Base α} {f : α → Interact Base β}
    {cm : SoundCert BaseH inRoots midRoots P Q m}
    {cf : ∀ a, SoundCert BaseH (midRoots a) outRoots (Q a) R (f a)}
    {spm : SpongePlan Block Out SQ Unit m}
    {spf : ∀ a, SpongePlan Block Out SQ P₂ (f a)}
    (hm : SpongeAligned blockRefs rateFS cm spm)
    (hf : ∀ a, SpongeAligned blockRefs rateFS (cf a) (spf a)) :
    SpongeAligned blockRefs rateFS (cm.bind cf) (spm.bindUnitLeft spf) :=
  reindex _ (bind hm hf)

theorem bindUnitRight {P₁ α β : Type} {inRoots : Finset Digest}
    {midRoots : α → Finset Digest} {outRoots : β → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {R : β → Pot Base}
    {m : Interact Base α} {f : α → Interact Base β}
    {cm : SoundCert BaseH inRoots midRoots P Q m}
    {cf : ∀ a, SoundCert BaseH (midRoots a) outRoots (Q a) R (f a)}
    {spm : SpongePlan Block Out SQ P₁ m}
    {spf : ∀ a, SpongePlan Block Out SQ Unit (f a)}
    (hm : SpongeAligned blockRefs rateFS cm spm)
    (hf : ∀ a, SpongeAligned blockRefs rateFS (cf a) (spf a)) :
    SpongeAligned blockRefs rateFS (cm.bind cf) (spm.bindUnitRight spf) :=
  reindex _ (bind hm hf)

end SpongeAligned

/-! ### 7.5 Multi-Block Absorb & Multi-Block Squeeze Lowering (`lowerPlan`, `lowerCert`, `lower_sim`) -/

/-- Pure data `AtomicPlan` for `1` absorb block + `S` continuation squeezes (zero potentials!). -/
private def squeezePlan {Base : Oracles} {Block Out P' Chal α : Type}
    (accept : Chal → Bool) :
    (S : ℕ) → {Raw₀ : Type} →
    (encode₀ : Raw₀ → Block) → Function.Injective encode₀ →
    (Fin S → Block) →
    ((Fin (S + 1) → Out) → Bool) →
    ((Fin (S + 1) → Out) → Chal) →
    (Raw₀ → Chal → AtomicPlan Base Block Out P' α) →
    AtomicPlan Base Block Out (Raw₀ × P') α
  | 0, _, encode₀, encode₀_inj, _, powAccept, decode, contPlan =>
      .step (fun rp => some rp) encode₀ encode₀_inj
        (fun _ out => powAccept (Fin.cons out Fin.elim0) && accept (decode (Fin.cons out Fin.elim0)))
        (fun r₀ out => contPlan r₀ (decode (Fin.cons out Fin.elim0)))
  | S' + 1, _, encode₀, encode₀_inj, contBlk, powAccept, decode, contPlan =>
      .step (fun rp => some rp) encode₀ encode₀_inj (fun _ _ => true)
        (fun r₀ out₀ =>
          (squeezePlan accept S'
            (fun _ : Unit => contBlk 0) (fun _ _ _ => Subsingleton.elim _ _)
            (fun j => contBlk j.succ)
            (fun tail => powAccept (Fin.cons out₀ tail))
            (fun tail => decode (Fin.cons out₀ tail))
            (fun _ c => contPlan r₀ c)).filterMapProof (fun π' => some ((), π')))

private theorem enc_succ_inj {Block MR : Type} {k' : ℕ}
    {enc : MR → Fin (k' + 2) → Block} (hinj : Function.Injective enc) (b₀ : Block) :
    Function.Injective (fun (mr' : { mr : MR // enc mr 0 = b₀ }) (j : Fin (k' + 1)) => enc mr'.1 j.succ) :=
  fun x y h => Subtype.ext (hinj (funext fun j => by
    cases j using Fin.cases with
    | zero => exact x.2.trans y.2.symm
    | succ j' => exact congrFun h j'))

/-- Pure data `AtomicPlan` for `k + 1` absorb blocks + `S` continuation squeezes (zero potentials!). -/
private def absorbPlan {Base : Oracles} {Block Out P' Chal α : Type}
    (S : ℕ) (contBlk : Fin S → Block) (accept : Chal → Bool)
    (powAccept : (Fin (S + 1) → Out) → Bool)
    (decode : (Fin (S + 1) → Out) → Chal) :
    (k : ℕ) → (MR : Type) →
    (enc : MR → Fin (k + 1) → Block) → Function.Injective enc →
    (MR → Chal → AtomicPlan Base Block Out P' α) →
    AtomicPlan Base Block Out (MR × P') α
  | 0, MR, enc, hinj, contPlan =>
      squeezePlan accept S (fun mr : MR => enc mr 0)
        (fun _ _ h => hinj (funext fun j => by rw [Fin.eq_zero j]; exact h))
        contBlk powAccept decode contPlan
  | k' + 1, MR, enc, hinj, contPlan =>
      .step (fun mp => some (enc mp.1 0, mp)) id Function.injective_id (fun _ _ => true)
        (fun b₀ _ =>
          (absorbPlan S contBlk accept powAccept decode k' { mr : MR // enc mr 0 = b₀ }
            (fun mr' j => enc mr'.1 j.succ) (enc_succ_inj hinj b₀)
            (fun mr' c => contPlan mr'.1 c)).filterMapProof fun mp =>
              if h : enc mp.1 0 = b₀ then some (⟨mp.1, h⟩, mp.2) else none)

/-- Pure data `AtomicPlan` lowered from `SpongePlan` (independent of `SoundCert`!). -/
private def lowerPlan {Base : Oracles} {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} :
    {Proof α : Type} → {p : Interact Base α} →
    SpongePlan Block Out SQ Proof p →
    AtomicPlan Base Block Out Proof α
  | _, _, .ret a, _ => .ret a
  | _, _, .check chk _, sp =>
      .check (fun π => some (sp.2.1.down π)) chk (lowerPlan sp.2.2)
  | _, _, .round _ accept _, sp =>
      let rp := sp.2.1
      (absorbPlan rp.S rp.contBlock accept rp.powAccept rp.decode rp.L (_ × rp.Raw)
        (fun mr => rp.encode mr.1 mr.2) rp.encode_inj
        (fun mr c => lowerPlan (sp.2.2.2 mr.1 c))).filterMapProof
        (fun π => some (sp.2.2.1.down π))

/-- Verifier simulation for `squeezePlan` (opaque `Prop` theorem!). -/
private theorem squeeze_sim {Base : Oracles} {Digest Block Out P' Chal α : Type}
    (SQ : SqueezeSpec Digest Out) (accept : Chal → Bool)
    (S : ℕ) {Raw₀ : Type}
    (encode₀ : Raw₀ → Block) (encode₀_inj : Function.Injective encode₀)
    (contBlk : Fin S → Block)
    (powAccept : (Fin (S + 1) → Out) → Bool)
    (decode : (Fin (S + 1) → Out) → Chal)
    (nextVer : Raw₀ → Chal → Digest → P' → VAlgo (realOracles Base Block SQ) (Option α))
    (contPlan : Raw₀ → Chal → AtomicPlan Base Block Out P' α)
    (hcont : ∀ r₀ c ℓR cv π' a,
      Log.runOnLog ℓR (nextVer r₀ c cv π') = some (some a) →
      Log.runOnLog ℓR ((contPlan r₀ c).streamVerify SQ cv π') = some (some a)) :
    ∀ ℓR cv (rp : Raw₀ × P') a,
      Log.runOnLog ℓR (do
        let (outs, cvNext) ← SpongePlan.runSqueeze SQ S contBlk cv (encode₀ rp.1)
        if powAccept outs && accept (decode outs) then
          nextVer rp.1 (decode outs) cvNext rp.2
        else
          pure none) = some (some a) →
      Log.runOnLog ℓR ((squeezePlan accept S encode₀ encode₀_inj contBlk powAccept decode contPlan).streamVerify
        SQ cv rp) = some (some a) := by
  induction S generalizing Raw₀ with
  | zero =>
      rintro ℓR cv ⟨r₀, π'⟩ a hver
      simp only [SpongePlan.runSqueeze, Log.runOnLog_bind, VAlgo.call,
        Pure.pure, Log.runOnLog] at hver
      cases hlook : Log.lookup ℓR .fs (cv, encode₀ r₀) with
      | none => simp [hlook] at hver
      | some out =>
          simp only [hlook, Option.bind_some] at hver
          simp only [squeezePlan, AtomicPlan.streamVerify, Log.runOnLog_bind, VAlgo.call,
            Log.runOnLog, hlook, Option.bind_some]
          by_cases ha : (powAccept (Fin.cons out Fin.elim0) &&
              accept (decode (Fin.cons out Fin.elim0))) = true
          · simp only [ha, ↓reduceIte] at hver ⊢
            exact hcont r₀ _ ℓR (SQ.nextState out) π' a hver
          · simp [ha, Log.runOnLog] at hver
  | succ S' ih =>
      rintro ℓR cv ⟨r₀, π'⟩ a hver
      simp only [SpongePlan.runSqueeze, Log.runOnLog_bind, VAlgo.call, Log.runOnLog] at hver
      cases hlook : Log.lookup ℓR .fs (cv, encode₀ r₀) with
      | none => simp [hlook] at hver
      | some out₀ =>
          simp only [hlook, Option.bind_some] at hver
          simp only [squeezePlan, AtomicPlan.streamVerify, Log.runOnLog_bind, VAlgo.call,
            Log.runOnLog, hlook, Option.bind_some, ↓reduceIte]
          rw [AtomicPlan.streamVerify_filterMapProof SQ (fun π' => some ((), π'))
            _ (SQ.nextState out₀) rfl]
          refine ih (fun _ : Unit => contBlk 0) (fun _ _ _ => Subsingleton.elim _ _)
            (fun j => contBlk j.succ)
            (fun tail => powAccept (Fin.cons out₀ tail))
            (fun tail => decode (Fin.cons out₀ tail))
            (fun _ c => nextVer r₀ c) (fun _ c => contPlan r₀ c)
            (fun _ c => hcont r₀ c) ℓR (SQ.nextState out₀) ((), π') a ?_
          rw [Log.runOnLog_bind]
          cases hrs : Log.runOnLog ℓR (SpongePlan.runSqueeze SQ S'
              (fun j => contBlk j.succ) (SQ.nextState out₀) (contBlk 0)) with
          | none => simp [hrs] at hver
          | some pair =>
              simp only [hrs, Option.bind_some, Pure.pure, Log.runOnLog] at hver ⊢
              exact hver

/-- Verifier simulation for `absorbPlan` (opaque `Prop` theorem!). -/
private theorem absorb_sim {Base : Oracles} {Digest Block Out P' Chal α : Type}
    (SQ : SqueezeSpec Digest Out)
    (S : ℕ) (contBlk : Fin S → Block) (accept : Chal → Bool)
    (powAccept : (Fin (S + 1) → Out) → Bool)
    (decode : (Fin (S + 1) → Out) → Chal)
    (k : ℕ) (MR : Type)
    (enc : MR → Fin (k + 1) → Block) (hinj : Function.Injective enc)
    (nextVer : MR → Chal → Digest → P' → VAlgo (realOracles Base Block SQ) (Option α))
    (contPlan : MR → Chal → AtomicPlan Base Block Out P' α)
    (hcont : ∀ mr c ℓR cv π' a,
      Log.runOnLog ℓR (nextVer mr c cv π') = some (some a) →
      Log.runOnLog ℓR ((contPlan mr c).streamVerify SQ cv π') = some (some a)) :
    ∀ ℓR cv (mp : MR × P') a,
      Log.runOnLog ℓR (do
        let (cv_L, lastBlk) ← SpongePlan.runAbsorbPrefix SQ k (enc mp.1) cv
        let (outs, cvNext) ← SpongePlan.runSqueeze SQ S contBlk cv_L lastBlk
        if powAccept outs && accept (decode outs) then
          nextVer mp.1 (decode outs) cvNext mp.2
        else
          pure none) = some (some a) →
      Log.runOnLog ℓR ((absorbPlan S contBlk accept powAccept decode k MR enc hinj contPlan).streamVerify
        SQ cv mp) = some (some a) := by
  induction k generalizing MR with
  | zero =>
      intro ℓR cv mp a hver
      exact squeeze_sim SQ accept S (fun mr : MR => enc mr 0) _ contBlk powAccept decode
        nextVer contPlan hcont ℓR cv mp a hver
  | succ k' ih =>
      rintro ℓR cv ⟨mr, π'⟩ a hver
      rw [SpongePlan.runAbsorbPrefix, bind_assoc, Log.runOnLog_bind] at hver
      simp only [VAlgo.call, Log.runOnLog] at hver
      cases hlook : Log.lookup ℓR .fs (cv, enc mr 0) with
      | none => simp [hlook] at hver
      | some out₀ =>
          simp only [hlook, Option.bind_some] at hver
          have hg : (if h : enc mr 0 = enc mr 0 then
              some ((⟨mr, h⟩ : { m : MR // enc m 0 = enc mr 0 }), π') else none) =
              some (⟨mr, rfl⟩, π') := by simp
          dsimp only [absorbPlan, AtomicPlan.streamVerify, id_eq]
          simp only [Log.runOnLog_bind, VAlgo.call, Log.runOnLog, hlook, Option.bind_some, ↓reduceIte]
          rw [AtomicPlan.streamVerify_filterMapProof SQ
            (fun (mp : MR × P') => if h : enc mp.1 0 = enc mr 0 then
              some ((⟨mp.1, h⟩ : { m : MR // enc m 0 = enc mr 0 }), mp.2) else none)
            _ (SQ.nextState out₀) hg]
          exact ih { m : MR // enc m 0 = enc mr 0 } (fun mr' j => enc mr'.1 j.succ)
            (enc_succ_inj hinj (enc mr 0))
            (fun mr' c => nextVer mr'.1 c) (fun mr' c => contPlan mr'.1 c)
            (fun mr' c => hcont mr'.1 c) ℓR (SQ.nextState out₀) (⟨mr, rfl⟩, π') a hver

/-- Verifier simulation for `lowerPlan` (opaque `Prop` theorem!). -/
private theorem lower_sim {Base : Oracles} {Digest Block Out : Type}
    (SQ : SqueezeSpec Digest Out)
    {Proof α : Type} {p : Interact Base α}
    (sp : SpongePlan Block Out SQ Proof p) :
    ∀ ℓR cv π a,
      Log.runOnLog ℓR (SpongePlan.streamVerifyAt SQ cv sp π) = some (some a) →
      Log.runOnLog ℓR ((lowerPlan sp).streamVerify SQ cv π) = some (some a) := by
  induction p generalizing Proof with
  | ret a' =>
      intro _ _ _ _ h
      exact h
  | check chk k ih =>
      rcases sp with ⟨P', ⟨eqv⟩, spCont⟩
      intro ℓR cv π a hver
      simp only [SpongePlan.streamVerifyAt, Log.runOnLog_bind] at hver
      simp only [lowerPlan, AtomicPlan.streamVerify, Log.runOnLog_bind]
      cases hchk : Log.runOnLog ℓR (VAlgo.lift (baseHom Base Block SQ) (chk (eqv π).1)) with
      | none => simp [hchk] at hver
      | some b =>
          cases b with
          | false => simp [hchk, Pure.pure, Log.runOnLog] at hver
          | true =>
              simp only [hchk, Option.bind_some, ↓reduceIte] at hver ⊢
              exact ih spCont ℓR cv (eqv π).2 a hver
  | round d accept k ih =>
      rcases sp with ⟨P', rp, ⟨eqv⟩, spCont⟩
      intro ℓR cv π a hver
      simp only [lowerPlan]
      rw [AtomicPlan.streamVerify_filterMapProof SQ (fun π => some (eqv π)) _ cv rfl]
      exact absorb_sim SQ rp.S rp.contBlock accept rp.powAccept rp.decode rp.L (_ × rp.Raw)
        (fun mr => rp.encode mr.1 mr.2) rp.encode_inj
        (fun mr c cv' π' => SpongePlan.streamVerifyAt SQ cv' (spCont mr.1 c) π')
        (fun mr c => lowerPlan (spCont mr.1 c))
        (fun mr c => ih mr.1 c (spCont mr.1 c)) ℓR cv (eqv π) a hver

/-- `AtomicCert` builder for `squeezePlan` using Doob conditional expectation in `.δ`! -/
private def squeezeCert {Base : Oracles} {Digest Block Out P' Chal α : Type}
    {BaseH : DigestHash Base Digest} {blockRefs : Block → Finset Digest}
    {SQ : SqueezeSpec Digest Out} {rateFS : ℝ} (hrate0 : 0 ≤ rateFS)
    {Q : α → Pot Base} (accept : Chal → Bool) :
    (S : ℕ) → {Raw₀ : Type} →
    {accRoots : Finset Digest} → {P₀ : Pot Base} → P₀.Frozen BaseH accRoots →
    (encode₀ : Raw₀ → Block) → (encode₀_inj : Function.Injective encode₀) →
    (contBlk : Fin S → Block) → (∀ j : Fin S, blockRefs (contBlk j) = ∅) →
    (powAccept : (Fin (S + 1) → Out) → Bool) →
    (decode : (Fin (S + 1) → Out) → Chal) →
    (PM_r : Raw₀ → Chal → Pot Base) →
    (∀ r₀ c, (PM_r r₀ c).Frozen BaseH (accRoots ∪ blockRefs (encode₀ r₀))) →
    (δ_r : Log Base → Raw₀ → ℝ) →
    (∀ ℓB r₀, 0 ≤ δ_r ℓB r₀) →
    (∀ ℓB (T : Finset Raw₀), Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
      ∑ r₀ ∈ T, δ_r ℓB r₀ ≤ P₀.δ ℓB) →
    (∀ r₀ ℓB i x y,
      CleanStepAvoiding BaseH (accRoots ∪ blockRefs (encode₀ r₀)) ℓB i x y →
      δ_r (Log.snoc ℓB i x y) r₀ = δ_r ℓB r₀) →
    (∀ ℓB r₀, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
      (Draw.vec (S + 1) SQ.dist).mean (fun outs =>
        if powAccept outs && accept (decode outs) then
          max ((PM_r r₀ (decode outs)).σ ℓB - P₀.σ ℓB) 0 + (PM_r r₀ (decode outs)).δ ℓB
        else 0) ≤ rateFS + δ_r ℓB r₀) →
    {contPlan : Raw₀ → Chal → AtomicPlan Base Block Out P' α} →
    (∀ r₀ c, AtomicCert BaseH blockRefs SQ rateFS
      (accRoots ∪ blockRefs (encode₀ r₀)) (PM_r r₀ c) Q (contPlan r₀ c)) →
    AtomicCert BaseH blockRefs SQ rateFS accRoots P₀ Q
      (squeezePlan accept S encode₀ encode₀_inj contBlk powAccept decode contPlan)
  | 0, _, _, _, hfr₀, _, _, _, _, powAccept, decode, PM_r, _, δ_r, hδ_nn, hδ_sum, hδ_fr,
    hdrift_vec, _, contCert =>
      .step (fun r₀ out => PM_r r₀ (decode (Fin.cons out Fin.elim0)))
        δ_r hδ_nn hδ_sum hδ_fr hfr₀
        (fun ℓB r₀ hnd hcl => by
          have hd := hdrift_vec ℓB r₀ hnd hcl
          simp only [Draw.mean_vec_succ, Draw.mean_vec_zero] at hd
          exact hd)
        (fun r₀ out => contCert r₀ (decode (Fin.cons out Fin.elim0)))
  | S' + 1, _, accRoots, P₀, hfr₀, encode₀, _, contBlk, hcontEmpty, powAccept, decode,
    PM_r, hPM_fr, δ_r, hδ_nn, hδ_sum, hδ_fr, hdrift_vec, _, contCert =>
      let gain := fun r₀ (out₀ : Out) (ℓB : Log Base) (tail : Fin (S' + 1) → Out) =>
        if powAccept (Fin.cons out₀ tail) && accept (decode (Fin.cons out₀ tail)) then
          max ((PM_r r₀ (decode (Fin.cons out₀ tail))).σ ℓB - P₀.σ ℓB) 0 +
            (PM_r r₀ (decode (Fin.cons out₀ tail))).δ ℓB
        else 0
      let P_mid := fun r₀ (out₀ : Out) => ({
        σ := P₀.σ
        δ := fun ℓB => (Draw.vec (S' + 1) SQ.dist).mean (gain r₀ out₀ ℓB)
        σ_nonneg := P₀.σ_nonneg
        δ_nonneg := fun ℓB => (Draw.vec (S' + 1) SQ.dist).mean_nonneg fun tail _ => by
          dsimp only [gain]
          split_ifs
          · exact add_nonneg (le_max_right _ _) ((PM_r _ _).δ_nonneg ℓB)
          · exact le_rfl } : Pot Base)
      have hP_mid_fr : ∀ r₀ out₀, (P_mid r₀ out₀).Frozen BaseH (accRoots ∪ blockRefs (encode₀ r₀)) :=
        fun r₀ out₀ ℓB i x y hc => by
          have hσ := (hfr₀ ℓB i x y (hc.mono Finset.subset_union_left)).1
          refine ⟨hσ, (Draw.vec (S' + 1) SQ.dist).mean_congr fun tail _ => ?_⟩
          have ⟨hPMσ, hPMδ⟩ := hPM_fr r₀ (decode (Fin.cons out₀ tail)) ℓB i x y hc
          dsimp only [gain]
          rw [hσ, hPMσ, hPMδ]
      .step P_mid δ_r hδ_nn hδ_sum hδ_fr hfr₀
        (fun ℓB r₀ hnd hcl => by
          have hd := hdrift_vec ℓB r₀ hnd hcl
          rw [Draw.mean_vec_succ] at hd
          refine (SQ.dist.mean_congr fun out₀ _ => ?_).le.trans hd
          simp [P_mid, gain])
        (fun r₀ out₀ =>
          (squeezeCert hrate0 accept S' (hP_mid_fr r₀ out₀)
            (fun _ : Unit => contBlk 0) (fun _ _ _ => Subsingleton.elim _ _)
            (fun j => contBlk j.succ) (fun j => hcontEmpty j.succ)
            (fun tail => powAccept (Fin.cons out₀ tail))
            (fun tail => decode (Fin.cons out₀ tail))
            (fun _ c => PM_r r₀ c)
            (fun _ c => (hPM_fr r₀ c).mono (by simp [hcontEmpty 0]))
            (fun ℓB _ => (P_mid r₀ out₀).δ ℓB)
            (fun ℓB _ => (P_mid r₀ out₀).δ_nonneg ℓB)
            (fun ℓB T _ _ => by
              have hsub : T ⊆ ({()} : Finset Unit) := fun _ _ => by simp
              calc ∑ _ ∈ T, (P_mid r₀ out₀).δ ℓB
                  ≤ ∑ _ ∈ ({()} : Finset Unit), (P_mid r₀ out₀).δ ℓB :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (P_mid r₀ out₀).δ_nonneg ℓB
                _ = (P_mid r₀ out₀).δ ℓB := by simp)
            (fun _ ℓB i x y hc =>
              (hP_mid_fr r₀ out₀ ℓB i x y (hc.mono (by simp [hcontEmpty 0]))).2)
            (fun ℓB _ _ _ => by dsimp only [P_mid, gain]; linarith)
            (fun _ c => (contCert r₀ c).monoIn (by simp [hcontEmpty 0]))).filterMapProof _)

/-- `AtomicCert` builder for `absorbPlan` when `δ = 0`! -/
private def absorbCert {Base : Oracles} {Digest Block Out P' Chal α : Type}
    {BaseH : DigestHash Base Digest} {blockRefs : Block → Finset Digest}
    {SQ : SqueezeSpec Digest Out} {rateFS : ℝ} (hrate0 : 0 ≤ rateFS)
    {Q : α → Pot Base}
    (S : ℕ) (contBlk : Fin S → Block) (hcontEmpty : ∀ j : Fin S, blockRefs (contBlk j) = ∅)
    (accept : Chal → Bool)
    (powAccept : (Fin (S + 1) → Out) → Bool)
    (decode : (Fin (S + 1) → Out) → Chal)
    {σ₀ : Log Base → ℝ} (hσ_nn : ∀ ℓB, 0 ≤ σ₀ ℓB) :
    (k : ℕ) → (MR : Type) → (accRoots : Finset Digest) →
    (Pot.ofScore σ₀ (hσ := hσ_nn)).Frozen BaseH accRoots →
    (enc : MR → Fin (k + 1) → Block) → (hinj : Function.Injective enc) →
    (targetRoots : MR → Finset Digest) →
    (∀ mr : MR,
      targetRoots mr ⊆ accRoots ∪ Finset.univ.biUnion (fun j : Fin (k + 1) => blockRefs (enc mr j))) →
    (PM_mr : MR → Chal → Pot Base) →
    (∀ mr c, (PM_mr mr c).Frozen BaseH (targetRoots mr)) →
    (∀ ℓB mr, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
      (Draw.vec (S + 1) SQ.dist).mean (fun outs =>
        if powAccept outs && accept (decode outs) then
          max ((PM_mr mr (decode outs)).σ ℓB - σ₀ ℓB) 0 + (PM_mr mr (decode outs)).δ ℓB
        else 0) ≤ rateFS) →
    {contPlan : MR → Chal → AtomicPlan Base Block Out P' α} →
    (∀ mr c, AtomicCert BaseH blockRefs SQ rateFS (targetRoots mr) (PM_mr mr c) Q (contPlan mr c)) →
    AtomicCert BaseH blockRefs SQ rateFS accRoots (Pot.ofScore σ₀ (hσ := hσ_nn)) Q
      (absorbPlan S contBlk accept powAccept decode k MR enc hinj contPlan)
  | 0, MR, accRoots, hfr₀, enc, hinj, targetRoots, hdig, PM_mr, hPM_fr, hdrift_vec, _, contCert =>
      have hsub0 : ∀ mr : MR, targetRoots mr ⊆ accRoots ∪ blockRefs (enc mr 0) := fun mr d hd => by
        rcases Finset.mem_union.mp (hdig mr hd) with ha | hb
        · exact Finset.mem_union_left _ ha
        · rcases Finset.mem_biUnion.mp hb with ⟨j, _, hj⟩
          rw [Fin.eq_zero j] at hj
          exact Finset.mem_union_right _ hj
      squeezeCert hrate0 accept S hfr₀ (fun mr : MR => enc mr 0)
        (fun mr₁ mr₂ h => hinj (funext fun j => by rw [Fin.eq_zero j]; exact h))
        contBlk hcontEmpty powAccept decode PM_mr
        (fun mr c => (hPM_fr mr c).mono (hsub0 mr))
        (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ _ _ _ => by simp [Pot.ofScore])
        (fun _ _ _ _ _ _ => rfl)
        (fun ℓB mr hnd hcl => (hdrift_vec ℓB mr hnd hcl).trans_eq (add_zero rateFS).symm)
        (fun mr c => (contCert mr c).monoIn (hsub0 mr))
  | k' + 1, MR, accRoots, hfr₀, enc, hinj, targetRoots, hdig, PM_mr, hPM_fr, hdrift_vec,
    _, contCert =>
      .step (fun _ _ => Pot.ofScore σ₀ (hσ := hσ_nn)) (fun _ _ => 0)
        (fun _ _ => le_rfl) (fun _ _ _ _ => by simp [Pot.ofScore])
        (fun _ _ _ _ _ _ => rfl) hfr₀
        (fun _ _ _ _ => by simp [Pot.ofScore, hrate0])
        (fun b₀ _ =>
          (absorbCert hrate0 S contBlk hcontEmpty accept powAccept decode hσ_nn
            k' { mr : MR // enc mr 0 = b₀ } (accRoots ∪ blockRefs b₀)
            (hfr₀.mono Finset.subset_union_left)
            (fun mr' j => enc mr'.1 j.succ)
            (fun x y h => Subtype.ext (hinj (funext fun j => by
              cases j using Fin.cases with
              | zero => exact x.2.trans y.2.symm
              | succ j' => exact congrFun h j')))
            (fun mr' => targetRoots mr'.1)
            (fun mr' d hd => by
              rcases Finset.mem_union.mp (hdig mr'.1 hd) with ha | hb
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
              · rcases Finset.mem_biUnion.mp hb with ⟨j, _, hj⟩
                cases j using Fin.cases with
                | zero =>
                    rw [mr'.2] at hj
                    exact Finset.mem_union_left _ (Finset.mem_union_right _ hj)
                | succ j' =>
                    exact Finset.mem_union_right _
                      (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hj⟩))
            (fun mr' c => PM_mr mr'.1 c) (fun mr' c => hPM_fr mr'.1 c)
            (fun ℓB mr' hnd hcl => hdrift_vec ℓB mr'.1 hnd hcl)
            (fun mr' c => contCert mr'.1 c)).filterMapProof _)

/-- **Main Lowering Certificate (`lowerCert`):** compiles any aligned `(SoundCert, SpongePlan)`
into an `AtomicCert` on `lowerPlan sp`! -/
private def lowerCert {Base : Oracles} {Digest Block Out : Type}
    {BaseH : DigestHash Base Digest} {blockRefs : Block → Finset Digest}
    {SQ : SqueezeSpec Digest Out} {rateFS : ℝ} (hrate0 : 0 ≤ rateFS)
    {Proof α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (sc : SoundCert BaseH inRoots outRoots P Q p)
    (sp : SpongePlan Block Out SQ Proof p)
    (halign : SpongeAligned blockRefs rateFS sc sp) :
    AtomicCert BaseH blockRefs SQ rateFS inRoots P Q (lowerPlan sp) :=
  match sc, sp, halign with
  | .ret a _ hfrozen hle, _, _ =>
      .ret a hfrozen hle
  | .check PM hfrozen hbackward hle hcont, sp, halign =>
      .check PM hfrozen hbackward hle (lowerCert hrate0 hcont sp.2.2 halign)
  | .round (Msg := Msg) (d := d) (accept := accept) ε _ digests PM δ_msg
      hδ_nn hδ_sum hδ_fr hfrozen hdrift hcont,
    sp, halign =>
      match sp, halign with
      | ⟨_, ⟨Raw, L, S, encode, encode_inj, contBlock, powAccept, decode,
         scale, scale_nn, scale_le1, dist_le⟩, ⟨eqv⟩, spCont⟩,
        ⟨hscale, hcontEmpty, hdigests, hmode, halignCont⟩ =>
          let lc := fun m c => lowerCert hrate0 (hcont m c) (spCont m c) (halignCont m c)
          have hdrift_scaled : ∀ ℓB (mr : Msg × Raw),
              Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
              (Draw.vec (S + 1) SQ.dist).mean (fun outs =>
                if powAccept outs && accept (decode outs) then
                  max ((PM mr.1 (decode outs)).σ ℓB - P.σ ℓB) 0 +
                    (PM mr.1 (decode outs)).δ ℓB
                else 0) ≤
              rateFS + δ_msg ℓB mr.1 := by
            intro ℓB mr hnd hcl
            have hdl := dist_le
              (fun c => max ((PM mr.1 c).σ ℓB - P.σ ℓB) 0 + (PM mr.1 c).δ ℓB)
              (fun c _ => add_nonneg (le_max_right _ _) ((PM mr.1 c).δ_nonneg ℓB))
            have hd := mul_le_mul_of_nonneg_left (hdrift ℓB mr.1 hnd hcl) scale_nn
            have hδ_le : scale * δ_msg ℓB mr.1 ≤ 1 * δ_msg ℓB mr.1 :=
              mul_le_mul_of_nonneg_right scale_le1 (hδ_nn ℓB mr.1)
            linarith
          if hL0 : L = 0 ∧ Nonempty (Subsingleton Raw) then
            match L, encode, encode_inj, hdigests, hL0.1 with
            | 0, encode, encode_inj, hdigests, rfl =>
                have hsub0 : ∀ mr : Msg × Raw,
                    inRoots ∪ digests mr.1 ⊆ inRoots ∪ blockRefs (encode mr.1 mr.2 0) := by
                  intro mr dg hdg
                  rcases Finset.mem_union.mp hdg with ha | hb
                  · exact Finset.mem_union_left _ ha
                  · rcases Finset.mem_biUnion.mp (hdigests mr.1 mr.2 hb) with ⟨j, _, hj⟩
                    rw [Fin.eq_zero j] at hj
                    exact Finset.mem_union_right _ hj
                (squeezeCert hrate0 accept S hfrozen
                  (fun mr : Msg × Raw => encode mr.1 mr.2 0)
                  (fun mr₁ mr₂ h => encode_inj (funext fun j => by rw [Fin.eq_zero j]; exact h))
                  contBlock hcontEmpty powAccept decode (fun mr c => PM mr.1 c)
                  (fun mr c => ((hcont mr.1 c).frozen).mono (hsub0 mr))
                  (fun ℓB mr => δ_msg ℓB mr.1)
                  (fun ℓB mr => hδ_nn ℓB mr.1)
                  (fun ℓB T hnd hcl => by
                    rcases hL0.2 with ⟨hSub⟩
                    have hinj_fst : ∀ x ∈ T, ∀ y ∈ T, Prod.fst x = Prod.fst y → x = y :=
                      fun _ _ _ _ h => Prod.ext h (@Subsingleton.elim Raw hSub _ _)
                    rw [← Finset.sum_image hinj_fst]
                    exact hδ_sum ℓB (T.image Prod.fst) hnd hcl)
                  (fun mr ℓB i x y hc => hδ_fr mr.1 ℓB i x y (hc.mono (hsub0 mr)))
                  hdrift_scaled
                  (fun mr c => (lc mr.1 c).monoIn (hsub0 mr))).filterMapProof _
          else
            have hδ0 : ∀ ℓB m, δ_msg ℓB m = 0 := by
              rcases hmode with h1 | h2
              · exact absurd h1 hL0
              · exact h2
            AtomicCert.conseqPre (P' := Pot.ofScore P.σ (hσ := P.σ_nonneg)) hfrozen
              (fun ℓB _ _ => ⟨le_rfl, P.δ_nonneg ℓB⟩)
              ((absorbCert hrate0 S contBlock hcontEmpty accept powAccept decode P.σ_nonneg
                L (Msg × Raw) inRoots
                (fun ℓB i x y hc => ⟨(hfrozen ℓB i x y hc).1, rfl⟩)
                (fun mr : Msg × Raw => encode mr.1 mr.2) encode_inj
                (fun mr => inRoots ∪ digests mr.1)
                (fun mr => Finset.union_subset_union_right (hdigests mr.1 mr.2))
                (fun mr c => PM mr.1 c)
                (fun mr c => (hcont mr.1 c).frozen)
                (fun ℓB mr hnd hcl => by simpa [hδ0 ℓB mr.1] using hdrift_scaled ℓB mr hnd hcl)
                (fun mr c => lc mr.1 c)).filterMapProof _)

/-! ### 7.6 `EveryLeaf` ROM-Game Bridge & End-to-End Security Theorems -/

private theorem everyLeaf_ofVAlgo {O : Oracles} {α : Type} (v : VAlgo O α)
    {ℓ : Log O} (hnd : Log.NodupKeys ℓ) :
    EveryLeaf (v : PAlgo O α) ℓ (fun ℓ' a => Log.runOnLog ℓ' v = some a) := by
  induction v generalizing ℓ with
  | pure _ => rfl
  | query i x k ih =>
      simp only [PAlgo.ofVAlgo, EveryLeaf]
      cases hlook : Log.lookup ℓ i x with
      | some y =>
          refine EveryLeaf.mono ?_ ((EveryLeaf.prefixOf _ ℓ).and (ih y hnd))
          rintro ℓ' a ⟨⟨suf, rfl⟩, hk⟩
          simp [Log.runOnLog, Log.lookup_append_of_some hlook, hk]
      | none =>
          intro y _
          have hsnoc := Log.lookup_snoc_of_none y hlook
          refine EveryLeaf.mono ?_
            ((EveryLeaf.prefixOf _ _).and (ih y (Log.nodupKeys_snoc_fresh y hnd hlook)))
          rintro ℓ' a ⟨⟨suf, rfl⟩, hk⟩
          simp [Log.runOnLog, Log.lookup_append_of_some hsnoc, hk]

private theorem everyLeaf_verifyGame {O : Oracles} {X Proof : Type}
    (verify : X → Proof → VAlgo O Bool) (x : X) (adv : PAlgo O Proof) :
    EveryLeaf (verifyGame verify x adv) []
      (fun ℓ' res => Log.NodupKeys ℓ' ∧ Log.runOnLog ℓ' (verify x res.1) = some res.2) := by
  unfold verifyGame
  refine EveryLeaf.bind (EveryLeaf.nodupKeys adv [] Log.nodupKeys_nil) fun ℓ₁ π hnd₁ => ?_
  refine EveryLeaf.bind
    ((EveryLeaf.nodupKeys (verify x π : PAlgo O Bool) ℓ₁ hnd₁).and
      (everyLeaf_ofVAlgo (verify x π) hnd₁))
    fun ℓ₂ ok h₂ => h₂

private theorem everyLeaf_adaptiveVerifyGame {O : Oracles} {X Proof : Type}
    (verify : X → Proof → VAlgo O Bool) (adv : PAlgo O (X × Proof)) :
    EveryLeaf (adaptiveVerifyGame verify adv) []
      (fun ℓ' res => Log.NodupKeys ℓ' ∧ Log.runOnLog ℓ' (verify res.1 res.2.1) = some res.2.2) := by
  unfold adaptiveVerifyGame
  refine EveryLeaf.bind (EveryLeaf.nodupKeys adv [] Log.nodupKeys_nil) fun ℓ₁ xp hnd₁ => ?_
  refine EveryLeaf.bind
    ((EveryLeaf.nodupKeys (verify xp.1 xp.2 : PAlgo O Bool) ℓ₁ hnd₁).and
      (everyLeaf_ofVAlgo (verify xp.1 xp.2) hnd₁))
    fun ℓ₂ ok h₂ => h₂

/-- Straight-line witness extractor induced by `sp : SpongePlan` and an `α`-level base-log
extractor `extractA : α → Log Base → Option W`! -/
def SpongePlan.extract {Base : Oracles} {Digest Block Out Proof α W : Type}
    (SQ : SqueezeSpec Digest Out) (s₀ : Digest)
    {p : Interact Base α} (sp : SpongePlan Block Out SQ Proof p)
    (extractA : α → Log Base → Option W)
    (π : Proof) (ℓR : Log (realOracles Base Block SQ)) : Option W :=
  match Log.runOnLog ℓR (sp.streamVerify SQ s₀ π) with
  | some (some a) => extractA a (projBase ℓR)
  | _ => none

/-- **Core Seeded `SpongePlan` Soundness Lemma:** bounds the probability of accepting on `p_game`
when `Q a` detects cheating (`1 ≤ (Q a).σ (projBase ℓR)`) by `spongeError`! -/
theorem SpongePlan.sound_at_seed {Base : Oracles} {Digest Block Out Proof α β : Type}
    (BaseH : DigestHash Base Digest) (blockRefs : Block → Finset Digest)
    (SQ : SqueezeSpec Digest Out)
    {hMax rMax : ℕ}
    (hHash : ∀ i, BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ hMax)
    (hBlk : ∀ blk, 1 + (blockRefs blk).card ≤ hMax)
    (hOther : ∀ i, ¬ BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ rMax)
    (s₀ : Digest) {rateFS : ℝ} (hrate0 : 0 ≤ rateFS)
    {outRoots : α → Finset Digest} {Q : α → Pot Base} {p : Interact Base α}
    (sc : SoundCert BaseH ∅ outRoots Pot.zero Q p)
    (sp : SpongePlan Block Out SQ Proof p)
    (halign : SpongeAligned blockRefs rateFS sc sp)
    (proofOf : β → Proof)
    (game : PAlgo (realOracles Base Block SQ) β)
    {Bad : Log (realOracles Base Block SQ) → β → Prop}
    (hInv : EveryLeaf game [] (fun ℓR res =>
      Bad ℓR res →
      Merkle.CleanSeed s₀ (realHash BaseH blockRefs SQ) ℓR →
      ∃ a : α,
        Log.runOnLog ℓR (sp.streamVerify SQ s₀ (proofOf res)) = some (some a) ∧
        1 ≤ (Q a).σ (projBase ℓR))) :
    evalProb game [] Bad ≤
      evalMean game [] (fun ℓR _ => spongeError BaseH blockRefs SQ hMax rMax rateFS ℓR) := by
  let H := realHash BaseH blockRefs SQ
  let ac := lowerCert hrate0 sc sp halign
  have hsplit : evalProb game [] Bad ≤
      evalProb game [] (fun ℓR res => Bad ℓR res ∧ Merkle.CleanSeed s₀ H ℓR) +
      evalProb game [] (fun ℓR _ => ¬ Merkle.CleanSeed s₀ H ℓR) := by
    refine (evalProb_mono game [] fun ℓR res hb => ?_).trans (evalProb_or_le game [] _ _)
    by_cases hcs : Merkle.CleanSeed s₀ H ℓR
    · exact Or.inl ⟨hb, hcs⟩
    · exact Or.inr hcs
  have hgood : evalProb game [] (fun ℓR res => Bad ℓR res ∧ Merkle.CleanSeed s₀ H ℓR) ≤
      evalMean game [] (fun ℓR _ =>
        (Log.freshCount (O := realOracles Base Block SQ) .fs ℓR : ℝ) * rateFS) := by
    refine (hInv.evalProb_mono ?_).trans
      (atomic_sound_at_seed s₀ hrate0 ac proofOf game)
    rintro ℓR res hleaf ⟨hb, hcs⟩
    rcases hleaf hb hcs with ⟨a, hver, h1⟩
    exact ⟨hcs, a, lower_sim SQ sp ℓR s₀ (proofOf res) a hver, h1⟩
  have hbad := Merkle.evalProb_not_cleanSeed_le s₀ H
    (realHash_hMax BaseH blockRefs SQ hHash hBlk)
    (realHash_rMax BaseH blockRefs SQ hOther) game
  have hadd1 := evalMean.add game []
    (fun ℓR _ => (Log.freshCount (O := realOracles Base Block SQ) .fs ℓR : ℝ) * rateFS)
    (fun ℓR _ => Merkle.collisionBound H hMax rMax ℓR + (Merkle.hashCount H ℓR : ℝ) * H.pMax)
  have heq : evalMean game [] (fun ℓR _ =>
      (Log.freshCount (O := realOracles Base Block SQ) .fs ℓR : ℝ) * rateFS +
        (Merkle.collisionBound H hMax rMax ℓR + (Merkle.hashCount H ℓR : ℝ) * H.pMax)) =
      evalMean game [] (fun ℓR _ => spongeError BaseH blockRefs SQ hMax rMax rateFS ℓR) :=
    evalMean.congr game [] fun ℓR _ => by unfold spongeError; ring
  linarith

/-- **Headline Theorem 1 (`SpongePlan.knowledgeSound`):**
End-to-end fixed-statement straight-line ROM `KnowledgeSound` in `realOracles Base Block SQ`! -/
theorem SpongePlan.knowledgeSound {Base : Oracles} {Digest Block Out X Proof α : Type}
    {W : X → Type} (Rel : (x : X) → W x → Prop)
    (BaseH : DigestHash Base Digest) (blockRefs : Block → Finset Digest)
    (SQ : SqueezeSpec Digest Out)
    {hMax rMax : ℕ}
    (hHash : ∀ i, BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ hMax)
    (hBlk : ∀ blk, 1 + (blockRefs blk).card ≤ hMax)
    (hOther : ∀ i, ¬ BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ rMax)
    (initSeed : X → Digest) {rateFS : ℝ} (hrate0 : 0 ≤ rateFS)
    {outRoots : X → α → Finset Digest} {Q : X → α → Pot Base}
    {p : X → Interact Base α}
    (sc : ∀ x : X, SoundCert BaseH ∅ (outRoots x) Pot.zero (Q x) (p x))
    (sp : ∀ x : X, SpongePlan Block Out SQ Proof (p x))
    (halign : ∀ x : X, SpongeAligned blockRefs rateFS (sc x) (sp x))
    (extractA : (x : X) → α → Log Base → Option (W x))
    (hQ : ∀ (x : X) (a : α) (ℓB : Log Base),
      Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
      (¬ ∃ w, extractA x a ℓB = some w ∧ Rel x w) → 1 ≤ (Q x a).σ ℓB) :
    KnowledgeSound Rel
      (fun x π => (sp x).verifyBool SQ (initSeed x) π)
      (fun x π ℓR => (sp x).extract SQ (initSeed x) (extractA x) π ℓR)
      (spongeError BaseH blockRefs SQ hMax rMax rateFS) := by
  intro x adv
  refine SpongePlan.sound_at_seed BaseH blockRefs SQ hHash hBlk hOther
    (initSeed x) hrate0 (sc x) (sp x) (halign x) Prod.fst
    (verifyGame (fun x' π => (sp x').verifyBool SQ (initSeed x') π) x adv) ?_
  refine (everyLeaf_verifyGame _ x adv).mono ?_
  rintro ℓR ⟨π, ok⟩ ⟨hnd, hrun⟩ ⟨hok, hno_w⟩ hcs
  subst hok
  rcases (SpongePlan.runOnLog_verifyBool_eq_true SQ (initSeed x) (sp x) π ℓR).mp hrun with ⟨a, hsv⟩
  refine ⟨a, hsv, hQ x a (projBase ℓR) (nodupKeys_projBase hnd)
    (clean_projBase BaseH blockRefs (Merkle.cleanSeed_clean (initSeed x) _ hcs)) ?_⟩
  intro hex
  exact hno_w (by simpa [SpongePlan.extract, hsv] using hex)

/-- **Headline Corollary 1 (`SpongePlan.sound`):**
Fixed-statement ROM language `Sound` from `SpongePlan.knowledgeSound`. -/
theorem SpongePlan.sound {Base : Oracles} {Digest Block Out X Proof α : Type}
    {W : X → Type} (Rel : (x : X) → W x → Prop)
    (BaseH : DigestHash Base Digest) (blockRefs : Block → Finset Digest)
    (SQ : SqueezeSpec Digest Out)
    {hMax rMax : ℕ}
    (hHash : ∀ i, BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ hMax)
    (hBlk : ∀ blk, 1 + (blockRefs blk).card ≤ hMax)
    (hOther : ∀ i, ¬ BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ rMax)
    (initSeed : X → Digest) {rateFS : ℝ} (hrate0 : 0 ≤ rateFS)
    {outRoots : X → α → Finset Digest} {Q : X → α → Pot Base}
    {p : X → Interact Base α}
    (sc : ∀ x : X, SoundCert BaseH ∅ (outRoots x) Pot.zero (Q x) (p x))
    (sp : ∀ x : X, SpongePlan Block Out SQ Proof (p x))
    (halign : ∀ x : X, SpongeAligned blockRefs rateFS (sc x) (sp x))
    (extractA : (x : X) → α → Log Base → Option (W x))
    (hQ : ∀ (x : X) (a : α) (ℓB : Log Base),
      Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
      (¬ ∃ w, extractA x a ℓB = some w ∧ Rel x w) → 1 ≤ (Q x a).σ ℓB) :
    Sound (fun x => ∃ w, Rel x w)
      (fun x π => (sp x).verifyBool SQ (initSeed x) π)
      (spongeError BaseH blockRefs SQ hMax rMax rateFS) :=
  (SpongePlan.knowledgeSound Rel BaseH blockRefs SQ hHash hBlk hOther initSeed hrate0
    sc sp halign extractA hQ).toSound

/-- Universal statement-absorbing reduction `Interact.absorb X >>= fun x => (x, ·) <$> p x`. -/
def withStatement {Base : Oracles} (X : Type) {α : Type}
    (p : X → Interact Base α) : Interact Base (X × α) :=
  Interact.absorb X >>= fun x => p x >>= fun a => .ret (x, a)

/-- Universal `SpongePlan` absorbing statement `x : X` across `L_stmt + 1` blocks before `sp x`! -/
def SpongePlan.withStatement {Base : Oracles} {Digest Block Out X Proof α : Type}
    {SQ : SqueezeSpec Digest Out}
    (L_stmt : ℕ) (encodeStmt : X → Fin (L_stmt + 1) → Block)
    (encodeStmt_inj : Function.Injective encodeStmt)
    {p : X → Interact Base α}
    (sp : ∀ x : X, SpongePlan Block Out SQ Proof (p x)) :
    SpongePlan Block Out SQ (X × Proof) (Chained.withStatement X p) :=
  (SpongePlan.ofAbsorb L_stmt encodeStmt encodeStmt_inj).bind fun x =>
    (sp x).bindUnitRight fun a => SpongePlan.ret (x, a)

/-- Dependent straight-line witness extractor for universal statement-absorbing `SpongePlan`! -/
def SpongePlan.adaptiveExtract {Base : Oracles} {Digest Block Out X Proof α : Type}
    {W : X → Type} (SQ : SqueezeSpec Digest Out) (s₀ : Digest)
    {pUniv : Interact Base (X × α)}
    (spUniv : SpongePlan Block Out SQ (X × Proof) pUniv)
    (extractA : (x : X) → α → Log Base → Option (W x))
    (x : X) (π : Proof) (ℓR : Log (realOracles Base Block SQ)) : Option (W x) :=
  match Log.runOnLog ℓR (spUniv.streamVerify SQ s₀ (x, π)) with
  | some (some (_, a)) => extractA x a (projBase ℓR)
  | _ => none

/-- **Headline Theorem 2 (`SpongePlan.adaptiveKnowledgeSound`):**
End-to-end **adaptive** straight-line ROM `AdaptiveKnowledgeSound` when the statement `x : X`
is absorbed into the sponge from universal seed `s₀ : Digest` (simultaneously freezing any
public Merkle roots `stmtDigests x` carried in `x`)! -/
theorem SpongePlan.adaptiveKnowledgeSound {Base : Oracles} {Digest Block Out X Proof α : Type}
    {W : X → Type} (Rel : (x : X) → W x → Prop)
    (BaseH : DigestHash Base Digest) (blockRefs : Block → Finset Digest)
    (SQ : SqueezeSpec Digest Out)
    {hMax rMax : ℕ}
    (hHash : ∀ i, BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ hMax)
    (hBlk : ∀ blk, 1 + (blockRefs blk).card ≤ hMax)
    (hOther : ∀ i, ¬ BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ rMax)
    (s₀ : Digest)
    (L_stmt : ℕ) (encodeStmt : X → Fin (L_stmt + 1) → Block)
    (encodeStmt_inj : Function.Injective encodeStmt)
    (stmtDigests : X → Finset Digest)
    (hstmtDigests : ∀ x : X,
      stmtDigests x ⊆ Finset.univ.biUnion (fun j : Fin (L_stmt + 1) => blockRefs (encodeStmt x j)))
    {rateFS : ℝ} (hrate0 : 0 ≤ rateFS)
    {outRoots : X → α → Finset Digest} {Q : X → α → Pot Base}
    (hQ_fr : ∀ x a, (Q x a).Frozen BaseH (outRoots x a))
    {p : X → Interact Base α}
    (sc : ∀ x : X, SoundCert BaseH (stmtDigests x) (outRoots x) Pot.zero (Q x) (p x))
    (sp : ∀ x : X, SpongePlan Block Out SQ Proof (p x))
    (halign : ∀ x : X, SpongeAligned blockRefs rateFS (sc x) (sp x))
    (extractA : (x : X) → α → Log Base → Option (W x))
    (hQ : ∀ (x : X) (a : α) (ℓB : Log Base),
      Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
      (¬ ∃ w, extractA x a ℓB = some w ∧ Rel x w) → 1 ≤ (Q x a).σ ℓB) :
    let spUniv := SpongePlan.withStatement L_stmt encodeStmt encodeStmt_inj sp
    AdaptiveKnowledgeSound Rel
      (fun x π => spUniv.verifyBool SQ s₀ (x, π))
      (SpongePlan.adaptiveExtract SQ s₀ spUniv extractA)
      (spongeError BaseH blockRefs SQ hMax rMax rateFS) := by
  intro spUniv adv
  let scAbsorb : SoundCert BaseH ∅ (fun x => ∅ ∪ stmtDigests x) Pot.zero (fun _ => Pot.zero)
      (Interact.absorb X) :=
    SoundCert.simpleRound 0 le_rfl stmtDigests (fun _ _ => Pot.zero)
      (Pot.zero_frozen BaseH ∅)
      (fun _ _ _ _ => by simp [Pot.zero])
      (fun x _ => .ret x Subset.rfl (Pot.zero_frozen BaseH _) fun _ _ _ => ⟨le_rfl, le_rfl⟩)
  let scUniv : SoundCert BaseH ∅ (fun xa : X × α => outRoots xa.1 xa.2)
      Pot.zero (fun xa => Q xa.1 xa.2) (Chained.withStatement X p) :=
    scAbsorb.bind fun x =>
      ((sc x).monoIn Finset.subset_union_right).bind fun a =>
        .ret (x, a) Subset.rfl (hQ_fr x a) fun _ _ _ => ⟨le_rfl, le_rfl⟩
  have halignUniv : SpongeAligned blockRefs rateFS scUniv spUniv := by
    refine SpongeAligned.bind ?_ fun x => ?_
    · refine ⟨by dsimp [SpongePlan.ofAbsorb, RoundPlan.absorb]; linarith,
        fun j => Fin.elim0 j, fun x _ => hstmtDigests x, Or.inr fun _ _ => rfl,
        fun _ _ => trivial⟩
    · exact SpongeAligned.reindex _
        (SpongeAligned.bind (SpongeAligned.monoIn Finset.subset_union_right (halign x))
          fun _ => trivial)
  refine SpongePlan.sound_at_seed BaseH blockRefs SQ hHash hBlk hOther s₀ hrate0
    scUniv spUniv halignUniv (fun res : X × Proof × Bool => (res.1, res.2.1))
    (adaptiveVerifyGame (fun x π => spUniv.verifyBool SQ s₀ (x, π)) adv) ?_
  refine (everyLeaf_adaptiveVerifyGame _ adv).mono ?_
  rintro ℓR ⟨x, π, ok⟩ ⟨hnd, hrun⟩ ⟨hok, hno_w⟩ hcs
  subst hok
  rcases (SpongePlan.runOnLog_verifyBool_eq_true SQ s₀ spUniv (x, π) ℓR).mp hrun with ⟨⟨x', a⟩, hsv⟩
  have hx_eq : x' = x := by
    rcases SpongePlan.runOnLog_streamVerifyAt_bind SQ
      (SpongePlan.ofAbsorb L_stmt encodeStmt encodeStmt_inj)
      (fun x₁ => (sp x₁).bindUnitRight fun a₁ => SpongePlan.ret (x₁, a₁))
      ℓR s₀ (x, π) (x', a) hsv with ⟨x₁, cv₁, habs, hrest⟩
    have hx₁ : x₁ = x := by
      simp only [SpongePlan.ofAbsorb, RoundPlan.absorb, SpongePlan.streamVerifyAt,
        Log.runOnLog_bind] at habs
      change ((Log.runOnLog ℓR (SpongePlan.runAbsorbPrefix SQ L_stmt (encodeStmt x) s₀)).bind fun a =>
        (Log.runOnLog ℓR (SpongePlan.runSqueeze SQ 0 Fin.elim0 a.1 a.2)).bind fun _ =>
          some (some x)) = some (some x₁) at habs
      cases h1 : Log.runOnLog ℓR (SpongePlan.runAbsorbPrefix SQ L_stmt (encodeStmt x) s₀) with
      | none => rw [h1] at habs; cases habs
      | some p1 =>
          rw [h1, Option.bind_some] at habs
          cases h2 : Log.runOnLog ℓR (SpongePlan.runSqueeze SQ 0 Fin.elim0 p1.1 p1.2) with
          | none => rw [h2] at habs; cases habs
          | some p2 =>
              rw [h2, Option.bind_some] at habs
              injection habs with h3
              injection h3 with h4
              exact h4.symm
    subst hx₁
    rw [SpongePlan.bindUnitRight, SpongePlan.streamVerifyAt_reindex] at hrest
    rcases SpongePlan.runOnLog_streamVerifyAt_bind SQ (sp x₁)
      (fun a₁ => SpongePlan.ret (x₁, a₁)) ℓR cv₁ (π, ()) (x', a) hrest with ⟨a₁, _, _, hret⟩
    dsimp only [SpongePlan.ret, SpongePlan.streamVerifyAt, Pure.pure, Log.runOnLog] at hret
    injection hret with h1
    injection h1 with h2
    exact (Prod.mk.inj h2).1.symm
  subst hx_eq
  refine ⟨(x', a), hsv, hQ x' a (projBase ℓR) (nodupKeys_projBase hnd)
    (clean_projBase BaseH blockRefs (Merkle.cleanSeed_clean s₀ _ hcs)) ?_⟩
  intro hex
  exact hno_w (by simpa [SpongePlan.adaptiveExtract, hsv] using hex)

/-- **Headline Corollary 2 (`SpongePlan.adaptiveSound`):**
Adaptive ROM language `AdaptiveSound` from `SpongePlan.adaptiveKnowledgeSound`. -/
theorem SpongePlan.adaptiveSound {Base : Oracles} {Digest Block Out X Proof α : Type}
    {W : X → Type} (Rel : (x : X) → W x → Prop)
    (BaseH : DigestHash Base Digest) (blockRefs : Block → Finset Digest)
    (SQ : SqueezeSpec Digest Out)
    {hMax rMax : ℕ}
    (hHash : ∀ i, BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ hMax)
    (hBlk : ∀ blk, 1 + (blockRefs blk).card ≤ hMax)
    (hOther : ∀ i, ¬ BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ rMax)
    (s₀ : Digest)
    (L_stmt : ℕ) (encodeStmt : X → Fin (L_stmt + 1) → Block)
    (encodeStmt_inj : Function.Injective encodeStmt)
    (stmtDigests : X → Finset Digest)
    (hstmtDigests : ∀ x : X,
      stmtDigests x ⊆ Finset.univ.biUnion (fun j : Fin (L_stmt + 1) => blockRefs (encodeStmt x j)))
    {rateFS : ℝ} (hrate0 : 0 ≤ rateFS)
    {outRoots : X → α → Finset Digest} {Q : X → α → Pot Base}
    (hQ_fr : ∀ x a, (Q x a).Frozen BaseH (outRoots x a))
    {p : X → Interact Base α}
    (sc : ∀ x : X, SoundCert BaseH (stmtDigests x) (outRoots x) Pot.zero (Q x) (p x))
    (sp : ∀ x : X, SpongePlan Block Out SQ Proof (p x))
    (halign : ∀ x : X, SpongeAligned blockRefs rateFS (sc x) (sp x))
    (extractA : (x : X) → α → Log Base → Option (W x))
    (hQ : ∀ (x : X) (a : α) (ℓB : Log Base),
      Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
      (¬ ∃ w, extractA x a ℓB = some w ∧ Rel x w) → 1 ≤ (Q x a).σ ℓB) :
    let spUniv := SpongePlan.withStatement L_stmt encodeStmt encodeStmt_inj sp
    AdaptiveSound (fun x => ∃ w, Rel x w)
      (fun x π => spUniv.verifyBool SQ s₀ (x, π))
      (spongeError BaseH blockRefs SQ hMax rMax rateFS) :=
  (SpongePlan.adaptiveKnowledgeSound Rel BaseH blockRefs SQ hHash hBlk hOther s₀
    L_stmt encodeStmt encodeStmt_inj stmtDigests hstmtDigests hrate0 hQ_fr sc sp
    halign extractA hQ).toAdaptiveSound

/-! ### 7.7 Ghost-Invariant `RoundBudget` Decoupling (`FitsBudget`) & Typeclass `HasSponge` Synthesis -/

/-- Sponge-agnostic per-round capacity specification on an `Interact` `.round` node:
`maxErr` bounds the unscaled interactive round error `ε`, `digests` specifies committed digests
carried by `Msg`, and `zeroRisk = true` indicates `δ_msg = 0`. -/
structure RoundCap (Digest Msg : Type) where
  maxErr   : ℝ
  digests  : Msg → Finset Digest := fun _ => ∅
  zeroRisk : Bool := true

/-- Pure `Interact`-indexed round budget tree decoupling `SoundCert` proofs from `SpongePlan` framing. -/
inductive RoundBudget {Base : Oracles} (Digest : Type) :
    {α : Type} → Interact Base α → Type 1 where
  | ret {α : Type} (a : α) : RoundBudget Digest (.ret a)
  | check {Aux α : Type} {chk : Aux → VAlgo Base Bool} {k : Interact Base α}
      (cont : RoundBudget Digest k) : RoundBudget Digest (.check chk k)
  | round {Msg Chal α : Type} {d : Draw Chal} {accept : Chal → Bool}
      {k : Msg → Chal → Interact Base α}
      (cap : RoundCap Digest Msg)
      (cont : ∀ m c, RoundBudget Digest (k m c)) :
      RoundBudget Digest (.round d accept k)

namespace RoundBudget

variable {Base : Oracles} {Digest : Type}

def sendDraw {Msg Chal : Type} {d : Draw Chal} {accept : Chal → Bool}
    (maxErr : ℝ) (digests : Msg → Finset Digest := fun _ => ∅) (zeroRisk : Bool := true) :
    RoundBudget (Base := Base) Digest (Interact.sendDraw Msg d accept) :=
  .round { maxErr := maxErr, digests := digests, zeroRisk := zeroRisk } fun m c => .ret (m, c)

def ofDraw {Chal : Type} {d : Draw Chal} {accept : Chal → Bool} (maxErr : ℝ) :
    RoundBudget (Base := Base) Digest (Interact.draw d accept) :=
  .round { maxErr := maxErr, digests := fun _ => ∅, zeroRisk := true } fun _ c => .ret c

def ofAbsorb {Msg : Type} (digests : Msg → Finset Digest := fun _ => ∅) :
    RoundBudget (Base := Base) Digest (Interact.absorb Msg) :=
  .round { maxErr := 0, digests := digests, zeroRisk := true } fun m _ => .ret m

def untracked (Aux : Type) (chk : Aux → VAlgo Base Bool) :
    RoundBudget (Base := Base) Digest (Interact.untracked Aux chk) :=
  .check (.ret ())

def guard (ok : Bool) : RoundBudget (Base := Base) Digest (Interact.guard ok) :=
  .check (.ret ())

def bind {α β : Type} {m : Interact Base α} {f : α → Interact Base β}
    (bm : RoundBudget Digest m) (bf : ∀ a, RoundBudget Digest (f a)) :
    RoundBudget Digest (m >>= f) :=
  match bm with
  | .ret a => bf a
  | .check bk => .check (bk.bind bf)
  | .round cap cont => .round cap (fun msg c => (cont msg c).bind bf)

def loop {S : Type} :
    (n : ℕ) → {step : Fin n → S → Interact Base S} →
    (∀ (i : Fin n) (s : S), RoundBudget Digest (step i s)) →
    (s₀ : S) → RoundBudget Digest (Interact.loop n step s₀)
  | 0, _, _, s₀ => .ret s₀
  | n + 1, _, bstep, s₀ => (bstep 0 s₀).bind fun s₁ => loop n (fun i s => bstep i.succ s) s₁

def dloop {X : ℕ → Type} {step : (k : ℕ) → X (k + 1) → Interact Base (X k)}
    (bstep : ∀ (k : ℕ) (x : X (k + 1)), RoundBudget Digest (step k x)) :
    (n : ℕ) → (x : X n) → RoundBudget Digest (Interact.dloop step n x)
  | 0, x => .ret x
  | k + 1, x => (bstep k x).bind (dloop bstep k)

end RoundBudget

/-- `SoundCert`-side budget check (100% independent of `SpongePlan` and invariant under all
Hoare ghost rules: `monoIn`, `conseqPre`, `conseqPost`, `conseq`, `zeroWhen`, `orBool`, `frame`). -/
@[reducible] def SoundCertFitsBudget {Base : Oracles} {Digest : Type}
    {BaseH : DigestHash Base Digest} :
    {α : Type} → {inRoots : Finset Digest} → {outRoots : α → Finset Digest} →
    {P : Pot Base} → {Q : α → Pot Base} → {p : Interact Base α} →
    RoundBudget Digest p → SoundCert BaseH inRoots outRoots P Q p → Prop
  | _, _, _, _, _, _, .ret _, .ret _ _ _ _ => True
  | _, _, _, _, _, _, .check bk, .check _ _ _ _ hcont => SoundCertFitsBudget bk hcont
  | _, _, _, _, _, _, .round cap bcont, .round ε _ digests _ δ_msg _ _ _ _ _ hcont =>
      ε ≤ cap.maxErr ∧
      (∀ m, digests m ⊆ cap.digests m) ∧
      (cap.zeroRisk = true → ∀ ℓB m, δ_msg ℓB m = 0) ∧
      (∀ m c, SoundCertFitsBudget (bcont m c) (hcont m c))

namespace SoundCertFitsBudget

variable {Base : Oracles} {Digest : Type} {BaseH : DigestHash Base Digest}

theorem monoIn {α : Type} {r₁ r₂ : Finset Digest} (hsub : r₁ ⊆ r₂)
    {outRoots : α → Finset Digest} {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    {b : RoundBudget Digest p} {sc : SoundCert BaseH r₁ outRoots P Q p}
    (h : SoundCertFitsBudget b sc) : SoundCertFitsBudget b (sc.monoIn hsub) := by
  induction sc generalizing r₂ with
  | ret _ _ _ _ => cases b; trivial
  | check _ _ _ _ _ ih => cases b with | check bk => exact ih hsub h
  | round _ _ _ _ _ _ _ _ _ _ _ ih =>
      cases b with
      | round cap bcont =>
          exact ⟨h.1, h.2.1, h.2.2.1,
            fun m c => ih m c (Finset.union_subset_union_left hsub) (h.2.2.2 m c)⟩

theorem conseqPre {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P P' : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (hfrozen : P.Frozen BaseH inRoots)
    (hleP : ∀ ℓB, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB → P'.σ ℓB ≤ P.σ ℓB ∧ P'.δ ℓB ≤ P.δ ℓB)
    {b : RoundBudget Digest p} {sc : SoundCert BaseH inRoots outRoots P' Q p}
    (h : SoundCertFitsBudget b sc) : SoundCertFitsBudget b (sc.conseqPre hfrozen hleP) := by
  cases sc <;> cases b <;> exact h

theorem conseqPost {α : Type} {inRoots : Finset Digest}
    {outRoots outRoots' : α → Finset Digest}
    {P : Pot Base} {Q Q' : α → Pot Base} {p : Interact Base α}
    (hroots' : ∀ a, outRoots' a ⊆ outRoots a)
    (hleQ : ∀ a ℓB, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB → (Q' a).σ ℓB ≤ (Q a).σ ℓB ∧ (Q' a).δ ℓB ≤ (Q a).δ ℓB)
    {b : RoundBudget Digest p} {sc : SoundCert BaseH inRoots outRoots P Q p}
    (h : SoundCertFitsBudget b sc) : SoundCertFitsBudget b (sc.conseqPost hroots' hleQ) := by
  induction sc with
  | ret _ _ _ _ => cases b; trivial
  | check _ _ _ _ _ ih => cases b with | check bk => exact ih hroots' hleQ h
  | round _ _ _ _ _ _ _ _ _ _ _ ih =>
      cases b with
      | round cap bcont =>
          exact ⟨h.1, h.2.1, h.2.2.1, fun m c => ih m c hroots' hleQ (h.2.2.2 m c)⟩

theorem conseq {α : Type} {inRoots : Finset Digest}
    {outRoots outRoots' : α → Finset Digest}
    {P P' : Pot Base} {Q Q' : α → Pot Base} {p : Interact Base α}
    (hfrozen : P.Frozen BaseH inRoots)
    (hleP : ∀ ℓB, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB → P'.σ ℓB ≤ P.σ ℓB ∧ P'.δ ℓB ≤ P.δ ℓB)
    (hroots' : ∀ a, outRoots' a ⊆ outRoots a)
    (hleQ : ∀ a ℓB, Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB → (Q' a).σ ℓB ≤ (Q a).σ ℓB ∧ (Q' a).δ ℓB ≤ (Q a).δ ℓB)
    {b : RoundBudget Digest p} {sc : SoundCert BaseH inRoots outRoots P' Q p}
    (h : SoundCertFitsBudget b sc) :
    SoundCertFitsBudget b (sc.conseq hfrozen hleP hroots' hleQ) :=
  conseqPre hfrozen hleP (conseqPost hroots' hleQ h)

theorem zeroWhen {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (V : Log Base → Prop) (hV : PropFrozen BaseH inRoots V)
    {b : RoundBudget Digest p} {sc : SoundCert BaseH inRoots outRoots P Q p}
    (h : SoundCertFitsBudget b sc) : SoundCertFitsBudget b (sc.zeroWhen V hV) := by
  induction sc with
  | ret _ _ _ _ => cases b; trivial
  | check _ _ _ _ _ ih => cases b with | check bk => exact ih hV h
  | round _ _ _ _ _ _ _ _ _ _ _ ih =>
      cases b with
      | round cap bcont =>
          refine ⟨h.1, h.2.1, fun hz ℓB m => by simp [h.2.2.1 hz ℓB m],
            fun m c => ih m c (PropFrozen.mono Finset.subset_union_left hV) (h.2.2.2 m c)⟩

theorem orBool {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (B : Log Base → Prop) (hB : PropFrozen BaseH inRoots B)
    {b : RoundBudget Digest p} {sc : SoundCert BaseH inRoots outRoots P Q p}
    (h : SoundCertFitsBudget b sc) : SoundCertFitsBudget b (sc.orBool B hB) := by
  induction sc with
  | ret _ _ _ _ => cases b; trivial
  | check _ _ _ _ _ ih => cases b with | check bk => exact ih hB h
  | round _ _ _ _ _ _ _ _ _ _ _ ih =>
      cases b with
      | round cap bcont =>
          refine ⟨h.1, h.2.1, fun hz ℓB m => by simp [h.2.2.1 hz ℓB m],
            fun m c => ih m c (PropFrozen.mono Finset.subset_union_left hB) (h.2.2.2 m c)⟩

theorem frame {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (B V : Log Base → Prop)
    (hB : PropFrozen BaseH inRoots B) (hV : PropFrozen BaseH inRoots V)
    {b : RoundBudget Digest p} {sc : SoundCert BaseH inRoots outRoots P Q p}
    (h : SoundCertFitsBudget b sc) : SoundCertFitsBudget b (sc.frame B V hB hV) :=
  orBool B hB (zeroWhen V hV h)

theorem bind {α β : Type} {inRoots : Finset Digest}
    {midRoots : α → Finset Digest} {outRoots : β → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {R : β → Pot Base}
    {m : Interact Base α} {f : α → Interact Base β}
    {bm : RoundBudget Digest m} {bf : ∀ a, RoundBudget Digest (f a)}
    {cm : SoundCert BaseH inRoots midRoots P Q m}
    {cf : ∀ a, SoundCert BaseH (midRoots a) outRoots (Q a) R (f a)}
    (hm : SoundCertFitsBudget bm cm) (hf : ∀ a, SoundCertFitsBudget (bf a) (cf a)) :
    SoundCertFitsBudget (bm.bind bf) (cm.bind cf) := by
  induction cm with
  | ret a hroots hfrozen hle =>
      cases bm
      exact conseqPre hfrozen hle (monoIn hroots (hf a))
  | check _ _ _ _ _ ih =>
      cases bm with
      | check bk => exact ih hm hf
  | round _ _ _ _ _ _ _ _ _ _ _ ih =>
      cases bm with
      | round cap bcont =>
          exact ⟨hm.1, hm.2.1, hm.2.2.1, fun msg c => ih msg c (hm.2.2.2 msg c) hf⟩

theorem loop {S : Type} (n : ℕ)
    {roots : Fin (n + 1) → S → Finset Digest}
    {P : Fin (n + 1) → S → Pot Base}
    {step : Fin n → S → Interact Base S}
    (hlast : ∀ s, (P (Fin.last n) s).Frozen BaseH (roots (Fin.last n) s))
    {bstep : ∀ (i : Fin n) (s : S), RoundBudget Digest (step i s)}
    {cstep : ∀ (i : Fin n) (s : S),
      SoundCert BaseH (roots i.castSucc s) (roots i.succ) (P i.castSucc s) (P i.succ) (step i s)}
    (hstep : ∀ i s, SoundCertFitsBudget (bstep i s) (cstep i s))
    (s₀ : S) :
    SoundCertFitsBudget (RoundBudget.loop n bstep s₀) (SoundCert.loop n hlast cstep s₀) := by
  induction n generalizing s₀ with
  | zero => trivial
  | succ n ih =>
      exact bind (hstep 0 s₀) fun s₁ => ih (fun s => hlast s) (fun i s => hstep i.succ s) s₁

theorem dloop {X : ℕ → Type}
    (roots : (k : ℕ) → X k → Finset Digest)
    (P : (k : ℕ) → X k → Pot Base)
    {step : (k : ℕ) → X (k + 1) → Interact Base (X k)}
    (h0 : ∀ x : X 0, (P 0 x).Frozen BaseH (roots 0 x))
    {bstep : ∀ (k : ℕ) (x : X (k + 1)), RoundBudget Digest (step k x)}
    {cstep : ∀ (k : ℕ) (x : X (k + 1)),
      SoundCert BaseH (roots (k + 1) x) (roots k) (P (k + 1) x) (P k) (step k x)}
    (hstep : ∀ k x, SoundCertFitsBudget (bstep k x) (cstep k x)) :
    ∀ (n : ℕ) (x : X n),
      SoundCertFitsBudget (RoundBudget.dloop bstep n x) (SoundCert.dloop roots P step h0 cstep n x)
  | 0, _ => trivial
  | k + 1, x => bind (hstep k x) (dloop roots P h0 hstep k)

end SoundCertFitsBudget

/-- `SpongePlan`-side budget check (100% independent of `SoundCert`!). -/
@[reducible] def SpongeFitsBudget {Base : Oracles} {Digest Block Out : Type}
    (blockRefs : Block → Finset Digest) (SQ : SqueezeSpec Digest Out) (rateFS : ℝ) :
    {Proof α : Type} → {p : Interact Base α} →
    RoundBudget Digest p → SpongePlan Block Out SQ Proof p → Prop
  | _, _, _, .ret _, _ => True
  | _, _, _, .check bk, sp => SpongeFitsBudget blockRefs SQ rateFS bk sp.2.2
  | _, _, _, .round cap bcont, sp =>
      let rp := sp.2.1
      rp.scale * cap.maxErr ≤ rateFS ∧
      (∀ j : Fin rp.S, blockRefs (rp.contBlock j) = ∅) ∧
      (∀ m raw, cap.digests m ⊆ Finset.univ.biUnion (fun j : Fin (rp.L + 1) => blockRefs (rp.encode m raw j))) ∧
      (cap.zeroRisk = false → rp.L = 0 ∧ Nonempty (Subsingleton rp.Raw)) ∧
      (∀ m c, SpongeFitsBudget blockRefs SQ rateFS (bcont m c) (sp.2.2.2 m c))

namespace SpongeFitsBudget

variable {Base : Oracles} {Digest Block Out : Type}
  {blockRefs : Block → Finset Digest} {SQ : SqueezeSpec Digest Out} {rateFS : ℝ}

theorem reindex {P₁ P₂ α : Type} (e : P₂ ≃ P₁) {p : Interact Base α}
    {b : RoundBudget Digest p} {sp : SpongePlan Block Out SQ P₁ p}
    (h : SpongeFitsBudget blockRefs SQ rateFS b sp) :
    SpongeFitsBudget blockRefs SQ rateFS b (sp.reindex e) := by
  cases b <;> exact h

theorem bind {P₁ P₂ α β : Type} {m : Interact Base α} {f : α → Interact Base β}
    {bm : RoundBudget Digest m} {bf : ∀ a, RoundBudget Digest (f a)}
    {spm : SpongePlan Block Out SQ P₁ m} {spf : ∀ a, SpongePlan Block Out SQ P₂ (f a)}
    (hm : SpongeFitsBudget blockRefs SQ rateFS bm spm)
    (hf : ∀ a, SpongeFitsBudget blockRefs SQ rateFS (bf a) (spf a)) :
    SpongeFitsBudget blockRefs SQ rateFS (bm.bind bf) (spm.bind spf) := by
  induction bm generalizing P₁ with
  | ret a => exact reindex _ (hf a)
  | check bk ih => exact ih (spm := spm.2.2) hm hf
  | round cap bcont ih =>
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
        fun msg c => ih msg c (spm := spm.2.2.2 msg c) (hm.2.2.2.2 msg c) hf⟩

theorem loop {S StepP : Type} (n : ℕ) {step : Fin n → S → Interact Base S}
    {bstep : ∀ (i : Fin n) (s : S), RoundBudget Digest (step i s)}
    {spstep : ∀ (i : Fin n) (s : S), SpongePlan Block Out SQ StepP (step i s)}
    (hstep : ∀ i s, SpongeFitsBudget blockRefs SQ rateFS (bstep i s) (spstep i s))
    (s₀ : S) :
    SpongeFitsBudget blockRefs SQ rateFS
      (RoundBudget.loop n bstep s₀) (SpongePlan.loop n spstep s₀) := by
  induction n generalizing s₀ with
  | zero => trivial
  | succ n ih =>
      exact reindex _ (bind (hstep 0 s₀) fun s₁ => ih (fun i s => hstep i.succ s) s₁)

theorem dloop {X : ℕ → Type} {StepP : ℕ → Type}
    {step : (k : ℕ) → X (k + 1) → Interact Base (X k)}
    {bstep : ∀ (k : ℕ) (x : X (k + 1)), RoundBudget Digest (step k x)}
    {spstep : ∀ (k : ℕ) (x : X (k + 1)), SpongePlan Block Out SQ (StepP k) (step k x)}
    (hstep : ∀ k x, SpongeFitsBudget blockRefs SQ rateFS (bstep k x) (spstep k x)) :
    ∀ (n : ℕ) (x : X n),
      SpongeFitsBudget blockRefs SQ rateFS
        (RoundBudget.dloop bstep n x) (SpongePlan.dloop spstep n x)
  | 0, _ => trivial
  | k + 1, x => bind (hstep k x) (dloop hstep k)

end SpongeFitsBudget

/-- **Decoupling Bridge (`SpongeAligned.of_fitsBudget`):**
combines an independent `SoundCertFitsBudget b sc` proof (invariant under all Hoare ghost rewrites)
and an independent `SpongeFitsBudget blockRefs SQ rateFS b sp` proof into `SpongeAligned`! -/
theorem SpongeAligned.of_fitsBudget {Base : Oracles} {Digest Block Out Proof α : Type}
    {BaseH : DigestHash Base Digest} {blockRefs : Block → Finset Digest}
    {SQ : SqueezeSpec Digest Out} {rateFS : ℝ}
    {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (b : RoundBudget Digest p)
    {sc : SoundCert BaseH inRoots outRoots P Q p}
    {sp : SpongePlan Block Out SQ Proof p}
    (hsc : SoundCertFitsBudget b sc)
    (hsp : SpongeFitsBudget blockRefs SQ rateFS b sp) :
    SpongeAligned blockRefs rateFS sc sp := by
  induction sc generalizing Proof with
  | ret _ _ _ _ => trivial
  | check _ _ _ _ _ ih =>
      cases b with
      | check bk => exact ih bk (sp := sp.2.2) hsc hsp
  | round ε _ digests _ δ_msg _ _ _ _ _ _ ih =>
      cases b with
      | round cap bcont =>
          let rp := sp.2.1
          refine ⟨?_, hsp.2.1, fun m raw => (hsc.2.1 m).trans (hsp.2.2.1 m raw), ?_,
            fun m c => ih m c (bcont m c) (sp := sp.2.2.2 m c) (hsc.2.2.2 m c) (hsp.2.2.2.2 m c)⟩
          · exact (mul_le_mul_of_nonneg_left hsc.1 rp.scale_nonneg).trans hsp.1
          · cases hzr : cap.zeroRisk
            · exact Or.inl (hsp.2.2.2.1 hzr)
            · exact Or.inr (hsc.2.2.1 hzr)

/-! #### Typeclass-Driven `RoundCodec` & `HasSponge` Automatic `SpongePlan` Synthesis -/

/-- Priority-ordered product compactifier eliminating `Unit × _` and `_ × Unit` clutter in synthesized `Proof` types. -/
class CompactProd (P₁ P₂ : Type) (P : outParam Type) : Type where
  equiv : P ≃ P₁ × P₂

instance (priority := 300) instCompactProdUnitLeft (P₂ : Type) :
    CompactProd Unit P₂ P₂ where
  equiv := (Equiv.punitProd P₂).symm

instance (priority := 200) instCompactProdUnitRight (P₁ : Type) :
    CompactProd P₁ Unit P₁ where
  equiv := (Equiv.prodPUnit P₁).symm

instance (priority := 100) instCompactProdDefault (P₁ P₂ : Type) :
    CompactProd P₁ P₂ (P₁ × P₂) where
  equiv := Equiv.refl (P₁ × P₂)

/-- Typeclass associating a canonical `RoundPlan` and flat wire field type `PR` to `(Msg, d, accept)`. -/
class RoundCodec {Digest : Type} (Block Out : Type) (SQ : SqueezeSpec Digest Out)
    (Msg : Type) {Chal : Type} (d : Draw Chal) (accept : Chal → Bool)
    (PR : outParam Type) : Type 1 where
  rp : RoundPlan Block Out SQ Msg d accept
  equiv : PR ≃ Msg × rp.Raw

namespace RoundCodec

/-- Construct a PoW-free `RoundCodec` (`rp.Raw` is `Unique`, e.g. `Unit`) with flat wire type `PR = Msg`! -/
@[reducible] def ofNoPow {Digest Block Out : Type} {SQ : SqueezeSpec Digest Out}
    {Msg Chal : Type} {d : Draw Chal} {accept : Chal → Bool}
    (rp : RoundPlan Block Out SQ Msg d accept) [Unique rp.Raw] :
    RoundCodec Block Out SQ Msg d accept Msg where
  rp := rp
  equiv :=
    { toFun := fun m => (m, default)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, r⟩ => Prod.ext rfl (Unique.eq_default r).symm }

/-- Construct a PoW-carrying `RoundCodec` with wire type `PR = Msg × rp.Raw`. -/
@[reducible] def ofPow {Digest Block Out : Type} {SQ : SqueezeSpec Digest Out}
    {Msg Chal : Type} {d : Draw Chal} {accept : Chal → Bool}
    (rp : RoundPlan Block Out SQ Msg d accept) :
    RoundCodec Block Out SQ Msg d accept (Msg × rp.Raw) where
  rp := rp
  equiv := Equiv.refl (Msg × rp.Raw)

end RoundCodec

/-- Typeclass synthesizing a flat `Proof` type and `SpongePlan Block Out SQ Proof p` directly
from the syntax of `p : Interact Base α`! -/
class HasSponge {Base : Oracles} {Digest : Type}
    (Block Out : Type) (SQ : SqueezeSpec Digest Out)
    {α : Type} (p : Interact Base α) (Proof : outParam Type) : Type 1 where
  plan : SpongePlan Block Out SQ Proof p

instance (priority := 100) instHasSpongeRet {Base : Oracles} {Digest Block Out α : Type}
    {SQ : SqueezeSpec Digest Out} (a : α) :
    HasSponge Block Out SQ (Interact.ret (Base := Base) a) Unit where
  plan := SpongePlan.ret a

instance (priority := 100) instHasSpongeRound {Base : Oracles} {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {Msg Chal α PR PK P : Type}
    {d : Draw Chal} {accept : Chal → Bool} {k : Msg → Chal → Interact Base α}
    [rc : RoundCodec Block Out SQ Msg d accept PR]
    [hk : ∀ m c, HasSponge Block Out SQ (k m c) PK]
    [hc : CompactProd PR PK P] :
    HasSponge Block Out SQ (.round d accept k) P where
  plan := (SpongePlan.round rc.rp (fun m c => (hk m c).plan)).reindex
    (hc.equiv.trans (Equiv.prodCongr rc.equiv (Equiv.refl PK)))

instance (priority := 100) instHasSpongeCheck {Base : Oracles} {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {Aux α PK P : Type}
    {chk : Aux → VAlgo Base Bool} {k : Interact Base α}
    [hk : HasSponge Block Out SQ k PK]
    [hc : CompactProd Aux PK P] :
    HasSponge Block Out SQ (.check chk k) P where
  plan := (SpongePlan.check hk.plan).reindex hc.equiv

instance (priority := 150) instHasSpongeBind {Base : Oracles} {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {α β P₁ P₂ P : Type}
    {m : Interact Base α} {f : α → Interact Base β}
    [hm : HasSponge Block Out SQ m P₁]
    [hf : ∀ a, HasSponge Block Out SQ (f a) P₂]
    [hc : CompactProd P₁ P₂ P] :
    HasSponge Block Out SQ (m >>= f) P where
  plan := (hm.plan.bind (fun a => (hf a).plan)).reindex hc.equiv

instance (priority := 150) instHasSpongeLoop {Base : Oracles} {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {S StepP : Type}
    (n : ℕ) {step : Fin n → S → Interact Base S} (s₀ : S)
    [hstep : ∀ (i : Fin n) (s : S), HasSponge Block Out SQ (step i s) StepP] :
    HasSponge Block Out SQ (Interact.loop n step s₀) (Fin n → StepP) where
  plan := SpongePlan.loop n (fun i s => (hstep i s).plan) s₀

instance (priority := 150) instHasSpongeDloop {Base : Oracles} {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {X : ℕ → Type} {StepP : ℕ → Type}
    {step : (k : ℕ) → X (k + 1) → Interact Base (X k)} (n : ℕ) (x : X n)
    [hstep : ∀ (k : ℕ) (x : X (k + 1)), HasSponge Block Out SQ (step k x) (StepP k)] :
    HasSponge Block Out SQ (Interact.dloop step n x) (SpongePlan.dloopProof StepP n) where
  plan := SpongePlan.dloop (fun k x => (hstep k x).plan) n x

/-- Synthesize a `SpongePlan` automatically via `[HasSponge Block Out SQ p Proof]`. -/
def SpongePlan.auto {Base : Oracles} {Digest : Type}
    (Block Out : Type) (SQ : SqueezeSpec Digest Out)
    {α Proof : Type} (p : Interact Base α) [h : HasSponge Block Out SQ p Proof] :
    SpongePlan Block Out SQ Proof p :=
  h.plan

end SpongeHandler
end Chained
end
end Drift.Core
