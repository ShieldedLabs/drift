import Drift.Core.Sim
import Drift.Core.Merkle

/-!
# Unsalted Position-Indexed Single & Multi-Stage Merkle Hiding (`Drift.Core.MerkleHiding`)

Adaptive ROM hiding for binary Merkle trees with **zero per-leaf salt** and **zero artificial
per-stage leaf oracle splitting**:

1. **Pruned-Frontier Simulator (`simCommitTree`):**
   Queries `O` only on opened leaves `{p | S p}` and their ancestor internal nodes, sampling
   each maximal unopened subtree's root freshly from `digestDraw` (`UniformHash H digestDraw`).

2. **Single-Tree Hiding & Root-Hit Bounds:**
   - `merkle_commit_hiding_sim` / `merkle_commit_hiding`: replaces `commitTree T d (W u)` with
     `simCommitTree T digestDraw d S openedVal` inside any adaptive `SimAlgo` / `PAlgo` game,
     charging `treeHidingErr H hMax d` (`O(4^d · H.pMax)`) plus `merkleWorkRate T d εLeaf`.
     For unsalted position-indexed leaves `W u p = (p, eval_u p)` with `+1` extra polynomial
     randomness, every fixed leaf query matches at most one `p` with probability `≤ 1 / |𝔽|`
     (no `2^d` union bound!).
   - `commitTree_root_in_set_le`: bounds `Pr[root ∈ R_bad]` on leaf-disjoint pre-logs with
     **zero leaf pre-work**.

3. **Multi-Stage Key-Disjoint `MerkleChain` Hiding (`merkle_chain_hiding_pointwise`,
   `merkle_chain_hiding`):**
   Simultaneously swaps `K` sequential Merkle commitments interleaved with arbitrary disjoint
   auxiliary `SimAlgo` steps (e.g., chained Fiat–Shamir `.patch` and sequential PoW `grindSimFrom`),
   requiring only **key-level** leaf disjointness `Disjoint (leafKeys T W) rest.allLeafKeys` so all
   `K` stages can share a single concrete `.base .leaf` oracle on `Chained.realOracles`!
-/

namespace Drift.Core
open Finset
open scoped BigOperators Classical

namespace Merkle

variable {O : Oracles} {Digest Val : Type}

/-! ## 1. Input-Independent Hash Law (`UniformHash`) and Frontier Simulator (`simCommitTree`) -/

/-- Every hash oracle in `H` outputs a digest distributed as `digestDraw`,
independently of its input query key. -/
structure UniformHash (H : DigestHash O Digest) (digestDraw : Draw Digest) : Prop where
  out_law : ∀ i (hi : H.IsHash i) (x : O.In i) (f : Digest → ℝ),
    (O.dist i x).mean (fun y => f (H.outDigest i hi y)) = digestDraw.mean f

/-- Restrict full Merkle openings to the opened subset `S`. -/
noncomputable def restrictOpenings {d : ℕ} (S : BitPath d → Prop)
    (pf : BitPath d → MerkleProof Digest d) : BitPath d → Option (MerkleProof Digest d) :=
  fun p => if S p then some (pf p) else none

/-- Pruned-frontier binary Merkle tree simulator: queries `O` only on opened leaves (`S p`)
and their ancestor internal nodes, sampling each maximal unopened subtree's root digest
freshly from `digestDraw`. -/
noncomputable def simCommitTree {H : DigestHash O Digest} (T : TreeSpec H Val)
    (digestDraw : Draw Digest) :
    (d : ℕ) → (S : BitPath d → Prop) → (BitPath d → Val) →
    PAlgo O (Digest × (BitPath d → Option (MerkleProof Digest d)))
  | 0, S, W =>
      if S .nil then do
        let y ← PAlgo.call T.leafIdx (T.encodeLeaf (W .nil))
        pure (H.outDigest T.leafIdx T.leafIdx_hash y, fun | .nil => some .nil)
      else do
        let h ← PAlgo.draw digestDraw
        pure (h, fun | .nil => none)
  | d + 1, S, W =>
      if ∃ p, S p then do
        let resL ← simCommitTree T digestDraw d
          (fun p => S (.cons false p)) (fun p => W (.cons false p))
        let resR ← simCommitTree T digestDraw d
          (fun p => S (.cons true p)) (fun p => W (.cons true p))
        let y ← PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))
        pure (H.outDigest T.nodeIdx T.nodeIdx_hash y, fun
          | .cons false p => (resL.2 p).map (.cons resR.1)
          | .cons true p => (resR.2 p).map (.cons resL.1))
      else do
        let h ← PAlgo.draw digestDraw
        pure (h, fun _ => none)

/-- `simCommitTree` depends ONLY on the opened leaves `{W p | S p}`. -/
theorem simCommitTree_congr_opened {H : DigestHash O Digest} (T : TreeSpec H Val)
    (digestDraw : Draw Digest) {d : ℕ} (S : BitPath d → Prop) {W₁ W₂ : BitPath d → Val}
    (hopen : ∀ p, S p → W₁ p = W₂ p) :
    simCommitTree T digestDraw d S W₁ = simCommitTree T digestDraw d S W₂ := by
  induction d with
  | zero =>
      unfold simCommitTree
      by_cases hS : S .nil
      · simp [hS, hopen .nil hS]
      · simp [hS]
  | succ d ih =>
      unfold simCommitTree
      by_cases hS : ∃ p, S p
      · simp only [hS, ↓reduceIte]
        rw [ih (fun p => S (.cons false p)) (fun p hp => hopen _ hp),
            ih (fun p => S (.cons true p)) (fun p hp => hopen _ hp)]
      · simp [hS]

theorem UniformHash.prob_eq_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (huni : UniformHash H digestDraw) (i : O.Idx) (hi : H.IsHash i) (x : O.In i)
    (h₀ : Digest) :
    digestDraw.prob (fun h => h = h₀) ≤ H.pMax := by
  unfold Draw.prob
  rw [← huni.out_law i hi x]
  exact H.digest_prob_le i hi x h₀

/-! ## 2. Per-Query Hiding Rate and Internal Collision Bounds -/

noncomputable section

/-- Per-query hiding work rate for a depth-`d` binary Merkle tree with single-query
unopened-leaf guessing rate `εLeaf`. -/
def merkleWorkRate {H : DigestHash O Digest} (T : TreeSpec H Val) (d : ℕ) (εLeaf : ℝ)
    (i : O.Idx) : ℝ :=
  (if i = T.leafIdx then εLeaf else 0) +
  (if i = T.nodeIdx then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0)

/-- Upper bound on `Pr[¬ Clean H]` for a depth-`d` binary Merkle tree (`≤ 2^(d+1) - 1` hashes). -/
def treeCleanErr (H : DigestHash O Digest) (hMax d : ℕ) : ℝ :=
  (((hMax : ℝ) + 1) * (((2 ^ (d + 1) - 1 : ℕ) : ℝ) * ((2 ^ (d + 1) : ℕ) : ℝ) / 2)) * H.pMax

/-- Recursive skeleton-commutation error for Hop 1 (`O(4^d · H.pMax)`). -/
def hop1Err (H : DigestHash O Digest) (hMax : ℕ) : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
      2 * hop1Err H hMax d +
      2 * treeCleanErr H hMax d +
      3 * ((2 ^ d : ℕ) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax

/-- Total internal collision error for Hop 1 + Hop 2 (`O(4^d · H.pMax)`). -/
def treeHidingErr (H : DigestHash O Digest) (hMax d : ℕ) : ℝ :=
  hop1Err H hMax d + 2 * treeCleanErr H hMax d

theorem treeCleanErr_nonneg (H : DigestHash O Digest) (hMax d : ℕ) :
    0 ≤ treeCleanErr H hMax d :=
  mul_nonneg (mul_nonneg (by positivity) (by positivity)) H.pMax_nonneg

theorem hop1Err_nonneg (H : DigestHash O Digest) (hMax d : ℕ) :
    0 ≤ hop1Err H hMax d := by
  induction d with
  | zero => simp [hop1Err]
  | succ d ih =>
      simp only [hop1Err]
      have h1 := treeCleanErr_nonneg H hMax d
      have h2 : 0 ≤ 3 * ((2 ^ d : ℕ) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax :=
        mul_nonneg (by positivity) H.pMax_nonneg
      linarith

theorem treeCleanErr_double_le (H : DigestHash O Digest) (hMax d : ℕ) :
    2 * treeCleanErr H hMax d ≤ treeCleanErr H hMax (d + 1) := by
  unfold treeCleanErr
  have h1 : (1 : ℕ) ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have h2 : (1 : ℕ) ≤ 2 ^ (d + 2) := Nat.one_le_two_pow
  have hc1 : ((2 ^ (d + 1) - 1 : ℕ) : ℝ) = (2 ^ (d + 1) : ℝ) - 1 := by rw [Nat.cast_sub h1]; simp
  have hc2 : ((2 ^ (d + 2) - 1 : ℕ) : ℝ) = (2 ^ (d + 2) : ℝ) - 1 := by rw [Nat.cast_sub h2]; simp
  have hpow : (2 ^ (d + 2) : ℝ) = 2 * (2 ^ (d + 1) : ℝ) := by rw [pow_succ]; ring
  have hpos : (1 : ℝ) ≤ (2 ^ (d + 1) : ℝ) := by exact_mod_cast h1
  have hcore : 2 * (((2 ^ (d + 1) : ℝ) - 1) * (2 ^ (d + 1) : ℝ) / 2) ≤
      ((2 * (2 ^ (d + 1) : ℝ) - 1) * (2 * (2 ^ (d + 1) : ℝ)) / 2) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hcore
    (mul_nonneg (by positivity : (0 : ℝ) ≤ (hMax : ℝ) + 1) H.pMax_nonneg)
  simpa [hc1, hc2, hpow, mul_assoc, mul_left_comm, mul_comm] using hmul

theorem treeHidingErr_le (H : DigestHash O Digest) (hMax d : ℕ) :
    treeHidingErr H hMax d ≤ (6 * (hMax : ℝ) + 8) * ((2 ^ d : ℝ) ^ 2) * H.pMax := by
  have hclean_le : ∀ n, treeCleanErr H hMax n ≤
      2 * ((hMax : ℝ) + 1) * ((2 ^ n : ℝ) ^ 2) * H.pMax := fun n => by
    unfold treeCleanErr
    have hc : ((2 ^ (n + 1) - 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (2 ^ (n + 1)) 1
    have hpow : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * (2 ^ n : ℝ) := by push_cast; rw [pow_succ]; ring
    have hinner : ((2 ^ (n + 1) - 1 : ℕ) : ℝ) * ((2 ^ (n + 1) : ℕ) : ℝ) / 2 ≤
        2 * ((2 ^ n : ℝ) ^ 2) := by
      have : ((2 ^ (n + 1) - 1 : ℕ) : ℝ) ≤ 2 * (2 ^ n : ℝ) := by rw [← hpow]; exact hc
      rw [hpow]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    have hmul := mul_le_mul_of_nonneg_left hinner
      (mul_nonneg (by positivity : (0 : ℝ) ≤ (hMax : ℝ) + 1) H.pMax_nonneg)
    linarith
  have hhop : hop1Err H hMax d ≤ (2 * (hMax : ℝ) + 4) * ((2 ^ d : ℝ) ^ 2) * H.pMax := by
    induction d with
    | zero =>
        simp only [hop1Err, pow_zero, one_pow, mul_one]
        exact mul_nonneg (by positivity) H.pMax_nonneg
    | succ d ih =>
        simp only [hop1Err]
        have h3 : 3 * ((2 ^ d : ℕ) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax ≤
            3 * ((2 ^ d : ℝ) ^ 2) * H.pMax := by
          have h1 : (1 : ℕ) ≤ 2 ^ d := Nat.one_le_two_pow
          have hc : ((2 ^ d - 1 : ℕ) : ℝ) ≤ (2 ^ d : ℝ) := by rw [Nat.cast_sub h1]; simp
          have hprod : 3 * ((2 ^ d : ℕ) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) ≤ 3 * ((2 ^ d : ℝ) ^ 2) := by
            push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
          exact mul_le_mul_of_nonneg_right hprod H.pMax_nonneg
        have hpow4 : ((2 ^ (d + 1) : ℝ) ^ 2) = 4 * ((2 ^ d : ℝ) ^ 2) := by rw [pow_succ]; ring
        rw [hpow4]
        have hnn : 0 ≤ ((2 ^ d : ℝ) ^ 2) * H.pMax := mul_nonneg (sq_nonneg _) H.pMax_nonneg
        nlinarith [hclean_le d]
  unfold treeHidingErr; linarith [hclean_le d]

/-! ## 3. Structural Key Counts, Cleanliness, and Node-Hitting Bounds of `commitTree` -/

def leafKeys {H : DigestHash O Digest} (T : TreeSpec H Val) {d : ℕ} (W : BitPath d → Val) :
    Finset (Oracles.Key O) :=
  Finset.univ.image (fun p : BitPath d => (⟨T.leafIdx, T.encodeLeaf (W p)⟩ : Oracles.Key O))

def unopenedLeafKeys {H : DigestHash O Digest} (T : TreeSpec H Val) {d : ℕ}
    (S : BitPath d → Prop) (W : BitPath d → Val) : Finset (Oracles.Key O) :=
  (Finset.univ.filter (fun p : BitPath d => ¬ S p)).image
    (fun p : BitPath d => (⟨T.leafIdx, T.encodeLeaf (W p)⟩ : Oracles.Key O))

def IsNodeKey {H : DigestHash O Digest} (T : TreeSpec H Val) (k : Oracles.Key O) : Prop :=
  ∃ hL hR, k = ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩

def IsNodeEntry {H : DigestHash O Digest} (T : TreeSpec H Val) (e : Entry O) : Prop :=
  IsNodeKey T (Log.entryKey e)

def nodeEntryCount {H : DigestHash O Digest} (T : TreeSpec H Val) (ℓ : Log O) : ℕ :=
  (ℓ.filter (fun e => decide (IsNodeEntry T e))).length

def commitTreeBody {H : DigestHash O Digest} (T : TreeSpec H Val) :
    (d : ℕ) → (BitPath d → Val) → PAlgo O (Oracles.Key O)
  | 0, W => pure ⟨T.leafIdx, T.encodeLeaf (W .nil)⟩
  | d + 1, W => do
      let resL ← commitTree T d (fun p => W (.cons false p))
      let resR ← commitTree T d (fun p => W (.cons true p))
      pure ⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩

def commitTreeRoot {H : DigestHash O Digest} (T : TreeSpec H Val) :
    (d : ℕ) → (BitPath d → Val) → PAlgo O Digest
  | 0, W => do
      let y ← PAlgo.call T.leafIdx (T.encodeLeaf (W .nil))
      pure (H.outDigest T.leafIdx T.leafIdx_hash y)
  | d + 1, W => do
      let resL ← commitTree T d (fun p => W (.cons false p))
      let resR ← commitTree T d (fun p => W (.cons true p))
      let y ← PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))
      pure (H.outDigest T.nodeIdx T.nodeIdx_hash y)

theorem evalMean_commitTree_root {H : DigestHash O Digest} (T : TreeSpec H Val)
    (d : ℕ) (W : BitPath d → Val) (ℓ : Log O) (f : Log O → Digest → ℝ) :
    evalMean (commitTree T d W) ℓ (fun ℓ' r => f ℓ' r.1) =
      evalMean (commitTreeRoot T d W) ℓ f := by
  cases d <;> simp [commitTree, commitTreeRoot, evalMean.bind_eq]

theorem evalMean_commitTreeRoot_eq_body {H : DigestHash O Digest} (T : TreeSpec H Val)
    (d : ℕ) (W : BitPath d → Val) (ℓ : Log O) (f : Log O → Digest → ℝ) :
    evalMean (commitTreeRoot T d W) ℓ f =
      evalMean (commitTreeBody T d W) ℓ (fun ℓ_b k_top =>
        if hi : H.IsHash k_top.1 then
          evalMean (PAlgo.call k_top.1 k_top.2) ℓ_b (fun ℓ' y => f ℓ' (H.outDigest k_top.1 hi y))
        else 0) := by
  cases d with
  | zero => simp [commitTreeRoot, commitTreeBody, T.leafIdx_hash]
  | succ _ => simp [commitTreeRoot, commitTreeBody, evalMean.bind_eq, T.nodeIdx_hash]

private theorem everyLeaf_true {α : Type} (p : PAlgo O α) (ℓ : Log O) :
    EveryLeaf p ℓ (fun _ _ => True) := by
  induction p generalizing ℓ with
  | pure _ => trivial
  | sample _ _ ih => exact fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [EveryLeaf]; cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact fun y _ => ih y _

private theorem evalMean_congr_everyLeaf {α : Type} {p : PAlgo O α} {ℓ : Log O}
    {P : Log O → α → Prop} (hp : EveryLeaf p ℓ P) {f g : Log O → α → ℝ}
    (h : ∀ ℓ' a, P ℓ' a → f ℓ' a = g ℓ' a) :
    evalMean p ℓ f = evalMean p ℓ g :=
  le_antisymm (EveryLeaf.evalMean_mono hp fun ℓ' a ha => (h ℓ' a ha).le)
    (EveryLeaf.evalMean_mono hp fun ℓ' a ha => (h ℓ' a ha).ge)

private theorem everyLeaf_mem_evalDraw {α : Type} {p : PAlgo O α} {ℓ : Log O}
    {P : Log O → α → Prop} (hp : EveryLeaf p ℓ P) :
    ∀ x ∈ (evalDraw p ℓ).support, P x.1 x.2 := by
  induction p generalizing ℓ with
  | pure _ =>
      intro x hx; simp only [evalDraw, Draw.pure, Finset.mem_singleton] at hx; subst hx; exact hp
  | sample d _ ih =>
      intro x hx; simp only [evalDraw, Draw.bind, Finset.mem_biUnion] at hx
      rcases hx with ⟨b, hb, hx'⟩; exact ih b (hp b hb) x hx'
  | query i x₀ _ ih =>
      intro x hx; simp only [EveryLeaf] at hp; simp only [evalDraw] at hx
      cases hlook : Log.lookup ℓ i x₀ with
      | some y => rw [hlook] at hp hx; exact ih y hp x hx
      | none =>
          rw [hlook] at hp hx; simp only [Draw.bind, Finset.mem_biUnion] at hx
          rcases hx with ⟨y, hy, hx'⟩; exact ih y (hp y hy) x hx'

private theorem two_pow_sub_one_add (d : ℕ) : 2 ^ d - 1 + (2 ^ d - 1) + 1 = 2 ^ (d + 1) - 1 := by
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, mul_two]
  omega

private theorem evalMean_unit {α : Type} (p : PAlgo O α) (ℓ : Log O) (f : Log O → α → ℝ)
    (hf : ∀ ℓ' a, 0 ≤ f ℓ' a ∧ f ℓ' a ≤ 1) : 0 ≤ evalMean p ℓ f ∧ evalMean p ℓ f ≤ 1 :=
  ⟨(evalMean.const p ℓ 0).symm.trans_le (evalMean.mono p ℓ fun a b => (hf a b).1),
   (evalMean.mono p ℓ fun a b => (hf a b).2).trans (evalMean.const p ℓ 1).le⟩

private theorem evalSimMean_unit {α : Type} (s : SimAlgo O α) (ℓ : Log O) (f : Log O → α → ℝ)
    (hf : ∀ ℓ' a, 0 ≤ f ℓ' a ∧ f ℓ' a ≤ 1) : 0 ≤ evalSimMean s ℓ f ∧ evalSimMean s ℓ f ≤ 1 :=
  ⟨(evalSimMean.const s ℓ 0).symm.trans_le (evalSimMean.mono s ℓ fun a b => (hf a b).1),
   (evalSimMean.mono s ℓ fun a b => (hf a b).2).trans (evalSimMean.const s ℓ 1).le⟩

private theorem draw_mean_unit {Ω' : Type} (d : Draw Ω') (f : Ω' → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : 0 ≤ d.mean f ∧ d.mean f ≤ 1 :=
  ⟨d.mean_nonneg fun a _ => (hf a).1, (d.mean_mono fun a _ => (hf a).2).trans (d.mean_const 1).le⟩

private theorem abs_sub_le_one_of_unit {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    |a - b| ≤ 1 := by rw [abs_le]; constructor <;> linarith

private theorem abs_draw_mean_sub_le {Ω' : Type} (d : Draw Ω') (f g : Ω' → ℝ) :
    |d.mean f - d.mean g| ≤ d.mean (fun x => |f x - g x|) := by
  rw [← Draw.mean_sub]; exact d.abs_mean_le _

private theorem abs_evalMean_sub_le {α : Type} (p : PAlgo O α) (ℓ : Log O) (f g : Log O → α → ℝ) :
    |evalMean p ℓ f - evalMean p ℓ g| ≤ evalMean p ℓ (fun ℓ' a => |f ℓ' a - g ℓ' a|) := by
  rw [← evalMean.sub]; exact evalMean.abs_le p ℓ _

private theorem abs_evalSimMean_sub_le {α : Type} (s : SimAlgo O α) (ℓ : Log O) (f g : Log O → α → ℝ) :
    |evalSimMean s ℓ f - evalSimMean s ℓ g| ≤ evalSimMean s ℓ (fun ℓ' a => |f ℓ' a - g ℓ' a|) := by
  rw [← evalSimMean.sub]; exact evalSimMean.abs_le_mean_abs s ℓ _

private theorem draw_mean_ite_evalMean {Ω' α : Type} (d : Draw Ω') (b : Ω' → Bool)
    (p : PAlgo O α) (ℓ : Log O) (f : Ω' → Log O → α → ℝ) :
    d.mean (fun y => if b y then evalMean p ℓ (f y) else 0) =
      evalMean p ℓ (fun ℓ' a => d.mean (fun y => if b y then f y ℓ' a else 0)) := by
  rw [← draw_mean_evalMean_comm]
  exact d.mean_congr fun y _ => by cases b y <;> simp [evalMean.const]

private theorem draw_mean_ite_evalSimMean {Ω' α : Type} (d : Draw Ω') (b : Ω' → Bool)
    (s : SimAlgo O α) (ℓ : Log O) (f : Ω' → Log O → α → ℝ) :
    d.mean (fun y => if b y then evalSimMean s ℓ (f y) else 0) =
      evalSimMean s ℓ (fun ℓ' a => d.mean (fun y => if b y then f y ℓ' a else 0)) := by
  rw [← draw_mean_evalSimMean_comm]
  exact d.mean_congr fun y _ => by cases b y <;> simp [evalSimMean.const]

private theorem draw_mean_ite_draw {Ω₁ Ω₂ : Type} (d₁ : Draw Ω₁) (b : Ω₁ → Bool)
    (d₂ : Draw Ω₂) (f : Ω₁ → Ω₂ → ℝ) :
    d₁.mean (fun y => if b y then d₂.mean (f y) else 0) =
      d₂.mean (fun z => d₁.mean (fun y => if b y then f y z else 0)) := by
  rw [← Draw.mean_comm]
  exact d₁.mean_congr fun y _ => by cases b y <;> simp [Draw.mean_const]

private theorem evalMean_finset_sum {α ι : Type} (p : PAlgo O α) (ℓ : Log O)
    (S : Finset ι) (f : ι → Log O → α → ℝ) :
    ∑ i ∈ S, evalMean p ℓ (f i) = evalMean p ℓ (fun ℓ' a => ∑ i ∈ S, f i ℓ' a) := by
  induction S using Finset.induction_on with
  | empty => simp [evalMean.const]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← evalMean.add]
      exact evalMean.congr p ℓ fun ℓ' x => (Finset.sum_insert (f := fun i => f i ℓ' x) ha).symm

private theorem hitCount_mono {B₁ B₂ : Finset (Oracles.Key O)} (hsub : B₁ ⊆ B₂) (ℓ : Log O) :
    hitCount B₁ ℓ ≤ hitCount B₂ ℓ := by
  induction ℓ with
  | nil => simp [hitCount]
  | cons e _ ih =>
      simp only [hitCount, List.map_cons, List.sum_cons] at ih ⊢
      by_cases h1 : Log.entryKey e ∈ B₁
      · have h2 := hsub h1
        simp only [h1, h2, ↓reduceIte]; linarith
      · simp only [h1, ↓reduceIte]; split_ifs <;> linarith

private theorem hitCount_union_le (B₁ B₂ : Finset (Oracles.Key O)) (ℓ : Log O) :
    hitCount (B₁ ∪ B₂) ℓ ≤ hitCount B₁ ℓ + hitCount B₂ ℓ := by
  induction ℓ with
  | nil => simp [hitCount]
  | cons e rest ih =>
      have hc : ∀ B, hitCount B (e :: rest) = (if Log.entryKey e ∈ B then (1 : ℝ) else 0) + hitCount B rest :=
        fun _ => rfl
      rw [hc, hc, hc]
      simp only [Finset.mem_union]
      by_cases h1 : Log.entryKey e ∈ B₁
      · simp only [h1, true_or, ↓reduceIte]; split_ifs <;> linarith
      · by_cases h2 : Log.entryKey e ∈ B₂ <;>
          simp only [h1, h2, or_true, or_false, ↓reduceIte] <;> linarith

private theorem hitCount_disjoint_union {B₁ B₂ : Finset (Oracles.Key O)}
    (hd : Disjoint B₁ B₂) (ℓ : Log O) :
    hitCount B₁ ℓ + hitCount B₂ ℓ = hitCount (B₁ ∪ B₂) ℓ := by
  induction ℓ with
  | nil => simp [hitCount]
  | cons e rest ih =>
      have hc : ∀ B, hitCount B (e :: rest) = (if Log.entryKey e ∈ B then (1 : ℝ) else 0) + hitCount B rest :=
        fun _ => rfl
      rw [hc, hc, hc]
      simp only [Finset.mem_union]
      by_cases h1 : Log.entryKey e ∈ B₁
      · have h2 : Log.entryKey e ∉ B₂ := Finset.disjoint_left.mp hd h1
        simp only [h1, h2, true_or, ↓reduceIte]; linarith
      · by_cases h2 : Log.entryKey e ∈ B₂ <;>
          simp only [h1, h2, or_true, or_false, ↓reduceIte] <;> linarith

private theorem leafKeys_sub_left {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} (W : BitPath (d + 1) → Val) :
    leafKeys T (fun p => W (.cons false p)) ⊆ leafKeys T W := by
  intro k hk; simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with ⟨p, rfl⟩; exact ⟨.cons false p, rfl⟩

private theorem leafKeys_sub_right {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} (W : BitPath (d + 1) → Val) :
    leafKeys T (fun p => W (.cons true p)) ⊆ leafKeys T W := by
  intro k hk; simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with ⟨p, rfl⟩; exact ⟨.cons true p, rfl⟩

theorem unopenedLeafKeys_subset_leafKeys {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} (S : BitPath d → Prop) (W : BitPath d → Val) :
    unopenedLeafKeys T S W ⊆ leafKeys T W := by
  intro k hk
  simp only [unopenedLeafKeys, leafKeys, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hk ⊢
  rcases hk with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩

private theorem mem_leafKeys_fst {H : DigestHash O Digest} {T : TreeSpec H Val}
    {d : ℕ} {W : BitPath d → Val} {k : Oracles.Key O} (h : k ∈ leafKeys T W) :
    k.1 = T.leafIdx := by
  simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at h
  rcases h with ⟨_, hp⟩; exact (congrArg Sigma.fst hp).symm

private theorem mem_leafKeys_idx {H : DigestHash O Digest} {T : TreeSpec H Val}
    {d : ℕ} {W : BitPath d → Val} {e : Entry O} (h : Log.entryKey e ∈ leafKeys T W) :
    e.idx = T.leafIdx :=
  mem_leafKeys_fst h

private theorem unopenedLeafKeys_union {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} (S : BitPath (d + 1) → Prop) (W : BitPath (d + 1) → Val) :
    unopenedLeafKeys T S W =
      unopenedLeafKeys T (fun p => S (.cons false p)) (fun p => W (.cons false p)) ∪
      unopenedLeafKeys T (fun p => S (.cons true p)) (fun p => W (.cons true p)) := by
  ext k
  simp only [unopenedLeafKeys, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    cases p with
    | cons b rest => cases b <;> [exact Or.inl ⟨rest, hp, rfl⟩; exact Or.inr ⟨rest, hp, rfl⟩]
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨.cons false p, hp, rfl⟩
    · exact ⟨.cons true p, hp, rfl⟩

private theorem leafKeys_disjoint_LR {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} {W : BitPath (d + 1) → Val} (hinj : Function.Injective W) :
    Disjoint (leafKeys T (fun p => W (.cons false p))) (leafKeys T (fun p => W (.cons true p))) := by
  rw [Finset.disjoint_left]; intro k hL hR
  simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at hL hR
  rcases hL with ⟨_, rfl⟩; rcases hR with ⟨_, heq⟩
  cases hinj (T.encodeLeaf_inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2))

private theorem unopenedLeafKeys_disjoint_LR {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} (S : BitPath (d + 1) → Prop) {W : BitPath (d + 1) → Val} (hinj : Function.Injective W) :
    Disjoint (unopenedLeafKeys T (fun p => S (.cons false p)) (fun p => W (.cons false p)))
      (unopenedLeafKeys T (fun p => S (.cons true p)) (fun p => W (.cons true p))) :=
  (leafKeys_disjoint_LR T hinj).mono (unopenedLeafKeys_subset_leafKeys T _ _)
    (unopenedLeafKeys_subset_leafKeys T _ _)

private theorem treeSuffix_combine {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} {W : BitPath (d + 1) → Val} {sufL sufR : Log O}
    (hEL : ∀ e ∈ sufL, Log.entryKey e ∈ leafKeys T (fun p => W (.cons false p)) ∨ IsNodeEntry T e)
    (hER : ∀ e ∈ sufR, Log.entryKey e ∈ leafKeys T (fun p => W (.cons true p)) ∨ IsNodeEntry T e) :
    ∀ e ∈ sufL ++ sufR, Log.entryKey e ∈ leafKeys T W ∨ IsNodeEntry T e := fun e he => by
  rcases List.mem_append.mp he with hL | hR
  · exact (hEL e hL).imp (fun hl => leafKeys_sub_left T W hl) id
  · exact (hER e hR).imp (fun hl => leafKeys_sub_right T W hl) id

private theorem inj_left {d : ℕ} {W : BitPath (d + 1) → Val} (hinj : Function.Injective W) :
    Function.Injective (fun p => W (.cons false p)) := fun _ _ h => by have := hinj h; cases this; rfl

private theorem inj_right {d : ℕ} {W : BitPath (d + 1) → Val} (hinj : Function.Injective W) :
    Function.Injective (fun p => W (.cons true p)) := fun _ _ h => by have := hinj h; cases this; rfl

private theorem hashCount_append (H : DigestHash O Digest) (ℓ₁ ℓ₂ : Log O) :
    hashCount H (ℓ₁ ++ ℓ₂) = hashCount H ℓ₁ + hashCount H ℓ₂ := by simp [hashCount]

private theorem otherCount_append (H : DigestHash O Digest) (ℓ₁ ℓ₂ : Log O) :
    otherCount H (ℓ₁ ++ ℓ₂) = otherCount H ℓ₁ + otherCount H ℓ₂ := by simp [otherCount]

private theorem nodeEntryCount_append {H : DigestHash O Digest} (T : TreeSpec H Val)
    (ℓ₁ ℓ₂ : Log O) :
    nodeEntryCount T (ℓ₁ ++ ℓ₂) = nodeEntryCount T ℓ₁ + nodeEntryCount T ℓ₂ := by
  simp [nodeEntryCount]

private theorem commitTreeBody_everyLeaf_isHash {H : DigestHash O Digest} (T : TreeSpec H Val)
    (d : ℕ) (W : BitPath d → Val) (ℓ : Log O) :
    EveryLeaf (commitTreeBody T d W) ℓ (fun _ k_top => H.IsHash k_top.1) := by
  cases d with
  | zero => exact T.leafIdx_hash
  | succ _ =>
      unfold commitTreeBody
      exact EveryLeaf.bind (everyLeaf_true _ _) fun _ _ _ =>
        EveryLeaf.bind (everyLeaf_true _ _) fun _ _ _ => T.nodeIdx_hash

theorem commitTree_everyLeaf_shape {H : DigestHash O Digest} (T : TreeSpec H Val)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) (W : BitPath d → Val) (ℓ : Log O) :
    EveryLeaf (commitTree T d W) ℓ (fun ℓ' _ =>
      ∃ suf, ℓ' = ℓ ++ suf ∧
        (∀ e ∈ suf, Log.entryKey e ∈ leafKeys T W ∨ IsNodeEntry T e) ∧
        hashCount H suf ≤ 2 ^ (d + 1) - 1 ∧
        otherCount H suf = 0 ∧
        nodeEntryCount T suf ≤ 2 ^ d - 1) := by
  induction d generalizing ℓ with
  | zero =>
      unfold commitTree PAlgo.call; simp only [Bind.bind, PAlgo.bind, EveryLeaf]
      cases Log.lookup ℓ T.leafIdx (T.encodeLeaf (W .nil)) with
      | some _ =>
          exact ⟨[], by simp, (fun _ h => by cases h), by simp [hashCount], by simp [otherCount],
            by simp [nodeEntryCount]⟩
      | none =>
          intro y _
          refine ⟨[Entry.mk T.leafIdx (T.encodeLeaf (W .nil)) y], rfl, ?_,
            by simp [hashCount, T.leafIdx_hash], by simp [otherCount, T.leafIdx_hash], ?_⟩
          · intro e he; simp only [List.mem_singleton] at he; subst he; left; simp [leafKeys, Log.entryKey]
          · have hnot : ¬ IsNodeEntry T (Entry.mk T.leafIdx (T.encodeLeaf (W .nil)) y) := by
              rintro ⟨hL, hR, heq⟩; exact hsep (W .nil) hL hR heq
            simp [nodeEntryCount, hnot]
  | succ d ih =>
      unfold commitTree
      refine EveryLeaf.bind (ih (fun p => W (.cons false p)) ℓ) fun ℓ₁ resL ⟨sufL, hℓ₁, hEL, hHL, hOL, hNL⟩ => ?_
      refine EveryLeaf.bind (ih (fun p => W (.cons true p)) ℓ₁) fun ℓ₂ resR ⟨sufR, hℓ₂, hER, hHR, hOR, hNR⟩ => ?_
      unfold PAlgo.call; simp only [Bind.bind, PAlgo.bind, EveryLeaf]
      have hpow := two_pow_sub_one_add (d + 1)
      have hpowN := two_pow_sub_one_add d
      have hcomb := treeSuffix_combine T hEL hER
      cases Log.lookup ℓ₂ T.nodeIdx (T.encodeNode (resL.1, resR.1)) with
      | some _ =>
          exact ⟨sufL ++ sufR, by simp [hℓ₂, hℓ₁, List.append_assoc], hcomb,
            by rw [hashCount_append]; omega, by rw [otherCount_append]; omega,
            by rw [nodeEntryCount_append]; omega⟩
      | none =>
          intro y _
          refine ⟨sufL ++ sufR ++ [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y],
            by simp [Log.snoc, hℓ₂, hℓ₁, List.append_assoc], ?_, ?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_append.mp he with hLR | htop
            · exact hcomb e hLR
            · simp only [List.mem_singleton] at htop; subst htop; exact Or.inr ⟨resL.1, resR.1, rfl⟩
          · rw [hashCount_append, hashCount_append]
            have ht : hashCount H [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y] = 1 := by
              simp [hashCount, T.nodeIdx_hash]
            omega
          · rw [otherCount_append, otherCount_append]
            have ht : otherCount H [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y] = 0 := by
              simp [otherCount, T.nodeIdx_hash]
            omega
          · rw [nodeEntryCount_append, nodeEntryCount_append]
            have hyes : IsNodeEntry T (Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y) := ⟨resL.1, resR.1, rfl⟩
            have ht : nodeEntryCount T [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y] = 1 := by
              simp [nodeEntryCount, hyes]
            omega

private theorem seen_card_le_hashOnly (H : DigestHash O Digest) {hMax : ℕ}
    (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (ℓ : Log O) (hzero : otherCount H ℓ = 0) :
    (seen H ℓ).card ≤ (hMax + 1) * hashCount H ℓ := by
  induction ℓ with
  | nil => simp [seen, hashCount]
  | cons e rest ih =>
      have hi : H.IsHash e.idx := by
        by_contra hnot
        have : otherCount H (e :: rest) = otherCount H rest + 1 := by simp [otherCount, hnot]
        omega
      have hrest0 : otherCount H rest = 0 := by
        have : otherCount H (e :: rest) = otherCount H rest := by simp [otherCount, hi]
        omega
      have he : (entryDigests H e).card ≤ hMax + 1 := by
        simp only [entryDigests, hi, ↓reduceDIte]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hHash e.idx hi e.input) 1)
      have hhc : hashCount H (e :: rest) = hashCount H rest + 1 := by simp [hashCount, hi]
      have hu := Finset.card_union_le (entryDigests H e) (seen H rest)
      have hrec := ih hrest0
      change (entryDigests H e ∪ seen H rest).card ≤ _
      rw [hhc]; nlinarith

private theorem totalDrift_hashOnly_le (H : DigestHash O Digest) {hMax : ℕ}
    (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (ℓ : Log O) (hzero : otherCount H ℓ = 0) :
    totalDrift (hashDrift H) ℓ ≤
      (((hMax : ℝ) + 1) * ((hashCount H ℓ : ℝ) * ((hashCount H ℓ : ℝ) + 1) / 2)) * H.pMax := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [totalDrift, totalDriftFrom, hashCount]
  | append_singleton pref e ih =>
      rcases e with ⟨idx, inp, out⟩
      have hsnoc : pref ++ [Entry.mk idx inp out] = Log.snoc pref idx inp out := rfl
      rw [hsnoc] at hzero ⊢
      have hother_split := otherCount_snoc H pref idx inp out
      have hi : H.IsHash idx := by
        by_contra hnot; simp [hnot] at hother_split; omega
      have hpref0 : otherCount H pref = 0 := by simp [hi] at hother_split; omega
      have hhc : hashCount H (Log.snoc pref idx inp out) = hashCount H pref + 1 := by
        simp [hashCount_snoc, hi]
      rw [totalDrift_snoc, hhc]
      have hseen : ((seen H pref).card : ℝ) ≤ ((hMax : ℝ) + 1) * (hashCount H pref : ℝ) := by
        exact_mod_cast seen_card_le_hashOnly H hHash pref hpref0
      have hstep_card : ((seen H pref ∪ H.refs idx inp).card : ℝ) ≤
          ((hMax : ℝ) + 1) * ((hashCount H pref : ℝ) + 1) := by
        have hu : ((seen H pref ∪ H.refs idx inp).card : ℝ) ≤
            ((seen H pref).card : ℝ) + ((H.refs idx inp).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        have hr : ((H.refs idx inp).card : ℝ) ≤ (hMax : ℝ) := by exact_mod_cast hHash idx hi inp
        linarith
      have hstep : hashDrift H idx pref inp ≤
          (((hMax : ℝ) + 1) * ((hashCount H pref : ℝ) + 1)) * H.pMax := by
        simpa [hashDrift, hi] using mul_le_mul_of_nonneg_right hstep_card H.pMax_nonneg
      have hrec := ih hpref0
      push_cast; linarith

theorem commitTree_not_clean_le {H : DigestHash O Digest} (T : TreeSpec H Val)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) (W : BitPath d → Val) :
    evalProb (commitTree T d W) [] (fun ℓ' _ => ¬ Clean H ℓ') ≤ treeCleanErr H hMax d := by
  refine (evalProb_not_clean_le H (commitTree T d W)).trans ?_
  calc
    evalMean (commitTree T d W) [] (fun ℓ' _ => totalDrift (hashDrift H) ℓ')
      ≤ evalMean (commitTree T d W) [] (fun _ _ => treeCleanErr H hMax d) := by
        refine EveryLeaf.evalMean_mono (commitTree_everyLeaf_shape T hsep d W []) fun ℓ' _ ⟨suf, hℓ', _, hH, hO, _⟩ => ?_
        rw [List.nil_append] at hℓ'; rw [hℓ']
        refine (totalDrift_hashOnly_le H hHash suf hO).trans ?_
        unfold treeCleanErr
        have h1 : (hashCount H suf : ℝ) ≤ ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hH
        have h2 : (hashCount H suf : ℝ) + 1 ≤ ((2 ^ (d + 1) : ℕ) : ℝ) := by
          have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
          have : hashCount H suf + 1 ≤ 2 ^ (d + 1) := by omega
          exact_mod_cast this
        have hprod : (hashCount H suf : ℝ) * ((hashCount H suf : ℝ) + 1) / 2 ≤
            ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * ((2 ^ (d + 1) : ℕ) : ℝ) / 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (hashCount H suf)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (by positivity)) H.pMax_nonneg
    _ = treeCleanErr H hMax d := evalMean.const _ _ _

theorem commitTreeBody_not_clean_le {H : DigestHash O Digest} (T : TreeSpec H Val)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) (W : BitPath d → Val) :
    evalProb (commitTreeBody T d W) [] (fun ℓ_b _ => ¬ Clean H ℓ_b) ≤ treeCleanErr H hMax d := by
  have hle : evalProb (commitTreeBody T d W) [] (fun ℓ_b _ => ¬ Clean H ℓ_b) ≤
      evalProb (commitTree T d W) [] (fun ℓ' _ => ¬ Clean H ℓ') := by
    have hrew : evalProb (commitTree T d W) [] (fun ℓ' _ => ¬ Clean H ℓ') =
        evalMean (commitTreeRoot T d W) [] (fun ℓ' _ => if ¬ Clean H ℓ' then (1 : ℝ) else 0) := by
      rw [← evalMean_commitTree_root]
      exact evalMean.congr _ _ fun _ _ => by congr
    rw [hrew, evalMean_commitTreeRoot_eq_body]
    unfold evalProb; dsimp only
    refine EveryLeaf.evalMean_mono (commitTreeBody_everyLeaf_isHash T d W []) fun ℓ_b k_top hi => ?_
    simp only [hi, ↓reduceDIte]
    by_cases hcl : Clean H ℓ_b
    · simp only [hcl, not_true_eq_false, ↓reduceIte]
      exact (evalMean.const _ _ 0).symm.trans_le (evalMean.mono _ _ fun _ _ => by split_ifs <;> norm_num)
    · simp only [hcl, not_false_eq_true, ↓reduceIte]
      unfold PAlgo.call; simp only [evalMean]
      cases Log.lookup ℓ_b k_top.1 k_top.2 with
      | some _ => simp [hcl]
      | none =>
          have hcongr : ∀ y ∈ (O.dist k_top.1 k_top.2).support,
              (if ¬ Clean H (Log.snoc ℓ_b k_top.1 k_top.2 y) then (1 : ℝ) else 0) = 1 := fun y _ => by
            have hnot : ¬ Clean H (Log.snoc ℓ_b k_top.1 k_top.2 y) := fun h =>
              hcl ((clean_snoc H ℓ_b k_top.1 k_top.2 y).mp h).1
            simp [hnot]
          rw [(O.dist k_top.1 k_top.2).mean_congr hcongr, (O.dist k_top.1 k_top.2).mean_const]
  exact hle.trans (commitTree_not_clean_le T hHash hsep d W)

private theorem disjoint_leafKeys_of_treeSuffix {H : DigestHash O Digest} (T : TreeSpec H Val)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    {d : ℕ} {W : BitPath (d + 1) → Val} (hinj : Function.Injective W)
    {ℓ sufL : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ))
    (hEL : ∀ e ∈ sufL, Log.entryKey e ∈ leafKeys T (fun p => W (.cons false p)) ∨ IsNodeEntry T e) :
    Disjoint (leafKeys T (fun p => W (.cons true p))) (Log.keysOf (ℓ ++ sufL)) := by
  rw [Log.keysOf_append, Finset.disjoint_union_right]
  refine ⟨Finset.disjoint_of_subset_left (leafKeys_sub_right T W) hdisj,
    Finset.disjoint_right.mpr fun k hk hmemR => ?_⟩
  simp only [Log.keysOf, List.mem_toFinset, List.mem_map] at hk
  rcases hk with ⟨e, he, rfl⟩
  rcases hEL e he with hL | ⟨h1, h2, hnode⟩
  · exact Finset.disjoint_left.mp (leafKeys_disjoint_LR T hinj) hL hmemR
  · simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at hmemR
    rcases hmemR with ⟨p, hp⟩
    exact hsep (W (.cons true p)) h1 h2 (hp.trans hnode)

private theorem commitTree_clean_no_ref_root {H : DigestHash O Digest} (T : TreeSpec H Val)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ)) :
    EveryLeaf (commitTree T d W) ℓ (fun ℓ' res =>
      Clean H ℓ' → ∀ e ∈ ℓ', res.1 ∉ H.refs e.idx e.input) := by
  induction d generalizing ℓ with
  | zero =>
      have hnot : (⟨T.leafIdx, T.encodeLeaf (W .nil)⟩ : Oracles.Key O) ∉ Log.keysOf ℓ :=
        Finset.disjoint_left.mp hdisj (by simp [leafKeys])
      have hfresh : Log.lookup ℓ T.leafIdx (T.encodeLeaf (W .nil)) = none :=
        (Log.lookup_eq_none_iff_not_mem_keys ℓ _ _).mpr hnot
      unfold commitTree PAlgo.call
      simp only [Bind.bind, PAlgo.bind, EveryLeaf, hfresh]
      intro y _ hcl e he
      have hnh := ((clean_snoc H ℓ _ _ y).mp hcl).2 T.leafIdx_hash
      simp only [Log.snoc, List.mem_append, List.mem_singleton] at he
      rcases he with hℓ | rfl
      · intro href
        exact hnh (Finset.mem_union_left _
          ((mem_seen_iff H ℓ _).mpr ⟨e, hℓ, refs_subset_entryDigests H e href⟩))
      · intro href; exact hnh (Finset.mem_union_right _ href)
  | succ d ih =>
      unfold commitTree
      refine EveryLeaf.bind (commitTree_everyLeaf_shape T hsep d (fun p => W (.cons false p)) ℓ)
        fun ℓ₁ resL ⟨sufL, hℓ₁, hEL, _, _, _⟩ => ?_
      have hdisjR : Disjoint (leafKeys T (fun p => W (.cons true p))) (Log.keysOf ℓ₁) := by
        rw [hℓ₁]; exact disjoint_leafKeys_of_treeSuffix T hsep hinj hdisj hEL
      refine EveryLeaf.bind (ih (inj_right hinj) hdisjR) fun ℓ₂ resR hnoRefR => ?_
      unfold PAlgo.call
      simp only [Bind.bind, PAlgo.bind, EveryLeaf]
      cases hlook : Log.lookup ℓ₂ T.nodeIdx (T.encodeNode (resL.1, resR.1)) with
      | some _ =>
          intro hcl; exfalso
          exact hnoRefR hcl _ (Log.lookup_eq_some_mem hlook) (T.node_refs resL.1 resR.1).2
      | none =>
          intro y _ hcl e he
          have hnh := ((clean_snoc H ℓ₂ _ _ y).mp hcl).2 T.nodeIdx_hash
          simp only [Log.snoc, List.mem_append, List.mem_singleton] at he
          rcases he with h₂ | rfl
          · intro href
            exact hnh (Finset.mem_union_left _
              ((mem_seen_iff H ℓ₂ _).mpr ⟨e, h₂, refs_subset_entryDigests H e href⟩))
          · intro href; exact hnh (Finset.mem_union_right _ href)

private theorem commitTreeBody_clean_fresh {H : DigestHash O Digest} (T : TreeSpec H Val)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ)) :
    EveryLeaf (commitTreeBody T d W) ℓ (fun ℓ_b k_top => Clean H ℓ_b → k_top ∉ Log.keysOf ℓ_b) := by
  cases d with
  | zero => intro _; exact Finset.disjoint_left.mp hdisj (by simp [leafKeys])
  | succ d =>
      unfold commitTreeBody
      refine EveryLeaf.bind (commitTree_everyLeaf_shape T hsep d (fun p => W (.cons false p)) ℓ)
        fun ℓ₁ resL ⟨sufL, hℓ₁, hEL, _, _, _⟩ => ?_
      have hdisjR : Disjoint (leafKeys T (fun p => W (.cons true p))) (Log.keysOf ℓ₁) := by
        rw [hℓ₁]; exact disjoint_leafKeys_of_treeSuffix T hsep hinj hdisj hEL
      refine EveryLeaf.bind (commitTree_clean_no_ref_root T hsep d (inj_right hinj) hdisjR)
        fun ℓ₂ resR hnoRefR hcl hmem => ?_
      simp only [Log.keysOf, List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨⟨idx, inp, out⟩, he, hkey⟩
      simp only [Log.entryKey, Sigma.mk.inj_iff] at hkey
      rcases hkey with ⟨rfl, hinp⟩; cases eq_of_heq hinp
      exact hnoRefR hcl _ he (T.node_refs resL.1 resR.1).2

theorem commitTree_clean_root_prob_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ)) (h₀ : Digest) :
    evalProb (commitTree T d W) ℓ (fun ℓ' r => Clean H ℓ' ∧ r.1 = h₀) ≤ H.pMax := by
  have hrew : evalProb (commitTree T d W) ℓ (fun ℓ' r => Clean H ℓ' ∧ r.1 = h₀) =
      evalMean (commitTreeRoot T d W) ℓ (fun ℓ' h => if Clean H ℓ' ∧ h = h₀ then (1 : ℝ) else 0) := by
    rw [← evalMean_commitTree_root]
    exact evalMean.congr _ _ fun _ _ => by congr
  rw [hrew, evalMean_commitTreeRoot_eq_body]
  calc
    _ ≤ evalMean (commitTreeBody T d W) ℓ (fun _ _ => H.pMax) := by
        refine EveryLeaf.evalMean_mono
          (EveryLeaf.and (commitTreeBody_everyLeaf_isHash T d W ℓ)
            (commitTreeBody_clean_fresh T hsep d hinj hdisj)) fun ℓ_b k_top ⟨hi, hfresh⟩ => ?_
        simp only [hi, ↓reduceDIte]
        by_cases hcl : Clean H ℓ_b
        · have hlook : Log.lookup ℓ_b k_top.1 k_top.2 = none :=
            (Log.lookup_eq_none_iff_not_mem_keys ℓ_b _ _).mpr (hfresh hcl)
          unfold PAlgo.call; simp only [evalMean, hlook]
          calc
            (O.dist k_top.1 k_top.2).mean (fun y =>
                if Clean H (Log.snoc ℓ_b k_top.1 k_top.2 y) ∧ H.outDigest k_top.1 hi y = h₀
                then (1 : ℝ) else 0)
              ≤ (O.dist k_top.1 k_top.2).mean (fun y =>
                  if H.outDigest k_top.1 hi y = h₀ then (1 : ℝ) else 0) :=
                (O.dist k_top.1 k_top.2).mean_mono fun y _ => by
                  by_cases h1 : H.outDigest k_top.1 hi y = h₀ <;>
                    by_cases h2 : Clean H (Log.snoc ℓ_b k_top.1 k_top.2 y) <;> simp [h1, h2]
            _ = digestDraw.prob (fun h => h = h₀) := by
                unfold Draw.prob
                exact huni.out_law k_top.1 hi k_top.2 (fun h => if h = h₀ then (1 : ℝ) else 0)
            _ ≤ H.pMax := huni.prob_eq_le k_top.1 hi k_top.2 h₀
        · unfold PAlgo.call; simp only [evalMean]
          cases Log.lookup ℓ_b k_top.1 k_top.2 with
          | some _ => simp [hcl, H.pMax_nonneg]
          | none =>
              have h0 : (O.dist k_top.1 k_top.2).mean (fun y =>
                  if Clean H (Log.snoc ℓ_b k_top.1 k_top.2 y) ∧ H.outDigest k_top.1 hi y = h₀
                  then (1 : ℝ) else 0) = 0 := by
                refine ((O.dist k_top.1 k_top.2).mean_congr fun y _ => ?_).trans
                  ((O.dist k_top.1 k_top.2).mean_const 0)
                have hn : ¬ Clean H (Log.snoc ℓ_b k_top.1 k_top.2 y) := fun h =>
                  hcl ((clean_snoc H ℓ_b k_top.1 k_top.2 y).mp h).1
                simp [hn]
              rw [h0]; exact H.pMax_nonneg
    _ = H.pMax := evalMean.const _ _ _

private theorem commitTree_clean_top_match_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ))
    (hL : Digest) (k : Oracles.Key O) :
    evalProb (commitTree T d W) ℓ
      (fun ℓ' resR => Clean H ℓ' ∧ k = ⟨T.nodeIdx, T.encodeNode (hL, resR.1)⟩) ≤
      if IsNodeKey T k then H.pMax else 0 := by
  by_cases hknode : IsNodeKey T k
  · simp only [hknode, ↓reduceIte]
    rcases hknode with ⟨hL₀, hR₀, hk_eq⟩
    refine (evalMean.mono _ _ fun ℓ' resR => ?_).trans
      (commitTree_clean_root_prob_le T huni hsep d hinj hdisj hR₀)
    by_cases h1 : Clean H ℓ' ∧ k = ⟨T.nodeIdx, T.encodeNode (hL, resR.1)⟩
    · have heq : resR.1 = hR₀ :=
        (Prod.mk.inj (T.encodeNode_inj (eq_of_heq (Sigma.mk.inj_iff.mp (hk_eq.symm.trans h1.2)).2))).2.symm
      simp [h1, heq]
    · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [hknode, ↓reduceIte]
    refine (evalMean.congr _ _ fun ℓ' resR => ?_).trans_le (evalMean.const _ _ 0).le
    have hne : k ≠ ⟨T.nodeIdx, T.encodeNode (hL, resR.1)⟩ := fun h => hknode ⟨hL, resR.1, h⟩
    simp [hne]

private theorem commitTree_LR_nonleaf_hit_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath (d + 1) → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ))
    {k : Oracles.Key O} (hk : k ∉ leafKeys T W)
    (ih : ∀ (W' : BitPath d → Val), Function.Injective W' →
      ∀ (ℓ' : Log O), Disjoint (leafKeys T W') (Log.keysOf ℓ') → k ∉ leafKeys T W' →
      evalProb (commitTree T d W') ℓ' (fun ℓ'' _ => Clean H ℓ'' ∧ k ∈ Log.keysOf ℓ'' \ Log.keysOf ℓ') ≤
        if IsNodeKey T k then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0) :
    evalProb (commitTree T d (fun p => W (.cons false p))) ℓ
      (fun ℓ₁ _ => Clean H ℓ₁ ∧ k ∈ Log.keysOf ℓ₁ \ Log.keysOf ℓ) +
    evalMean (commitTree T d (fun p => W (.cons false p))) ℓ (fun ℓ₁ resL =>
      evalProb (commitTree T d (fun p => W (.cons true p))) ℓ₁
        (fun ℓ₂ _ => Clean H ℓ₂ ∧ k ∈ Log.keysOf ℓ₂ \ Log.keysOf ℓ₁) +
      evalProb (commitTree T d (fun p => W (.cons true p))) ℓ₁
        (fun ℓ₂ resR => Clean H ℓ₂ ∧ k = ⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩)) ≤
    if IsNodeKey T k then ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * H.pMax else 0 := by
  have hkL : k ∉ leafKeys T (fun p => W (.cons false p)) := fun h => hk (leafKeys_sub_left T W h)
  have hkR : k ∉ leafKeys T (fun p => W (.cons true p)) := fun h => hk (leafKeys_sub_right T W h)
  have hdisjL := Finset.disjoint_of_subset_left (leafKeys_sub_left T W) hdisj
  have hL_bound := ih _ (inj_left hinj) ℓ hdisjL hkL
  have hR_bound : evalMean (commitTree T d (fun p => W (.cons false p))) ℓ (fun ℓ₁ resL =>
        evalProb (commitTree T d (fun p => W (.cons true p))) ℓ₁
          (fun ℓ₂ _ => Clean H ℓ₂ ∧ k ∈ Log.keysOf ℓ₂ \ Log.keysOf ℓ₁) +
        evalProb (commitTree T d (fun p => W (.cons true p))) ℓ₁
          (fun ℓ₂ resR => Clean H ℓ₂ ∧ k = ⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩)) ≤
      (if IsNodeKey T k then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0) +
      (if IsNodeKey T k then H.pMax else 0) := by
    refine (EveryLeaf.evalMean_mono (commitTree_everyLeaf_shape T hsep d (fun p => W (.cons false p)) ℓ)
      fun ℓ₁ resL ⟨sufL, hℓ₁, hEL, _, _, _⟩ => ?_).trans (evalMean.const _ _ _).le
    have hdisjR : Disjoint (leafKeys T (fun p => W (.cons true p))) (Log.keysOf ℓ₁) := by
      rw [hℓ₁]; exact disjoint_leafKeys_of_treeSuffix T hsep hinj hdisj hEL
    linarith [ih _ (inj_right hinj) ℓ₁ hdisjR hkR,
      commitTree_clean_top_match_le T huni hsep d (inj_right hinj) hdisjR resL.1 k]
  by_cases hknode : IsNodeKey T k
  · simp only [hknode, ↓reduceIte] at hL_bound hR_bound ⊢
    have hcast : ((2 ^ (d + 1) - 1 : ℕ) : ℝ) =
        ((2 ^ d - 1 : ℕ) : ℝ) + ((2 ^ d - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (two_pow_sub_one_add d).symm
    rw [hcast]; linarith
  · simp only [hknode, ↓reduceIte] at hL_bound hR_bound ⊢; linarith

private theorem clean_sdiff_split {H : DigestHash O Digest} {ℓ ℓ₁ sufR : Log O}
    {k k_top : Oracles.Key O} (hcl : Clean H (ℓ₁ ++ sufR))
    (hmem : k ∈ insert k_top (Log.keysOf (ℓ₁ ++ sufR))) (hnot : k ∉ Log.keysOf ℓ) :
    (Clean H ℓ₁ ∧ k ∈ Log.keysOf ℓ₁ \ Log.keysOf ℓ) ∨
    (Clean H (ℓ₁ ++ sufR) ∧ k ∈ Log.keysOf (ℓ₁ ++ sufR) \ Log.keysOf ℓ₁) ∨
    (Clean H (ℓ₁ ++ sufR) ∧ k = k_top) := by
  have hcl₁ : Clean H ℓ₁ := ((cleanFrom_append H [] ℓ₁ sufR).mp (by simpa [Clean] using hcl)).1
  rcases Finset.mem_insert.mp hmem with htop | h2
  · exact Or.inr (Or.inr ⟨hcl, htop⟩)
  · by_cases h1 : k ∈ Log.keysOf ℓ₁
    · exact Or.inl ⟨hcl₁, Finset.mem_sdiff.mpr ⟨h1, hnot⟩⟩
    · exact Or.inr (Or.inl ⟨hcl, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩)

private theorem ite_le_of_or3 {P Q₁ Q₂ Q₃ : Prop}
    {dP : Decidable P} {dQ₁ : Decidable Q₁} {dQ₂ : Decidable Q₂} {dQ₃ : Decidable Q₃}
    (h : P → Q₁ ∨ Q₂ ∨ Q₃) :
    (@ite ℝ P dP 1 0) ≤
      (@ite ℝ Q₁ dQ₁ 1 0) + ((@ite ℝ Q₂ dQ₂ 1 0) + (@ite ℝ Q₃ dQ₃ 1 0)) := by
  by_cases hp : P
  · rcases h hp with h1 | h2 | h3 <;>
      by_cases hq1 : Q₁ <;> by_cases hq2 : Q₂ <;> by_cases hq3 : Q₃ <;> simp [*]
  · by_cases hq1 : Q₁ <;> by_cases hq2 : Q₂ <;> by_cases hq3 : Q₃ <;>
      simp only [hp, hq1, hq2, hq3, ↓reduceIte] <;> norm_num

theorem commitTree_clean_nonleaf_hit_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ))
    {k : Oracles.Key O} (hk : k ∉ leafKeys T W) :
    evalProb (commitTree T d W) ℓ
      (fun ℓ' _ => Clean H ℓ' ∧ k ∈ Log.keysOf ℓ' \ Log.keysOf ℓ) ≤
      if IsNodeKey T k then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0 := by
  induction d generalizing ℓ with
  | zero =>
      simp only [pow_zero, Nat.sub_self, Nat.cast_zero, zero_mul, ite_self]
      refine (EveryLeaf.evalMean_mono (commitTree_everyLeaf_shape T hsep 0 W ℓ)
        (g := fun _ _ => 0) fun ℓ' _ ⟨suf, hℓ', hE, _, _, hN⟩ => ?_).trans (evalMean.const _ _ 0).le
      by_cases hmem : k ∈ Log.keysOf ℓ' \ Log.keysOf ℓ
      · exfalso; rcases Finset.mem_sdiff.mp hmem with ⟨h1, h2⟩
        rw [hℓ', Log.keysOf_append, Finset.mem_union] at h1
        rcases h1 with hℓm | hsuf
        · exact h2 hℓm
        · simp only [Log.keysOf, List.mem_toFinset, List.mem_map] at hsuf
          rcases hsuf with ⟨e, he, rfl⟩
          rcases hE e he with hl | hn
          · exact hk hl
          · have : 0 < nodeEntryCount T suf :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨he, decide_eq_true hn⟩)
            omega
      · simp [hmem]
  | succ d ih =>
      refine le_trans ?_ (commitTree_LR_nonleaf_hit_le T huni hsep d hinj hdisj hk fun _ hinj' _ hdisj' hk' => ih hinj' hdisj' hk')
      conv_lhs => unfold commitTree
      rw [evalProb_bind]; unfold evalProb; dsimp only; rw [← evalMean.add]
      refine evalMean.mono _ ℓ fun ℓ₁ resL => ?_
      rw [evalMean.bind_eq, ← evalMean.add,
        ← evalMean.const (commitTree T d (fun p => W (.cons true p))) ℓ₁
          (@ite ℝ (Clean H ℓ₁ ∧ k ∈ Log.keysOf ℓ₁ \ Log.keysOf ℓ) (Classical.propDecidable _) 1 0),
        ← evalMean.add]
      refine evalMean.mono_suffix _ ℓ₁ fun sufR resR => ?_
      unfold PAlgo.call; simp only [Bind.bind, PAlgo.bind, evalMean, evalMean.pure_eq]
      cases Log.lookup (ℓ₁ ++ sufR) T.nodeIdx (T.encodeNode (resL.1, resR.1)) with
      | some _ =>
          dsimp only
          exact ite_le_of_or3 fun hc => clean_sdiff_split
            (k_top := ⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩) hc.1
            (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hc.2).1) (Finset.mem_sdiff.mp hc.2).2
      | none =>
          dsimp only
          refine ((O.dist _ _).mean_mono fun y _ => ?_).trans ((O.dist _ _).mean_const _).le
          exact ite_le_of_or3 fun hc => clean_sdiff_split ((clean_snoc H _ _ _ y).mp hc.1).1
            (by have hm := (Finset.mem_sdiff.mp hc.2).1; rwa [Log.keysOf_snoc] at hm)
            (Finset.mem_sdiff.mp hc.2).2

private theorem commitTreeBody_clean_key_hit_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W) (k : Oracles.Key O) :
    evalProb (commitTreeBody T d W) [] (fun ℓ_b k_top => Clean H ℓ_b ∧ k ∈ insert k_top (Log.keysOf ℓ_b)) ≤
      (if k ∈ leafKeys T W then (1 : ℝ) else 0) +
      (if IsNodeKey T k then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0) := by
  by_cases hleaf : k ∈ leafKeys T W
  · simp only [hleaf, ↓reduceIte]
    have hnn : 0 ≤ if IsNodeKey T k then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0 := by
      split_ifs; exact mul_nonneg (Nat.cast_nonneg _) H.pMax_nonneg; exact le_rfl
    linarith [evalProb_le_one (commitTreeBody T d W) [] (fun ℓ_b k_top => Clean H ℓ_b ∧ k ∈ insert k_top (Log.keysOf ℓ_b))]
  · simp only [hleaf, ↓reduceIte, zero_add]
    cases d with
    | zero =>
        simp only [commitTreeBody, evalProb, evalMean.pure_eq, pow_zero, Nat.sub_self, Nat.cast_zero,
          zero_mul, ite_self]
        have hne : k ≠ ⟨T.leafIdx, T.encodeLeaf (W .nil)⟩ := fun h => hleaf (by simp [leafKeys, h])
        simp [Log.keysOf, hne]
    | succ d =>
        have hdisj0 : Disjoint (leafKeys T W) (Log.keysOf ([] : Log O)) := by simp [Log.keysOf]
        refine le_trans ?_ (commitTree_LR_nonleaf_hit_le T huni hsep d hinj hdisj0 hleaf
          fun _ hinj' _ hdisj' hk' => commitTree_clean_nonleaf_hit_le T huni hsep d hinj' hdisj' hk')
        unfold commitTreeBody; rw [evalProb_bind]; unfold evalProb; dsimp only; rw [← evalMean.add]
        refine evalMean.mono _ [] fun ℓ₁ resL => ?_
        rw [evalMean.bind_eq, ← evalMean.add,
          ← evalMean.const (commitTree T d (fun p => W (.cons true p))) ℓ₁
            (@ite ℝ (Clean H ℓ₁ ∧ k ∈ Log.keysOf ℓ₁ \ Log.keysOf ([] : Log O)) (Classical.propDecidable _) 1 0),
          ← evalMean.add]
        refine evalMean.mono_suffix _ ℓ₁ fun sufR resR => ?_
        simp only [evalMean.pure_eq]
        exact ite_le_of_or3 fun hc => clean_sdiff_split hc.1 hc.2 (by simp [Log.keysOf])

/-! ## 4. Frontier Decomposition as Plain `Draw`s (`frontiersDraw`, `frontiersBodyDraw`, `simFrontiersDraw`) -/

inductive DigestTree (Digest : Type) : ℕ → Type where
  | leaf (h : Digest) : DigestTree Digest 0
  | node {d : ℕ} (h : Digest) (L R : DigestTree Digest d) : DigestTree Digest (d + 1)

def DigestTree.default (h₀ : Digest) : (d : ℕ) → DigestTree Digest d
  | 0 => .leaf h₀
  | d + 1 => .node h₀ (DigestTree.default h₀ d) (DigestTree.default h₀ d)

def openSkeleton {H : DigestHash O Digest} (T : TreeSpec H Val) :
    (d : ℕ) → (S : BitPath d → Prop) → (BitPath d → Val) → DigestTree Digest d →
    PAlgo O (Digest × (BitPath d → Option (MerkleProof Digest d)))
  | 0, S, W, .leaf h =>
      if S .nil then do
        let y ← PAlgo.call T.leafIdx (T.encodeLeaf (W .nil))
        pure (H.outDigest T.leafIdx T.leafIdx_hash y, fun | .nil => some .nil)
      else pure (h, fun | .nil => none)
  | d + 1, S, W, .node h tL tR =>
      if ∃ p, S p then do
        let resL ← openSkeleton T d (fun p => S (.cons false p)) (fun p => W (.cons false p)) tL
        let resR ← openSkeleton T d (fun p => S (.cons true p)) (fun p => W (.cons true p)) tR
        let y ← PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))
        pure (H.outDigest T.nodeIdx T.nodeIdx_hash y, fun
          | .cons false p => (resL.2 p).map (.cons resR.1)
          | .cons true p => (resR.2 p).map (.cons resL.1))
      else pure (h, fun _ => none)

def frontiersDraw {H : DigestHash O Digest} (T : TreeSpec H Val) (h₀ : Digest) :
    (d : ℕ) → (S : BitPath d → Prop) → (BitPath d → Val) →
    Draw (Bool × Log O × DigestTree Digest d)
  | 0, S, W =>
      if S .nil then Draw.pure (true, [], .leaf h₀)
      else
        (evalDraw (PAlgo.call T.leafIdx (T.encodeLeaf (W .nil))) []).map fun x =>
          (true, x.1, .leaf (H.outDigest T.leafIdx T.leafIdx_hash x.2))
  | d + 1, S, W =>
      if ∃ p, S p then
        (frontiersDraw T h₀ d (fun p => S (.cons false p)) (fun p => W (.cons false p))).bind fun xL =>
          (frontiersDraw T h₀ d (fun p => S (.cons true p)) (fun p => W (.cons true p))).map fun xR =>
            (xL.1 && xR.1, xL.2.1 ++ xR.2.1, .node h₀ xL.2.2 xR.2.2)
      else
        (evalDraw (commitTreeBody T (d + 1) W) []).bind fun b =>
          if hi : H.IsHash b.2.1 then
            (evalDraw (PAlgo.call b.2.1 b.2.2) b.1).map fun z =>
              (decide (Clean H b.1), z.1,
                .node (H.outDigest b.2.1 hi z.2) (DigestTree.default h₀ d) (DigestTree.default h₀ d))
          else Draw.pure (false, b.1, DigestTree.default h₀ (d + 1))

def frontiersBodyDraw {H : DigestHash O Digest} (T : TreeSpec H Val) :
    (d : ℕ) → (S : BitPath d → Prop) → (BitPath d → Val) →
    Draw (Bool × Finset (Oracles.Key O))
  | 0, S, W =>
      if S .nil then Draw.pure (true, ∅)
      else Draw.pure (true, {⟨T.leafIdx, T.encodeLeaf (W .nil)⟩})
  | d + 1, S, W =>
      if ∃ p, S p then
        (frontiersBodyDraw T d (fun p => S (.cons false p)) (fun p => W (.cons false p))).bind fun xL =>
          (frontiersBodyDraw T d (fun p => S (.cons true p)) (fun p => W (.cons true p))).map fun xR =>
            (xL.1 && xR.1, xL.2 ∪ xR.2)
      else
        (evalDraw (commitTreeBody T (d + 1) W) []).map fun b =>
          (decide (Clean H b.1), insert b.2 (Log.keysOf b.1))

def simFrontiersDraw (digestDraw : Draw Digest) (h₀ : Digest) :
    (d : ℕ) → (S : BitPath d → Prop) → Draw (DigestTree Digest d)
  | 0, S =>
      if S .nil then Draw.pure (.leaf h₀)
      else digestDraw.map .leaf
  | d + 1, S =>
      if ∃ p, S p then
        (simFrontiersDraw digestDraw h₀ d (fun p => S (.cons false p))).bind fun tL =>
          (simFrontiersDraw digestDraw h₀ d (fun p => S (.cons true p))).map fun tR =>
            .node h₀ tL tR
      else digestDraw.map fun h => .node h (DigestTree.default h₀ d) (DigestTree.default h₀ d)

private theorem simFrontiersDraw_openSkeleton_eq {H : DigestHash O Digest} (T : TreeSpec H Val)
    (digestDraw : Draw Digest) (h₀ : Digest) (d : ℕ) (S : BitPath d → Prop)
    (W : BitPath d → Val) (ℓ : Log O)
    (f : Log O → Digest × (BitPath d → Option (MerkleProof Digest d)) → ℝ) :
    (simFrontiersDraw digestDraw h₀ d S).mean (fun t => evalMean (openSkeleton T d S W t) ℓ f) =
      evalMean (simCommitTree T digestDraw d S W) ℓ f := by
  induction d generalizing ℓ with
  | zero =>
      unfold simFrontiersDraw simCommitTree
      by_cases hS : S .nil <;> simp [hS, openSkeleton, PAlgo.draw, evalMean]
  | succ d ih =>
      unfold simFrontiersDraw simCommitTree
      by_cases hS : ∃ p, S p
      · simp only [hS, ↓reduceIte, Draw.mean_bind, Draw.mean_map, openSkeleton, evalMean.bind_eq,
          evalMean.pure_eq]
        have hinner : ∀ tL,
            (simFrontiersDraw digestDraw h₀ d (fun p => S (.cons true p))).mean (fun tR =>
              evalMean (openSkeleton T d (fun p => S (.cons false p)) (fun p => W (.cons false p)) tL) ℓ
                (fun ℓ₁ resL =>
                  evalMean (openSkeleton T d (fun p => S (.cons true p)) (fun p => W (.cons true p)) tR) ℓ₁
                    (fun ℓ₂ resR =>
                      evalMean (PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))) ℓ₂ (fun ℓ₃ y =>
                        f ℓ₃ (H.outDigest T.nodeIdx T.nodeIdx_hash y, fun (p : BitPath (d + 1)) =>
                          match p with
                          | .cons false q => (resL.2 q).map (.cons resR.1)
                          | .cons true q => (resR.2 q).map (.cons resL.1)))))) =
            evalMean (openSkeleton T d (fun p => S (.cons false p)) (fun p => W (.cons false p)) tL) ℓ
              (fun ℓ₁ resL =>
                evalMean (simCommitTree T digestDraw d (fun p => S (.cons true p)) (fun p => W (.cons true p))) ℓ₁
                  (fun ℓ₂ resR =>
                    evalMean (PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))) ℓ₂ (fun ℓ₃ y =>
                      f ℓ₃ (H.outDigest T.nodeIdx T.nodeIdx_hash y, fun (p : BitPath (d + 1)) =>
                        match p with
                        | .cons false q => (resL.2 q).map (.cons resR.1)
                        | .cons true q => (resR.2 q).map (.cons resL.1))))) := fun tL => by
          rw [draw_mean_evalMean_comm]
          exact evalMean.congr _ ℓ fun ℓ₁ resL => ih _ _ ℓ₁ _
        simp_rw [hinner]
        exact ih _ _ ℓ _
      · simp [hS, openSkeleton, PAlgo.draw, evalMean]

private theorem frontiersDraw_eq_body_sim {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (h₀ : Digest) (d : ℕ) (S : BitPath d → Prop) {W : BitPath d → Val} (hinj : Function.Injective W)
    (φ : Finset (Oracles.Key O) → DigestTree Digest d → ℝ) :
    (frontiersDraw T h₀ d S W).mean (fun x => if x.1 then φ (Log.keysOf x.2.1) x.2.2 else 0) =
      (frontiersBodyDraw T d S W).mean (fun y =>
        if y.1 then (simFrontiersDraw digestDraw h₀ d S).mean (fun t => φ y.2 t) else 0) := by
  induction d with
  | zero =>
      unfold frontiersDraw frontiersBodyDraw simFrontiersDraw
      by_cases hS : S .nil
      · simp [hS, Log.keysOf]
      · simp only [hS, ↓reduceIte, Draw.mean_map, Draw.mean_pure, evalDraw_mean, PAlgo.call,
          evalMean, Log.lookup]
        have hkeys : ∀ y, Log.keysOf (Log.snoc ([] : Log O) T.leafIdx (T.encodeLeaf (W .nil)) y) =
            {⟨T.leafIdx, T.encodeLeaf (W .nil)⟩} := fun y => by
          rw [Log.keysOf_snoc]; simp [Log.keysOf]
        simp_rw [hkeys]
        exact huni.out_law T.leafIdx T.leafIdx_hash (T.encodeLeaf (W .nil)) (fun h => φ _ (.leaf h))
  | succ d ih =>
      unfold frontiersDraw frontiersBodyDraw simFrontiersDraw
      by_cases hS : ∃ p, S p
      · simp only [hS, ↓reduceIte, Draw.mean_bind, Draw.mean_map]
        have hR : ∀ xL : Bool × Log O × DigestTree Digest d,
            (frontiersDraw T h₀ d (fun p => S (.cons true p)) (fun p => W (.cons true p))).mean (fun xR =>
              if (xL.1 && xR.1) then φ (Log.keysOf (xL.2.1 ++ xR.2.1)) (.node h₀ xL.2.2 xR.2.2) else 0) =
            if xL.1 then
              (frontiersBodyDraw T d (fun p => S (.cons true p)) (fun p => W (.cons true p))).mean (fun yR =>
                if yR.1 then (simFrontiersDraw digestDraw h₀ d (fun p => S (.cons true p))).mean (fun tR =>
                  φ (Log.keysOf xL.2.1 ∪ yR.2) (.node h₀ xL.2.2 tR)) else 0)
            else 0 := fun xL => by
          cases h1 : xL.1
          · simp
          · simp only [Bool.true_and, ↓reduceIte, Log.keysOf_append]
            exact ih (fun p => S (.cons true p)) (inj_right hinj) (fun BR tR => φ (Log.keysOf xL.2.1 ∪ BR) (.node h₀ xL.2.2 tR))
        simp_rw [hR]
        rw [ih (fun p => S (.cons false p)) (inj_left hinj)
          (fun BL tL => (frontiersBodyDraw T d (fun p => S (.cons true p)) (fun p => W (.cons true p))).mean (fun yR =>
            if yR.1 then (simFrontiersDraw digestDraw h₀ d (fun p => S (.cons true p))).mean (fun tR =>
              φ (BL ∪ yR.2) (.node h₀ tL tR)) else 0))]
        refine (frontiersBodyDraw T d _ _).mean_congr fun yL _ => ?_
        cases h1 : yL.1
        · simp
        · simp only [Bool.true_and, ↓reduceIte]
          rw [Draw.mean_comm]
          refine (frontiersBodyDraw T d _ _).mean_congr fun yR _ => ?_
          cases h2 : yR.1 <;> simp
      · simp only [hS, ↓reduceIte, Draw.mean_bind, Draw.mean_map, evalDraw_mean]
        have hdisj0 : Disjoint (leafKeys T W) (Log.keysOf ([] : Log O)) := by simp [Log.keysOf]
        refine evalMean_congr_everyLeaf
          (EveryLeaf.and (commitTreeBody_everyLeaf_isHash T (d + 1) W [])
            (commitTreeBody_clean_fresh T hsep (d + 1) hinj hdisj0))
          fun ℓ_b k_top ⟨hi, hfresh⟩ => ?_
        simp only [hi, ↓reduceDIte, Draw.mean_map, evalDraw_mean]
        by_cases hcl : Clean H ℓ_b
        · have hlook : Log.lookup ℓ_b k_top.1 k_top.2 = none :=
            (Log.lookup_eq_none_iff_not_mem_keys ℓ_b _ _).mpr (hfresh hcl)
          simp only [hcl, decide_true, ↓reduceIte, PAlgo.call, evalMean, hlook]
          have hkeys : ∀ y, Log.keysOf (Log.snoc ℓ_b k_top.1 k_top.2 y) = insert k_top (Log.keysOf ℓ_b) :=
            fun y => Log.keysOf_snoc ℓ_b k_top.1 k_top.2 y
          simp_rw [hkeys]
          exact huni.out_law k_top.1 hi k_top.2
            (fun h => φ (insert k_top (Log.keysOf ℓ_b)) (.node h (DigestTree.default h₀ d) (DigestTree.default h₀ d)))
        · simp only [hcl, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact evalMean.const _ ℓ_b 0

private theorem frontiersBodyDraw_not_ok_le {H : DigestHash O Digest} (T : TreeSpec H Val)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) (S : BitPath d → Prop) (W : BitPath d → Val) :
    (frontiersBodyDraw T d S W).mean (fun y => if y.1 then 0 else 1) ≤ treeCleanErr H hMax d := by
  induction d with
  | zero =>
      unfold frontiersBodyDraw; by_cases hS : S .nil <;> simp [hS, treeCleanErr_nonneg]
  | succ d ih =>
      unfold frontiersBodyDraw
      by_cases hS : ∃ p, S p
      · simp only [hS, ↓reduceIte, Draw.mean_bind, Draw.mean_map]
        have hsub : (frontiersBodyDraw T d (fun p => S (.cons false p)) (fun p => W (.cons false p))).mean
              (fun yL => (frontiersBodyDraw T d (fun p => S (.cons true p)) (fun p => W (.cons true p))).mean
                (fun yR => if (yL.1 && yR.1) then (0 : ℝ) else 1)) ≤
            (frontiersBodyDraw T d (fun p => S (.cons false p)) (fun p => W (.cons false p))).mean
              (fun yL => (if yL.1 then 0 else 1) +
                (frontiersBodyDraw T d (fun p => S (.cons true p)) (fun p => W (.cons true p))).mean
                  (fun yR => if yR.1 then 0 else 1)) := by
          refine (frontiersBodyDraw T d _ _).mean_mono fun yL _ => ?_
          rw [← (frontiersBodyDraw T d _ _).mean_const (if yL.1 then (0 : ℝ) else 1), ← Draw.mean_add]
          refine (frontiersBodyDraw T d _ _).mean_mono fun yR _ => ?_
          cases yL.1 <;> cases yR.1 <;> norm_num
        rw [Draw.mean_add, Draw.mean_const] at hsub
        have hL := ih (fun p => S (.cons false p)) (fun p => W (.cons false p))
        have hR := ih (fun p => S (.cons true p)) (fun p => W (.cons true p))
        linarith [treeCleanErr_double_le H hMax d]
      · simp only [hS, ↓reduceIte, Draw.mean_map, evalDraw_mean]
        have heq : evalMean (commitTreeBody T (d + 1) W) []
            (fun ℓ_b _ => if decide (Clean H ℓ_b) then (0 : ℝ) else 1) =
            evalProb (commitTreeBody T (d + 1) W) [] (fun ℓ_b _ => ¬ Clean H ℓ_b) :=
          evalMean.congr _ [] fun ℓ_b _ => by by_cases h : Clean H ℓ_b <;> simp [h]
        rw [heq]; exact commitTreeBody_not_clean_le T hHash hsep (d + 1) W

private theorem frontiersDraw_not_ok_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (h₀ : Digest) (d : ℕ) (S : BitPath d → Prop) {W : BitPath d → Val} (hinj : Function.Injective W) :
    (frontiersDraw T h₀ d S W).mean (fun x => if x.1 then 0 else 1) ≤ treeCleanErr H hMax d := by
  have h1 := frontiersDraw_eq_body_sim T huni hsep h₀ d S hinj (fun _ _ => (1 : ℝ))
  simp only [Draw.mean_const] at h1
  have hconv : (frontiersDraw T h₀ d S W).mean (fun x => if x.1 then (0 : ℝ) else 1) =
      1 - (frontiersDraw T h₀ d S W).mean (fun x => if x.1 then 1 else 0) := by
    rw [← (frontiersDraw T h₀ d S W).mean_const 1, ← Draw.mean_sub]
    exact (frontiersDraw T h₀ d S W).mean_congr fun x _ => by cases x.1 <;> norm_num
  have hconvB : (frontiersBodyDraw T d S W).mean (fun y => if y.1 then (0 : ℝ) else 1) =
      1 - (frontiersBodyDraw T d S W).mean (fun y => if y.1 then 1 else 0) := by
    rw [← (frontiersBodyDraw T d S W).mean_const 1, ← Draw.mean_sub]
    exact (frontiersBodyDraw T d S W).mean_congr fun y _ => by cases y.1 <;> norm_num
  rw [hconv, h1, ← hconvB]
  exact frontiersBodyDraw_not_ok_le T hHash hsep d S W

private theorem frontiersBodyDraw_key_hit_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) (S : BitPath d → Prop) {W : BitPath d → Val} (hinj : Function.Injective W)
    (k : Oracles.Key O) :
    (frontiersBodyDraw T d S W).mean (fun y => if y.1 ∧ k ∈ y.2 then (1 : ℝ) else 0) ≤
      (if k ∈ unopenedLeafKeys T S W then 1 else 0) +
      (if IsNodeKey T k then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0) := by
  induction d with
  | zero =>
      unfold frontiersBodyDraw
      by_cases hS : S .nil
      · simp [hS]; split_ifs <;> norm_num
      · simp only [hS, ↓reduceIte, Draw.mean_pure, true_and, Finset.mem_singleton, pow_zero,
          Nat.sub_self, Nat.cast_zero, zero_mul, ite_self, add_zero]
        have hmem_iff : k ∈ unopenedLeafKeys T S W ↔ k = ⟨T.leafIdx, T.encodeLeaf (W .nil)⟩ := by
          simp only [unopenedLeafKeys, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨p, _, hp⟩; cases p; exact hp.symm
          · rintro rfl; exact ⟨.nil, hS, rfl⟩
        simp only [hmem_iff]
        exact le_rfl
  | succ d ih =>
      unfold frontiersBodyDraw
      by_cases hS : ∃ p, S p
      · simp only [hS, ↓reduceIte, Draw.mean_bind, Draw.mean_map]
        have hsub : (frontiersBodyDraw T d (fun p => S (.cons false p)) (fun p => W (.cons false p))).mean
              (fun yL => (frontiersBodyDraw T d (fun p => S (.cons true p)) (fun p => W (.cons true p))).mean
                (fun yR => if (yL.1 && yR.1) = true ∧ k ∈ yL.2 ∪ yR.2 then (1 : ℝ) else 0)) ≤
            (frontiersBodyDraw T d (fun p => S (.cons false p)) (fun p => W (.cons false p))).mean
              (fun yL => (if yL.1 = true ∧ k ∈ yL.2 then (1 : ℝ) else 0) +
                (frontiersBodyDraw T d (fun p => S (.cons true p)) (fun p => W (.cons true p))).mean
                  (fun yR => if yR.1 = true ∧ k ∈ yR.2 then (1 : ℝ) else 0)) := by
          refine (frontiersBodyDraw T d _ _).mean_mono fun yL _ => ?_
          rw [← (frontiersBodyDraw T d _ _).mean_const (if yL.1 = true ∧ k ∈ yL.2 then (1 : ℝ) else 0),
              ← Draw.mean_add]
          refine (frontiersBodyDraw T d _ _).mean_mono fun yR _ => ?_
          cases yL.1 <;> cases yR.1 <;> by_cases hL : k ∈ yL.2 <;> by_cases hR : k ∈ yR.2 <;> simp [hL, hR]
        rw [Draw.mean_add, Draw.mean_const] at hsub
        have hL := ih (fun p => S (.cons false p)) (inj_left hinj)
        have hR := ih (fun p => S (.cons true p)) (inj_right hinj)
        have hdisj_unop := unopenedLeafKeys_disjoint_LR T S hinj
        have hleaf_sum :
            (if k ∈ unopenedLeafKeys T (fun p => S (.cons false p)) (fun p => W (.cons false p)) then (1 : ℝ) else 0) +
            (if k ∈ unopenedLeafKeys T (fun p => S (.cons true p)) (fun p => W (.cons true p)) then (1 : ℝ) else 0) =
            (if k ∈ unopenedLeafKeys T S W then 1 else 0) := by
          rw [unopenedLeafKeys_union]
          by_cases h1 : k ∈ unopenedLeafKeys T (fun p => S (.cons false p)) (fun p => W (.cons false p))
          · have h2 := Finset.disjoint_left.mp hdisj_unop h1; simp [h1, h2]
          · by_cases h2 : k ∈ unopenedLeafKeys T (fun p => S (.cons true p)) (fun p => W (.cons true p)) <;>
              simp [h1, h2]
        have hnode_le :
            (if IsNodeKey T k then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0) +
            (if IsNodeKey T k then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0) ≤
            (if IsNodeKey T k then ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * H.pMax else 0) := by
          by_cases hknode : IsNodeKey T k
          · simp only [hknode, ↓reduceIte]
            have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
            have hle : (2 ^ d - 1) + (2 ^ d - 1) ≤ 2 ^ (d + 1) - 1 := by
              have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, mul_two]
              omega
            have hcast : ((2 ^ d - 1 : ℕ) : ℝ) + ((2 ^ d - 1 : ℕ) : ℝ) ≤ ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by
              exact_mod_cast hle
            have := mul_le_mul_of_nonneg_right hcast H.pMax_nonneg
            linarith
          · simp [hknode]
        linarith
      · simp only [hS, ↓reduceIte, Draw.mean_map, evalDraw_mean]
        have hall : unopenedLeafKeys T S W = leafKeys T W := by
          ext k'
          simp only [unopenedLeafKeys, leafKeys, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
          · rintro ⟨p, rfl⟩; exact ⟨p, fun hp => hS ⟨p, hp⟩, rfl⟩
        rw [hall]
        have heq : evalMean (commitTreeBody T (d + 1) W) []
            (fun ℓ_b k_top => if decide (Clean H ℓ_b) = true ∧ k ∈ insert k_top (Log.keysOf ℓ_b) then (1 : ℝ) else 0) =
            evalProb (commitTreeBody T (d + 1) W) []
              (fun ℓ_b k_top => Clean H ℓ_b ∧ k ∈ insert k_top (Log.keysOf ℓ_b)) :=
          evalMean.congr _ [] fun ℓ_b k_top => by
            by_cases h1 : Clean H ℓ_b <;> by_cases h2 : k ∈ insert k_top (Log.keysOf ℓ_b) <;> simp [h1, h2]
        rw [heq]
        exact commitTreeBody_clean_key_hit_le T huni hsep (d + 1) hinj k

private theorem frontiersBodyDraw_hitCount_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) (S : BitPath d → Prop) {W : BitPath d → Val} (hinj : Function.Injective W)
    (suf : Log O) :
    (frontiersBodyDraw T d S W).mean (fun y => if y.1 then hitCount y.2 suf else 0) ≤
      hitCount (unopenedLeafKeys T S W) suf +
      (nodeEntryCount T suf : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
  induction suf with
  | nil => simp [hitCount, nodeEntryCount]
  | cons e rest ih =>
      have hsplit : (frontiersBodyDraw T d S W).mean (fun y => if y.1 then hitCount y.2 (e :: rest) else 0) =
          (frontiersBodyDraw T d S W).mean (fun y => if y.1 ∧ Log.entryKey e ∈ y.2 then (1 : ℝ) else 0) +
          (frontiersBodyDraw T d S W).mean (fun y => if y.1 then hitCount y.2 rest else 0) := by
        rw [← Draw.mean_add]
        refine (frontiersBodyDraw T d S W).mean_congr fun y _ => ?_
        cases y.1
        · simp
        · simp only [hitCount, List.map_cons, List.sum_cons, true_and, ↓reduceIte]
      rw [hsplit]
      have hhead := frontiersBodyDraw_key_hit_le T huni hsep d S hinj (Log.entryKey e)
      have hnc : (nodeEntryCount T (e :: rest) : ℝ) =
          (if IsNodeEntry T e then (1 : ℝ) else 0) + (nodeEntryCount T rest : ℝ) := by
        unfold nodeEntryCount; simp only [List.filter_cons]
        by_cases hn : IsNodeEntry T e <;> simp [hn]; ring
      have hhit_cons : hitCount (unopenedLeafKeys T S W) (e :: rest) =
          (if Log.entryKey e ∈ unopenedLeafKeys T S W then (1 : ℝ) else 0) +
          hitCount (unopenedLeafKeys T S W) rest := by simp [hitCount]
      have hnode_eq : (if IsNodeKey T (Log.entryKey e) then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0) =
          (if IsNodeEntry T e then (1 : ℝ) else 0) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
        unfold IsNodeEntry
        by_cases hn : IsNodeKey T (Log.entryKey e) <;> simp [hn]
      rw [hnode_eq] at hhead
      rw [hhit_cons, hnc]
      linarith

private theorem frontiersBodyDraw_hitCount_sub_eq {H : DigestHash O Digest} (T : TreeSpec H Val)
    (d : ℕ) (S : BitPath d → Prop) (W : BitPath d → Val) (ℓ suf : Log O) :
    (frontiersBodyDraw T d S W).mean (fun y => if y.1 then hitCount y.2 (ℓ ++ suf) - hitCount y.2 ℓ else 0) =
      (frontiersBodyDraw T d S W).mean (fun y => if y.1 then hitCount y.2 suf else 0) :=
  (frontiersBodyDraw T d S W).mean_congr fun y _ => by cases y.1 <;> simp [hitCount_append]

private theorem abs_clean_mix_sub_le {c p r ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ ε) (hc : 1 - c ≤ ε) (hc1 : c ≤ 1) :
    |(c * p + r) - p| ≤ ε := by
  rw [abs_le]; constructor <;> nlinarith

/-! ## 5. Hop 1, Hop 2, `merkle_commit_hiding`, and `commitTree_root_in_set_le` -/

private theorem openSkeleton_everyLeaf_shape {H : DigestHash O Digest} (T : TreeSpec H Val)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) (S : BitPath d → Prop) (W : BitPath d → Val) (t : DigestTree Digest d) (ℓ : Log O) :
    EveryLeaf (openSkeleton T d S W t) ℓ (fun ℓ' _ =>
      ∃ suf, ℓ' = ℓ ++ suf ∧
        (∀ e ∈ suf, Log.entryKey e ∈ leafKeys T W ∨ IsNodeEntry T e) ∧
        nodeEntryCount T suf ≤ 2 ^ d - 1) := by
  induction d generalizing ℓ with
  | zero =>
      cases t with
      | leaf h =>
          unfold openSkeleton; by_cases hS : S .nil
          · simp only [hS, ↓reduceIte, PAlgo.call, Bind.bind, PAlgo.bind, EveryLeaf]
            cases Log.lookup ℓ T.leafIdx (T.encodeLeaf (W .nil)) with
            | some _ => exact ⟨[], by simp, (fun _ he => by cases he), by simp [nodeEntryCount]⟩
            | none =>
                intro y _; refine ⟨[Entry.mk T.leafIdx (T.encodeLeaf (W .nil)) y], rfl, ?_, ?_⟩
                · intro e he; simp only [List.mem_singleton] at he; subst he; left; simp [leafKeys, Log.entryKey]
                · have hnot : ¬ IsNodeEntry T (Entry.mk T.leafIdx (T.encodeLeaf (W .nil)) y) := by
                    rintro ⟨hL, hR, heq⟩; exact hsep (W .nil) hL hR heq
                  simp [nodeEntryCount, hnot]
          · simp only [hS, ↓reduceIte]
            exact ⟨[], by simp, (fun _ he => by cases he), by simp [nodeEntryCount]⟩
  | succ d ih =>
      cases t with
      | node h tL tR =>
          unfold openSkeleton; by_cases hS : ∃ p, S p
          · simp only [hS, ↓reduceIte]
            refine EveryLeaf.bind (ih _ _ tL ℓ) fun ℓ₁ resL ⟨sufL, hℓ₁, hEL, hNL⟩ => ?_
            refine EveryLeaf.bind (ih _ _ tR ℓ₁) fun ℓ₂ resR ⟨sufR, hℓ₂, hER, hNR⟩ => ?_
            unfold PAlgo.call; simp only [Bind.bind, PAlgo.bind, EveryLeaf]
            have hpowN := two_pow_sub_one_add d
            have hcomb := treeSuffix_combine T hEL hER
            cases Log.lookup ℓ₂ T.nodeIdx (T.encodeNode (resL.1, resR.1)) with
            | some _ =>
                exact ⟨sufL ++ sufR, by simp [hℓ₂, hℓ₁, List.append_assoc], hcomb,
                  by rw [nodeEntryCount_append]; omega⟩
            | none =>
                intro y _
                refine ⟨sufL ++ sufR ++ [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y],
                  by simp [Log.snoc, hℓ₂, hℓ₁, List.append_assoc], ?_, ?_⟩
                · intro e he; rcases List.mem_append.mp he with hLR | htop
                  · exact hcomb e hLR
                  · simp only [List.mem_singleton] at htop; subst htop; exact Or.inr ⟨resL.1, resR.1, rfl⟩
                · rw [nodeEntryCount_append, nodeEntryCount_append]
                  have hyes : IsNodeEntry T (Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y) := ⟨resL.1, resR.1, rfl⟩
                  have ht : nodeEntryCount T [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y] = 1 := by
                    simp [nodeEntryCount, hyes]
                  omega
          · simp only [hS, ↓reduceIte]
            exact ⟨[], by simp, (fun _ he => by cases he), by simp [nodeEntryCount]⟩

private theorem frontiersDraw_support_shape {H : DigestHash O Digest} (T : TreeSpec H Val)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (h₀ : Digest) (d : ℕ) (S : BitPath d → Prop) (W : BitPath d → Val)
    {x : Bool × Log O × DigestTree Digest d} (hx : x ∈ (frontiersDraw T h₀ d S W).support) :
    (∀ e ∈ x.2.1, Log.entryKey e ∈ leafKeys T W ∨ IsNodeEntry T e) ∧
    nodeEntryCount T x.2.1 ≤ 2 ^ d - 1 := by
  induction d with
  | zero =>
      unfold frontiersDraw at hx; by_cases hS : S .nil
      · simp only [hS, ↓reduceIte, Draw.pure, Finset.mem_singleton] at hx; subst hx
        exact ⟨(fun _ he => by cases he), by simp [nodeEntryCount]⟩
      · simp only [hS, ↓reduceIte, Draw.map, Draw.bind, Draw.pure, Finset.mem_biUnion,
          Finset.mem_singleton] at hx
        rcases hx with ⟨z, hz, rfl⟩
        refine everyLeaf_mem_evalDraw (p := PAlgo.call T.leafIdx (T.encodeLeaf (W .nil))) (ℓ := [])
          (P := fun ℓ' _ => (∀ e ∈ ℓ', Log.entryKey e ∈ leafKeys T W ∨ IsNodeEntry T e) ∧ nodeEntryCount T ℓ' ≤ 0)
          ?_ z hz
        unfold PAlgo.call; simp only [EveryLeaf, Log.lookup]; intro y _; refine ⟨?_, ?_⟩
        · intro e he; simp only [Log.snoc, List.nil_append, List.mem_singleton] at he; subst he
          left; simp [leafKeys, Log.entryKey]
        · have hnot : ¬ IsNodeEntry T (Entry.mk T.leafIdx (T.encodeLeaf (W .nil)) y) := by
            rintro ⟨hL, hR, heq⟩; exact hsep (W .nil) hL hR heq
          simp [Log.snoc, nodeEntryCount, hnot]
  | succ d ih =>
      unfold frontiersDraw at hx; have hpowN := two_pow_sub_one_add d
      by_cases hS : ∃ p, S p
      · simp only [hS, ↓reduceIte, Draw.bind, Draw.map, Draw.pure, Finset.mem_biUnion,
          Finset.mem_singleton] at hx
        rcases hx with ⟨xL, hxL, xR, hxR, rfl⟩
        exact ⟨treeSuffix_combine T (ih _ _ hxL).1 (ih _ _ hxR).1,
          by rw [nodeEntryCount_append]; have := (ih _ _ hxL).2; have := (ih _ _ hxR).2; omega⟩
      · simp only [hS, ↓reduceIte, Draw.bind, Finset.mem_biUnion] at hx
        rcases hx with ⟨b, hb, hx'⟩
        have hbody : EveryLeaf (commitTreeBody T (d + 1) W) [] (fun ℓ_b k_top =>
            H.IsHash k_top.1 ∧ (∀ e ∈ ℓ_b, Log.entryKey e ∈ leafKeys T W ∨ IsNodeEntry T e) ∧
            nodeEntryCount T ℓ_b ≤ 2 ^ (d + 1) - 2 ∧ ∃ hL hR, k_top = ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩) := by
          unfold commitTreeBody
          refine EveryLeaf.bind (commitTree_everyLeaf_shape T hsep d (fun p => W (.cons false p)) [])
            fun ℓ₁ resL ⟨sufL, hℓ₁, hEL, _, _, hNL⟩ =>
            EveryLeaf.bind (commitTree_everyLeaf_shape T hsep d (fun p => W (.cons true p)) ℓ₁)
              fun ℓ₂ resR ⟨sufR, hℓ₂, hER, _, _, hNR⟩ =>
              ⟨T.nodeIdx_hash, by simpa [hℓ₂, hℓ₁] using treeSuffix_combine T hEL hER,
                by rw [hℓ₂, hℓ₁, List.nil_append, nodeEntryCount_append]; omega, resL.1, resR.1, rfl⟩
        have ⟨hi, hEb, hNb, hL, hR, hk_eq⟩ := everyLeaf_mem_evalDraw hbody b hb
        simp only [hi, ↓reduceDIte, Draw.map, Draw.bind, Draw.pure, Finset.mem_biUnion,
          Finset.mem_singleton] at hx'
        rcases hx' with ⟨z, hz, rfl⟩
        refine everyLeaf_mem_evalDraw (p := PAlgo.call b.2.1 b.2.2) (ℓ := b.1)
          (P := fun ℓ' _ => (∀ e ∈ ℓ', Log.entryKey e ∈ leafKeys T W ∨ IsNodeEntry T e) ∧ nodeEntryCount T ℓ' ≤ 2 ^ (d + 1) - 1)
          ?_ z hz
        unfold PAlgo.call; simp only [EveryLeaf]
        cases Log.lookup b.1 b.2.1 b.2.2 with
        | some _ => exact ⟨hEb, by omega⟩
        | none =>
            intro y _; refine ⟨fun e he => ?_, ?_⟩
            · simp only [Log.snoc, List.mem_append, List.mem_singleton] at he
              exact he.elim (hEb e) (fun heq => by subst heq; exact Or.inr ⟨hL, hR, hk_eq⟩)
            · rw [Log.snoc, nodeEntryCount_append]
              have hyes : IsNodeEntry T (Entry.mk b.2.1 b.2.2 y) := ⟨hL, hR, hk_eq⟩
              have ht : nodeEntryCount T [Entry.mk b.2.1 b.2.2 y] = 1 := by simp [nodeEntryCount, hyes]
              have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
              omega

theorem hitCount_eq_zero_of_disj {B : Finset (Oracles.Key O)} {suf : Log O}
    (h : ∀ e ∈ suf, Log.entryKey e ∉ B) : hitCount B suf = 0 := by
  induction suf with
  | nil => simp [hitCount]
  | cons e rest ih =>
      simp only [hitCount, List.map_cons, List.sum_cons, h e List.mem_cons_self, ↓reduceIte, zero_add]
      exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

private theorem hop1_commitTree_vs_frontiers {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (h₀ : Digest) (d : ℕ) (S : BitPath d → Prop) {W : BitPath d → Val} (hinj : Function.Injective W)
    (ℓ₀ : Log O) {β : Type} (D : Digest × (BitPath d → Option (MerkleProof Digest d)) → SimAlgo O β)
    (P : β → Prop) :
    |evalSimProb (SimAlgo.ofPAlgo (commitTree T d W) >>= fun r => D (r.1, restrictOpenings S r.2))
        ℓ₀ (fun _ b => P b) -
      (frontiersDraw T h₀ d S W).mean (fun x =>
        evalMean (openSkeleton T d S W x.2.2) ℓ₀ (fun ℓ_pub out =>
          evalSimProb (D out) (ℓ_pub ++ x.2.1) (fun _ b => P b)))| ≤
      hitCount (unopenedLeafKeys T S W) ℓ₀ +
      (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax +
      treeCleanErr H hMax d +
      hop1Err H hMax d := by
  induction d generalizing ℓ₀ with
  | zero =>
      unfold frontiersDraw hop1Err
      simp only [pow_zero, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      by_cases hS : S .nil
      · simp only [hS, ↓reduceIte, Draw.mean_pure, List.append_nil]
        have heq : evalSimProb (SimAlgo.ofPAlgo (commitTree T 0 W) >>= fun r => D (r.1, restrictOpenings S r.2))
              ℓ₀ (fun _ b => P b) =
            evalMean (openSkeleton T 0 S W (.leaf h₀)) ℓ₀ (fun ℓ_pub out =>
              evalSimProb (D out) ℓ_pub (fun _ b => P b)) := by
          rw [evalSimProb_bind, evalSimMean.ofPAlgo_eq]; unfold commitTree openSkeleton
          simp only [hS, ↓reduceIte, evalMean.bind_eq, evalMean.pure_eq]
          refine evalMean.congr _ ℓ₀ fun ℓ' y =>
            congrArg (fun pf => evalSimProb (D (H.outDigest T.leafIdx T.leafIdx_hash y, pf)) ℓ' (fun _ b => P b))
              (funext fun p => by cases p; simp [restrictOpenings, hS])
        rw [heq, sub_self, abs_zero]
        linarith [hitCount_nonneg (unopenedLeafKeys T S W) ℓ₀, treeCleanErr_nonneg H hMax 0]
      · simp only [hS, ↓reduceIte, Draw.mean_map, evalDraw_mean, openSkeleton, evalMean.pure_eq]
        have hrew : evalSimProb (SimAlgo.ofPAlgo (commitTree T 0 W) >>= fun r => D (r.1, restrictOpenings S r.2))
              ℓ₀ (fun _ b => P b) =
            evalSimProb (SimAlgo.ofPAlgo (PAlgo.call T.leafIdx (T.encodeLeaf (W .nil))) >>= fun y =>
              D (H.outDigest T.leafIdx T.leafIdx_hash y, fun | .nil => none)) ℓ₀ (fun _ b => P b) := by
          rw [evalSimProb_bind, evalSimProb_bind, evalSimMean.ofPAlgo_eq, evalSimMean.ofPAlgo_eq]
          unfold commitTree; simp only [evalMean.bind_eq, evalMean.pure_eq]
          refine evalMean.congr _ ℓ₀ fun ℓ' y =>
            congrArg (fun pf => evalSimProb (D (H.outDigest T.leafIdx T.leafIdx_hash y, pf)) ℓ' (fun _ b => P b))
              (funext fun p => by cases p; simp [restrictOpenings, hS])
        rw [hrew]
        refine (evalSimProb_bind_decouple (PAlgo.call T.leafIdx (T.encodeLeaf (W .nil)))
          (fun y => D (H.outDigest T.leafIdx T.leafIdx_hash y, fun | .nil => none)) ℓ₀ P).trans ?_
        unfold PAlgo.call evalProb; simp only [evalMean, Log.lookup]
        refine ((O.dist T.leafIdx (T.encodeLeaf (W .nil))).mean_mono fun y _ => ?_).trans
          ((O.dist T.leafIdx (T.encodeLeaf (W .nil))).mean_const _).le
        have hkeys : Log.keysOf (Log.snoc ([] : Log O) T.leafIdx (T.encodeLeaf (W .nil)) y) =
            unopenedLeafKeys T S W := by
          ext k'; rw [Log.keysOf_snoc]
          simp only [Log.keysOf, List.map_nil, List.toFinset_nil, Finset.mem_insert,
            Finset.notMem_empty, or_false, unopenedLeafKeys, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨.nil, hS, h.symm⟩, fun ⟨p, _, hp⟩ => by cases p; exact hp.symm⟩
        by_cases hd : Disjoint (Log.keysOf (Log.snoc ([] : Log O) T.leafIdx (T.encodeLeaf (W .nil)) y)) (Log.keysOf ℓ₀)
        · simp [hd]; linarith [hitCount_nonneg (unopenedLeafKeys T S W) ℓ₀, treeCleanErr_nonneg H hMax 0]
        · have h1 := not_disjoint_le_hitCount (Log.keysOf (Log.snoc ([] : Log O) T.leafIdx (T.encodeLeaf (W .nil)) y)) ℓ₀
          simp only [hd, not_false_eq_true, ↓reduceIte] at h1 ⊢
          rw [hkeys] at h1
          linarith [treeCleanErr_nonneg H hMax 0]
  | succ d ih =>
      by_cases hS : ∃ p, S p
      · let SL : BitPath d → Prop := fun p => S (.cons false p)
        let SR : BitPath d → Prop := fun p => S (.cons true p)
        let WL : BitPath d → Val := fun p => W (.cons false p)
        let WR : BitPath d → Val := fun p => W (.cons true p)
        let combine : (Digest × (BitPath d → Option (MerkleProof Digest d))) →
            (Digest × (BitPath d → Option (MerkleProof Digest d))) → Digest →
            Digest × (BitPath (d + 1) → Option (MerkleProof Digest (d + 1))) :=
          fun resL resR hRoot => (hRoot, fun
            | .cons false p => (resL.2 p).map (.cons resR.1)
            | .cons true p => (resR.2 p).map (.cons resL.1))
        let D₁ : Digest × (BitPath d → Option (MerkleProof Digest d)) → SimAlgo O β := fun resL =>
          SimAlgo.ofPAlgo (commitTree T d WR) >>= fun resR =>
            SimAlgo.ofPAlgo (PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))) >>= fun y =>
              D (combine resL (resR.1, restrictOpenings SR resR.2) (H.outDigest T.nodeIdx T.nodeIdx_hash y))
        let D₂ : (Digest × (BitPath d → Option (MerkleProof Digest d))) →
            (Digest × (BitPath d → Option (MerkleProof Digest d))) → SimAlgo O β := fun resL resR =>
          SimAlgo.ofPAlgo (PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))) >>= fun y =>
            D (combine resL resR (H.outDigest T.nodeIdx T.nodeIdx_hash y))
        have hreal_eq : evalSimProb (SimAlgo.ofPAlgo (commitTree T (d + 1) W) >>= fun r => D (r.1, restrictOpenings S r.2))
              ℓ₀ (fun _ b => P b) =
            evalSimProb (SimAlgo.ofPAlgo (commitTree T d WL) >>= fun rL => D₁ (rL.1, restrictOpenings SL rL.2))
              ℓ₀ (fun _ b => P b) := by
          rw [evalSimProb_bind, evalSimProb_bind, evalSimMean.ofPAlgo_eq, evalSimMean.ofPAlgo_eq]
          conv_lhs => rw [commitTree]
          dsimp only [D₁]; simp only [evalMean.bind_eq, evalMean.pure_eq]
          refine evalMean.congr _ ℓ₀ fun ℓ₁ resL => ?_
          rw [evalSimProb_bind, evalSimMean.ofPAlgo_eq]
          refine evalMean.congr _ ℓ₁ fun ℓ₂ resR => ?_
          rw [evalSimProb_bind, evalSimMean.ofPAlgo_eq]
          refine evalMean.congr _ ℓ₂ fun ℓ₃ y =>
            congrArg (fun pf => evalSimProb (D (H.outDigest T.nodeIdx T.nodeIdx_hash y, pf)) ℓ₃ (fun _ b => P b))
              (funext fun p => by
                cases p with
                | cons b rest =>
                    cases b
                    · by_cases h : S (.cons false rest) <;> simp [restrictOpenings, SL, h]
                    · by_cases h : S (.cons true rest) <;> simp [restrictOpenings, SR, h])
        have h1 := ih SL (inj_left hinj) ℓ₀ D₁; rw [← hreal_eq] at h1
        let M₁ := (frontiersDraw T h₀ d SL WL).mean fun xL =>
          evalMean (openSkeleton T d SL WL xL.2.2) ℓ₀ fun ℓ₁ resL =>
            evalSimProb (D₁ resL) (ℓ₁ ++ xL.2.1) (fun _ b => P b)
        let M₂ := (frontiersDraw T h₀ d SL WL).mean fun xL =>
          evalMean (openSkeleton T d SL WL xL.2.2) ℓ₀ fun ℓ₁ resL =>
            (frontiersDraw T h₀ d SR WR).mean fun xR =>
              evalMean (openSkeleton T d SR WR xR.2.2) (ℓ₁ ++ xL.2.1) fun ℓ₂' resR =>
                evalSimProb (D₂ resL resR) (ℓ₂' ++ xR.2.1) (fun _ b => P b)
        let M₂' := (frontiersDraw T h₀ d SL WL).mean fun xL =>
          evalMean (openSkeleton T d SL WL xL.2.2) ℓ₀ fun ℓ₁ resL =>
            (frontiersDraw T h₀ d SR WR).mean fun xR =>
              evalMean (openSkeleton T d SR WR xR.2.2) (ℓ₁ ++ xL.2.1) fun ℓ₂' resR =>
                evalMean (PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))) ℓ₂' fun ℓ₃' y =>
                  evalSimProb (D (combine resL resR (H.outDigest T.nodeIdx T.nodeIdx_hash y)))
                    (ℓ₃' ++ xR.2.1) (fun _ b => P b)
        let M₃ := (frontiersDraw T h₀ d SL WL).mean fun xL =>
          evalMean (openSkeleton T d SL WL xL.2.2) ℓ₀ fun ℓ₁ resL =>
            (frontiersDraw T h₀ d SR WR).mean fun xR =>
              evalMean (openSkeleton T d SR WR xR.2.2) ℓ₁ fun ℓ₂ resR =>
                evalMean (PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))) ℓ₂ fun ℓ₃ y =>
                  evalSimProb (D (combine resL resR (H.outDigest T.nodeIdx T.nodeIdx_hash y)))
                    (ℓ₃ ++ (xL.2.1 ++ xR.2.1)) (fun _ b => P b)
        have hM₃_eq : M₃ = (frontiersDraw T h₀ (d + 1) S W).mean (fun x =>
            evalMean (openSkeleton T (d + 1) S W x.2.2) ℓ₀ (fun ℓ_pub out =>
              evalSimProb (D out) (ℓ_pub ++ x.2.1) (fun _ b => P b))) := by
          dsimp only [M₃]; conv_rhs => rw [frontiersDraw]
          simp only [hS, ↓reduceIte, Draw.mean_bind, Draw.mean_map, openSkeleton, evalMean.bind_eq, evalMean.pure_eq]
          exact (frontiersDraw T h₀ d SL WL).mean_congr fun _ _ => (draw_mean_evalMean_comm ..).symm
        have h12 : |M₁ - M₂| ≤
            hitCount (unopenedLeafKeys T SR WR) ℓ₀ +
            (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax +
            treeCleanErr H hMax d + hop1Err H hMax d +
            2 * ((2 ^ d - 1 : ℕ) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
          refine (abs_draw_mean_sub_le _ _ _).trans (((frontiersDraw T h₀ d SL WL).mean_mono fun xL hxL => ?_).trans
            ((frontiersDraw T h₀ d SL WL).mean_const _).le)
          have ⟨hEL_hid, hNL_hid⟩ := frontiersDraw_support_shape T hsep h₀ d SL WL hxL
          refine (abs_evalMean_sub_le _ _ _ _).trans
            ((EveryLeaf.evalMean_mono (openSkeleton_everyLeaf_shape T hsep d SL WL xL.2.2 ℓ₀)
              fun ℓ₁ resL ⟨sufL, hℓ₁, hEL_pub, hNL_pub⟩ => ?_).trans (evalMean.const _ _ _).le)
          refine (ih SR (inj_right hinj) (ℓ₁ ++ xL.2.1) (D₂ resL)).trans ?_
          have hLR_disj : ∀ e ∈ sufL ++ xL.2.1, Log.entryKey e ∉ unopenedLeafKeys T SR WR := by
            intro e he hmem
            have hmemR := unopenedLeafKeys_subset_leafKeys T SR WR hmem
            rcases (List.mem_append.mp he).elim (hEL_pub e) (hEL_hid e) with hL | ⟨h1, h2, hnode⟩
            · exact Finset.disjoint_left.mp (leafKeys_disjoint_LR T hinj) hL hmemR
            · simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at hmemR
              rcases hmemR with ⟨p, hp⟩; exact hsep (WR p) h1 h2 (hp.trans hnode)
          have hhit_eq : hitCount (unopenedLeafKeys T SR WR) (ℓ₁ ++ xL.2.1) =
              hitCount (unopenedLeafKeys T SR WR) ℓ₀ := by
            rw [hℓ₁, List.append_assoc, hitCount_append, hitCount_eq_zero_of_disj hLR_disj, add_zero]
          have hnc_le : (nodeEntryCount T (ℓ₁ ++ xL.2.1) : ℝ) ≤
              (nodeEntryCount T ℓ₀ : ℝ) + 2 * ((2 ^ d - 1 : ℕ) : ℝ) := by
            rw [hℓ₁, nodeEntryCount_append, nodeEntryCount_append]; push_cast
            have : (nodeEntryCount T sufL : ℝ) ≤ ((2 ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast hNL_pub
            have : (nodeEntryCount T xL.2.1 : ℝ) ≤ ((2 ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast hNL_hid
            linarith
          have := mul_le_mul_of_nonneg_right hnc_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ d - 1)) H.pMax_nonneg)
          rw [hhit_eq]; linarith
        have h22' : |M₂ - M₂'| ≤ treeCleanErr H hMax d + ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
          refine (abs_draw_mean_sub_le _ _ _).trans (((frontiersDraw T h₀ d SL WL).mean_mono fun xL _ => ?_).trans
            ((frontiersDraw T h₀ d SL WL).mean_const _).le)
          refine (abs_evalMean_sub_le _ _ _ _).trans
            ((evalMean.mono _ _ fun ℓ₁ resL => ?_).trans (evalMean.const _ _ _).le)
          refine (abs_draw_mean_sub_le _ _ _).trans ?_
          refine le_trans (b := (frontiersDraw T h₀ d SR WR).mean (fun xR => if xR.1 then 0 else 1) +
              (frontiersDraw T h₀ d SR WR).mean (fun xR =>
                if xR.1 then evalMean (openSkeleton T d SR WR xR.2.2) (ℓ₁ ++ xL.2.1) (fun _ resR =>
                  if (⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩ : Oracles.Key O) ∈ Log.keysOf xR.2.1
                  then (1 : ℝ) else 0) else 0)) ?_ ?_
          · rw [← Draw.mean_add]; refine (frontiersDraw T h₀ d SR WR).mean_mono fun xR _ => ?_
            cases hok : xR.1
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
              exact abs_sub_le_one_of_unit
                (evalMean_unit _ _ _ fun _ _ => ⟨evalSimProb_nonneg _ _ _, evalSimProb_le_one _ _ _⟩)
                (evalMean_unit _ _ _ fun _ _ => evalMean_unit _ _ _ fun _ _ =>
                  ⟨evalSimProb_nonneg _ _ _, evalSimProb_le_one _ _ _⟩)
            · simp only [↓reduceIte, zero_add]
              refine (abs_evalMean_sub_le _ _ _ _).trans (evalMean.mono _ _ fun ℓ₂' resR => ?_)
              refine (evalSimProb_commute_hidden (PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1)))
                (fun y => D (combine resL resR (H.outDigest T.nodeIdx T.nodeIdx_hash y))) ℓ₂' xR.2.1 P).trans ?_
              unfold PAlgo.call; simp only [evalMean]
              cases Log.lookup ℓ₂' T.nodeIdx (T.encodeNode (resL.1, resR.1)) with
              | some _ => simp; split_ifs <;> norm_num
              | none =>
                  refine ((O.dist _ _).mean_mono fun y _ => ?_).trans ((O.dist _ _).mean_const _).le
                  rw [hitCount_snoc]
                  by_cases hm : (⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩ : Oracles.Key O) ∈ Log.keysOf xR.2.1
                  · simp only [hm, ↓reduceIte]; split_ifs <;> linarith
                  · have hms : (⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩ : Oracles.Key O) ∉
                        Log.keysOf xR.2.1 \ Log.keysOf ℓ₂' := fun h => hm (Finset.mem_sdiff.mp h).1
                    simp only [hms, hm, ↓reduceIte]; linarith
          · have ht1 := frontiersDraw_not_ok_le T huni hHash hsep h₀ d SR (inj_right hinj)
            have ht2 : (frontiersDraw T h₀ d SR WR).mean (fun xR =>
                  if xR.1 then evalMean (openSkeleton T d SR WR xR.2.2) (ℓ₁ ++ xL.2.1) (fun _ resR =>
                    if (⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩ : Oracles.Key O) ∈ Log.keysOf xR.2.1
                    then (1 : ℝ) else 0) else 0) ≤ ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
              rw [frontiersDraw_eq_body_sim T huni hsep h₀ d SR (inj_right hinj)
                (fun BR tR => evalMean (openSkeleton T d SR WR tR) (ℓ₁ ++ xL.2.1) (fun _ resR =>
                  if (⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩ : Oracles.Key O) ∈ BR then (1 : ℝ) else 0))]
              simp_rw [simFrontiersDraw_openSkeleton_eq T digestDraw h₀ d SR WR (ℓ₁ ++ xL.2.1)]
              rw [draw_mean_ite_evalMean]
              refine (evalMean.mono _ _ fun _ resR => ?_).trans (evalMean.const _ _ _).le
              have hk := frontiersBodyDraw_key_hit_le T huni hsep d SR (W := WR) (inj_right hinj)
                ⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩
              have hnotleaf : (⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩ : Oracles.Key O) ∉ unopenedLeafKeys T SR WR := by
                simp only [unopenedLeafKeys, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and, not_exists, not_and]
                intro p _ heq; exact hsep (WR p) resL.1 resR.1 heq
              have hnode_self : IsNodeKey T ⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩ := ⟨resL.1, resR.1, rfl⟩
              simp only [hnotleaf, hnode_self, ↓reduceIte, zero_add] at hk
              refine ((frontiersBodyDraw T d SR WR).mean_congr fun yR _ => ?_).trans_le hk
              cases yR.1 <;> split_ifs <;> simp_all
            linarith
        have h2'3 : |M₂' - M₃| ≤
            treeCleanErr H hMax d + ((2 ^ d : ℕ) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
          refine (abs_draw_mean_sub_le _ _ _).trans ?_
          refine le_trans (b := (frontiersDraw T h₀ d SL WL).mean (fun xL => if xL.1 then 0 else 1) +
              (frontiersDraw T h₀ d SL WL).mean (fun xL =>
                if xL.1 then evalMean (openSkeleton T d SL WL xL.2.2) ℓ₀ (fun ℓ₁ resL =>
                  (frontiersDraw T h₀ d SR WR).mean (fun xR =>
                    evalMean (openSkeleton T d SR WR xR.2.2 >>= fun resR =>
                        PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))) ℓ₁
                      (fun ℓ₃ _ => hitCount (Log.keysOf xL.2.1) ℓ₃ - hitCount (Log.keysOf xL.2.1) ℓ₁)))
                else 0)) ?_ ?_
          · rw [← Draw.mean_add]; refine (frontiersDraw T h₀ d SL WL).mean_mono fun xL _ => ?_
            cases hok : xL.1
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
              exact abs_sub_le_one_of_unit
                (evalMean_unit _ _ _ fun _ _ => draw_mean_unit _ _ fun _ =>
                  evalMean_unit _ _ _ fun _ _ => evalMean_unit _ _ _ fun _ _ =>
                    ⟨evalSimProb_nonneg _ _ _, evalSimProb_le_one _ _ _⟩)
                (evalMean_unit _ _ _ fun _ _ => draw_mean_unit _ _ fun _ =>
                  evalMean_unit _ _ _ fun _ _ => evalMean_unit _ _ _ fun _ _ =>
                    ⟨evalSimProb_nonneg _ _ _, evalSimProb_le_one _ _ _⟩)
            · simp only [↓reduceIte, zero_add]
              refine (abs_evalMean_sub_le _ _ _ _).trans (evalMean.mono _ _ fun ℓ₁ resL =>
                (abs_draw_mean_sub_le _ _ _).trans ((frontiersDraw T h₀ d SR WR).mean_mono fun xR _ => ?_))
              let qRN := openSkeleton T d SR WR xR.2.2 >>= fun resR =>
                PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1)) >>= fun y => pure (resR, y)
              let gRN := fun ℓ' (p : (Digest × (BitPath d → Option (MerkleProof Digest d))) × O.Out T.nodeIdx) =>
                evalSimProb (D (combine resL p.1 (H.outDigest T.nodeIdx T.nodeIdx_hash p.2)))
                  (ℓ' ++ xR.2.1) (fun _ b => P b)
              have hcomm := evalMean_commute_hidden qRN gRN
                (fun _ _ => evalSimProb_nonneg _ _ _) (fun _ _ => evalSimProb_le_one _ _ _)
                (fun _ _ _ h => evalSimProb_agreeOutside_empty _ (Log.agreeOutside_empty_append_right h xR.2.1) P)
                ℓ₁ xL.2.1
              simp only [qRN, gRN, evalMean.bind_eq, evalMean.pure_eq, List.append_assoc] at hcomm ⊢
              refine hcomm.trans (evalMean.mono_suffix _ ℓ₁ fun sufR resR =>
                evalMean.mono_suffix _ (ℓ₁ ++ sufR) fun sufN _ => ?_)
              simp only [List.append_assoc, hitCount_append]
              linarith [hitCount_mono (Finset.sdiff_subset (s := Log.keysOf xL.2.1) (t := Log.keysOf ℓ₁)) (sufR ++ sufN),
                hitCount_append (Log.keysOf xL.2.1 \ Log.keysOf ℓ₁) sufR sufN,
                hitCount_append (Log.keysOf xL.2.1) sufR sufN]
          · have ht1 := frontiersDraw_not_ok_le T huni hHash hsep h₀ d SL (inj_left hinj)
            have ht2 : (frontiersDraw T h₀ d SL WL).mean (fun xL =>
                  if xL.1 then evalMean (openSkeleton T d SL WL xL.2.2) ℓ₀ (fun ℓ₁ resL =>
                    (frontiersDraw T h₀ d SR WR).mean (fun xR =>
                      evalMean (openSkeleton T d SR WR xR.2.2 >>= fun resR =>
                          PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))) ℓ₁
                        (fun ℓ₃ _ => hitCount (Log.keysOf xL.2.1) ℓ₃ - hitCount (Log.keysOf xL.2.1) ℓ₁)))
                  else 0) ≤ ((2 ^ d : ℕ) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
              rw [frontiersDraw_eq_body_sim T huni hsep h₀ d SL (inj_left hinj)
                (fun BL tL => evalMean (openSkeleton T d SL WL tL) ℓ₀ (fun ℓ₁ resL =>
                  (frontiersDraw T h₀ d SR WR).mean (fun xR =>
                    evalMean (openSkeleton T d SR WR xR.2.2 >>= fun resR =>
                        PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))) ℓ₁
                      (fun ℓ₃ _ => hitCount BL ℓ₃ - hitCount BL ℓ₁))))]
              simp_rw [simFrontiersDraw_openSkeleton_eq T digestDraw h₀ d SL WL ℓ₀]
              rw [draw_mean_ite_evalMean]
              refine (evalMean.mono _ ℓ₀ fun ℓ₁ resL => ?_).trans (evalMean.const _ _ _).le
              rw [draw_mean_ite_draw]
              refine ((frontiersDraw T h₀ d SR WR).mean_mono fun xR _ => ?_).trans
                ((frontiersDraw T h₀ d SR WR).mean_const _).le
              rw [draw_mean_ite_evalMean]
              have hshapeRN : EveryLeaf (openSkeleton T d SR WR xR.2.2 >>= fun resR =>
                  PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))) ℓ₁ (fun ℓ₃ _ =>
                  ∃ suf, ℓ₃ = ℓ₁ ++ suf ∧
                    (∀ e ∈ suf, Log.entryKey e ∈ leafKeys T WR ∨ IsNodeEntry T e) ∧
                    nodeEntryCount T suf ≤ 2 ^ d) := by
                refine EveryLeaf.bind (openSkeleton_everyLeaf_shape T hsep d SR WR xR.2.2 ℓ₁)
                  fun ℓ₂ resR ⟨sufR, hℓ₂, hER, hNR⟩ => ?_
                unfold PAlgo.call; simp only [EveryLeaf]
                cases Log.lookup ℓ₂ T.nodeIdx (T.encodeNode (resL.1, resR.1)) with
                | some _ => exact ⟨sufR, hℓ₂, hER, Nat.le_trans hNR (Nat.sub_le _ _)⟩
                | none =>
                    intro y _
                    refine ⟨sufR ++ [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y],
                      by simp [Log.snoc, hℓ₂, List.append_assoc], fun e he => ?_, ?_⟩
                    · rcases List.mem_append.mp he with hR | htop
                      · exact hER e hR
                      · simp only [List.mem_singleton] at htop; subst htop; exact Or.inr ⟨resL.1, resR.1, rfl⟩
                    · rw [nodeEntryCount_append]
                      have hyes : IsNodeEntry T (Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y) := ⟨resL.1, resR.1, rfl⟩
                      have ht : nodeEntryCount T [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y] = 1 := by
                        simp [nodeEntryCount, hyes]
                      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
                      omega
              refine (EveryLeaf.evalMean_mono hshapeRN fun ℓ₃ _ ⟨suf, hℓ₃, hER, hNR⟩ => ?_).trans
                (evalMean.const _ _ _).le
              rw [hℓ₃, frontiersBodyDraw_hitCount_sub_eq]
              have hRL_disj : ∀ e ∈ suf, Log.entryKey e ∉ unopenedLeafKeys T SL WL := by
                intro e he hmem
                have hmemL := unopenedLeafKeys_subset_leafKeys T SL WL hmem
                rcases hER e he with hR | ⟨h1, h2, hnode⟩
                · exact Finset.disjoint_left.mp (leafKeys_disjoint_LR T hinj) hmemL hR
                · simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at hmemL
                  rcases hmemL with ⟨p, hp⟩; exact hsep (WL p) h1 h2 (hp.trans hnode)
              have hfb := frontiersBodyDraw_hitCount_le T huni hsep d SL (inj_left hinj) suf
              rw [hitCount_eq_zero_of_disj hRL_disj, zero_add] at hfb
              have hnc : (nodeEntryCount T suf : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hNR
              have := mul_le_mul_of_nonneg_right hnc (mul_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ d - 1)) H.pMax_nonneg)
              linarith
            linarith
        have htri1 := abs_sub_le
          (evalSimProb (SimAlgo.ofPAlgo (commitTree T (d + 1) W) >>= fun r => D (r.1, restrictOpenings S r.2))
            ℓ₀ (fun _ b => P b)) M₁ M₃
        have htri2 := abs_sub_le M₁ M₂ M₃
        have htri3 := abs_sub_le M₂ M₂' M₃
        have hleaf_add : hitCount (unopenedLeafKeys T SL WL) ℓ₀ + hitCount (unopenedLeafKeys T SR WR) ℓ₀ =
            hitCount (unopenedLeafKeys T S W) ℓ₀ := by
          rw [unopenedLeafKeys_union T S W]
          exact hitCount_disjoint_union (unopenedLeafKeys_disjoint_LR T S hinj) ℓ₀
        have hpowN := two_pow_sub_one_add d
        have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hnode_le :
            (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax +
            (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax ≤
            (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * H.pMax := by
          have hcast : ((2 ^ d - 1 : ℕ) : ℝ) + ((2 ^ d - 1 : ℕ) : ℝ) ≤ ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (2 ^ d - 1) + (2 ^ d - 1) ≤ 2 ^ (d + 1) - 1)
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcast H.pMax_nonneg)
            (Nat.cast_nonneg (α := ℝ) (nodeEntryCount T ℓ₀))
          linarith
        have h3_le :
            2 * ((2 ^ d - 1 : ℕ) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax +
            ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax +
            ((2 ^ d : ℕ) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax ≤
            3 * ((2 ^ d : ℕ) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
          have hcast : 2 * ((2 ^ d - 1 : ℕ) : ℝ) + 1 + ((2 ^ d : ℕ) : ℝ) ≤ 3 * ((2 ^ d : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * (2 ^ d - 1) + 1 + 2 ^ d ≤ 3 * 2 ^ d)
          have := mul_le_mul_of_nonneg_right hcast (mul_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ d - 1)) H.pMax_nonneg)
          linarith
        rw [← hM₃_eq]; unfold hop1Err
        linarith [treeCleanErr_double_le H hMax d]
      · have hrew : evalSimProb (SimAlgo.ofPAlgo (commitTree T (d + 1) W) >>= fun r => D (r.1, restrictOpenings S r.2))
              ℓ₀ (fun _ b => P b) =
            evalSimProb (SimAlgo.ofPAlgo (commitTreeRoot T (d + 1) W) >>= fun h => D (h, fun _ => none))
              ℓ₀ (fun _ b => P b) := by
          rw [evalSimProb_bind, evalSimProb_bind, evalSimMean.ofPAlgo_eq, evalSimMean.ofPAlgo_eq]
          have hpf : ∀ pf : BitPath (d + 1) → MerkleProof Digest (d + 1),
              restrictOpenings S pf = (fun _ : BitPath (d + 1) => none) := fun pf =>
            funext fun p => by simp [restrictOpenings, show ¬ S p from fun hp => hS ⟨p, hp⟩]
          simp_rw [hpf]
          exact evalMean_commitTree_root T (d + 1) W ℓ₀ (fun ℓ' h => evalSimProb (D (h, fun _ => none)) ℓ' (fun _ b => P b))
        have hrhs : (frontiersDraw T h₀ (d + 1) S W).mean (fun x =>
              evalMean (openSkeleton T (d + 1) S W x.2.2) ℓ₀ (fun ℓ_pub out =>
                evalSimProb (D out) (ℓ_pub ++ x.2.1) (fun _ b => P b))) =
            evalMean (commitTreeRoot T (d + 1) W) [] (fun ℓ_hid h =>
              evalSimProb (D (h, fun _ => none)) (ℓ₀ ++ ℓ_hid) (fun _ b => P b)) := by
          rw [evalMean_commitTreeRoot_eq_body]; unfold frontiersDraw
          simp only [hS, ↓reduceIte, Draw.mean_bind, evalDraw_mean]
          refine evalMean_congr_everyLeaf (commitTreeBody_everyLeaf_isHash T (d + 1) W []) fun ℓ_b k_top hi => by
            simp [hi, Draw.mean_map, evalDraw_mean, openSkeleton, hS]
        rw [hrew, hrhs]
        refine (evalSimProb_bind_decouple (commitTreeRoot T (d + 1) W)
          (fun h => D (h, fun _ => none)) ℓ₀ P).trans ?_
        unfold evalProb; dsimp only; rw [evalMean_commitTreeRoot_eq_body]
        have hstep : evalMean (commitTreeBody T (d + 1) W) [] (fun ℓ_b k_top =>
              if hi : H.IsHash k_top.1 then
                evalMean (PAlgo.call k_top.1 k_top.2) ℓ_b (fun ℓ' _ =>
                  @ite ℝ (¬ Disjoint (Log.keysOf ℓ') (Log.keysOf ℓ₀)) (Classical.propDecidable _) 1 0)
              else 0) ≤
            (frontiersBodyDraw T (d + 1) S W).mean (fun y => if y.1 then hitCount y.2 ℓ₀ else 0) +
            (frontiersBodyDraw T (d + 1) S W).mean (fun y => if y.1 then 0 else 1) := by
          rw [← Draw.mean_add]; unfold frontiersBodyDraw; simp only [hS, ↓reduceIte, Draw.mean_map, evalDraw_mean]
          have hdisj0 : Disjoint (leafKeys T W) (Log.keysOf ([] : Log O)) := by simp [Log.keysOf]
          refine EveryLeaf.evalMean_mono
            (EveryLeaf.and (commitTreeBody_everyLeaf_isHash T (d + 1) W [])
              (commitTreeBody_clean_fresh T hsep (d + 1) hinj hdisj0))
            fun ℓ_b k_top ⟨hi, hfresh⟩ => ?_
          simp only [hi, ↓reduceDIte]
          by_cases hcl : Clean H ℓ_b
          · have hlook : Log.lookup ℓ_b k_top.1 k_top.2 = none :=
              (Log.lookup_eq_none_iff_not_mem_keys ℓ_b _ _).mpr (hfresh hcl)
            simp only [hcl, decide_true, ↓reduceIte, add_zero, PAlgo.call, evalMean, hlook]
            refine ((O.dist k_top.1 k_top.2).mean_mono fun y _ => ?_).trans
              ((O.dist k_top.1 k_top.2).mean_const _).le
            rw [Log.keysOf_snoc]; convert not_disjoint_le_hitCount _ ℓ₀
          · simp only [hcl, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
            exact (evalMean.mono (PAlgo.call k_top.1 k_top.2) ℓ_b fun _ _ => by split_ifs <;> norm_num).trans
              (evalMean.const _ _ 1).le
        linarith [hstep, frontiersBodyDraw_hitCount_le T huni hsep (d + 1) S hinj ℓ₀,
          frontiersBodyDraw_not_ok_le T hHash hsep (d + 1) S W, hop1Err_nonneg H hMax (d + 1)]

private theorem hop2_frontiers_vs_sim {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (h₀ : Digest) (d : ℕ) (S : BitPath d → Prop) {W : BitPath d → Val} (hinj : Function.Injective W)
    (ℓ₀ : Log O) {β : Type} (D : Digest × (BitPath d → Option (MerkleProof Digest d)) → SimAlgo O β)
    (P : β → Prop) :
    |(frontiersDraw T h₀ d S W).mean (fun x =>
        evalMean (openSkeleton T d S W x.2.2) ℓ₀ (fun ℓ_pub out =>
          evalSimProb (D out) (ℓ_pub ++ x.2.1) (fun _ b => P b))) -
      evalSimProb (SimAlgo.ofPAlgo (simCommitTree T digestDraw d S W) >>= D) ℓ₀ (fun _ b => P b)| ≤
      treeCleanErr H hMax d +
      evalMean (simCommitTree T digestDraw d S W) ℓ₀ (fun ℓ_pub out =>
        evalSimMean (D out) ℓ_pub (fun ℓ' _ =>
          (frontiersBodyDraw T d S W).mean (fun y => if y.1 then hitCount y.2 ℓ' - hitCount y.2 ℓ_pub else 0))) := by
  let pSim := evalSimProb (SimAlgo.ofPAlgo (simCommitTree T digestDraw d S W) >>= D) ℓ₀ (fun _ b => P b)
  have hsim_eq : pSim = (simFrontiersDraw digestDraw h₀ d S).mean (fun t =>
      evalMean (openSkeleton T d S W t) ℓ₀ (fun ℓ_pub out => evalSimProb (D out) ℓ_pub (fun _ b => P b))) := by
    unfold pSim; rw [evalSimProb_bind, evalSimMean.ofPAlgo_eq, ← simFrontiersDraw_openSkeleton_eq T digestDraw h₀ d S W ℓ₀]
  let Full := (frontiersDraw T h₀ d S W).mean fun x =>
    evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ_pub out => evalSimProb (D out) (ℓ_pub ++ x.2.1) (fun _ b => P b)
  let Mid := (frontiersDraw T h₀ d S W).mean fun x =>
    if x.1 then evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ_pub out => evalSimProb (D out) ℓ_pub (fun _ b => P b)
    else evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ_pub out => evalSimProb (D out) (ℓ_pub ++ x.2.1) (fun _ b => P b)
  have hA : |Full - Mid| ≤
      evalMean (simCommitTree T digestDraw d S W) ℓ₀ (fun ℓ_pub out =>
        evalSimMean (D out) ℓ_pub (fun ℓ' _ =>
          (frontiersBodyDraw T d S W).mean (fun y => if y.1 then hitCount y.2 ℓ' - hitCount y.2 ℓ_pub else 0))) := by
    refine (abs_draw_mean_sub_le _ _ _).trans ?_
    refine le_trans (b := (frontiersDraw T h₀ d S W).mean (fun x =>
          if x.1 then evalMean (openSkeleton T d S W x.2.2) ℓ₀ (fun ℓ_pub out =>
            evalSimMean (D out) ℓ_pub (fun ℓ' _ => hitCount (Log.keysOf x.2.1) ℓ' - hitCount (Log.keysOf x.2.1) ℓ_pub))
          else 0)) ?_ ?_
    · refine (frontiersDraw T h₀ d S W).mean_mono fun x _ => ?_
      cases hok : x.1
      · simp
      · simp only [↓reduceIte]
        refine (abs_evalMean_sub_le _ _ _ _).trans (evalMean.mono _ _ fun ℓ_pub out => ?_)
        refine (evalSimProb_sub_le_hitCount (D out) (Log.keysOf x.2.1 \ Log.keysOf ℓ_pub)
          (Log.agreeOutside_append_sdiff ℓ_pub x.2.1) sdiff_disjoint P).trans
          (evalSimMean.mono_suffix (D out) ℓ_pub fun suf _ => ?_)
        rw [hitCount_append, hitCount_append]
        linarith [hitCount_mono (Finset.sdiff_subset (s := Log.keysOf x.2.1) (t := Log.keysOf ℓ_pub)) suf]
    · rw [frontiersDraw_eq_body_sim T huni hsep h₀ d S hinj
        (fun B t => evalMean (openSkeleton T d S W t) ℓ₀ (fun ℓ_pub out =>
          evalSimMean (D out) ℓ_pub (fun ℓ' _ => hitCount B ℓ' - hitCount B ℓ_pub)))]
      simp_rw [simFrontiersDraw_openSkeleton_eq T digestDraw h₀ d S W ℓ₀]
      rw [draw_mean_ite_evalMean]
      exact (evalMean.congr _ ℓ₀ fun ℓ_pub out => draw_mean_ite_evalSimMean ..).le
  have hB : |Mid - pSim| ≤ treeCleanErr H hMax d := by
    let c := (frontiersBodyDraw T d S W).prob (fun y => y.1 = true)
    let r := (frontiersDraw T h₀ d S W).mean fun x =>
      if x.1 then 0 else evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ_pub out => evalSimProb (D out) (ℓ_pub ++ x.2.1) (fun _ b => P b)
    have hMid_eq : Mid = c * pSim + r := by
      have hsplit : Mid = (frontiersDraw T h₀ d S W).mean (fun x =>
            if x.1 then evalMean (openSkeleton T d S W x.2.2) ℓ₀ (fun ℓ_pub out => evalSimProb (D out) ℓ_pub (fun _ b => P b)) else 0) + r := by
        rw [← Draw.mean_add]; exact (frontiersDraw T h₀ d S W).mean_congr fun x _ => by cases x.1 <;> simp
      rw [hsplit, frontiersDraw_eq_body_sim T huni hsep h₀ d S hinj
        (fun _ t => evalMean (openSkeleton T d S W t) ℓ₀ (fun ℓ_pub out => evalSimProb (D out) ℓ_pub (fun _ b => P b)))]
      simp only [← hsim_eq]; congr 1
      unfold c Draw.prob; rw [mul_comm, ← Draw.mean_scale]
      exact (frontiersBodyDraw T d S W).mean_congr fun y _ => by cases hy : y.1 <;> simp [hy]
    have hr0 : 0 ≤ r := (frontiersDraw T h₀ d S W).mean_nonneg fun x _ => by
      cases x.1
      · exact (evalMean_unit _ _ _ fun _ _ => ⟨evalSimProb_nonneg _ _ _, evalSimProb_le_one _ _ _⟩).1
      · exact le_rfl
    have hr : r ≤ treeCleanErr H hMax d :=
      ((frontiersDraw T h₀ d S W).mean_mono fun x _ => by
        cases x.1
        · exact (evalMean_unit _ _ _ fun _ _ => ⟨evalSimProb_nonneg _ _ _, evalSimProb_le_one _ _ _⟩).2
        · exact le_rfl).trans (frontiersDraw_not_ok_le T huni hHash hsep h₀ d S hinj)
    have hc : 1 - c ≤ treeCleanErr H hMax d := by
      have hconv : 1 - c = (frontiersBodyDraw T d S W).mean (fun y => if y.1 then 0 else 1) := by
        unfold c Draw.prob; rw [← (frontiersBodyDraw T d S W).mean_const 1, ← Draw.mean_sub]
        exact (frontiersBodyDraw T d S W).mean_congr fun y _ => by cases hy : y.1 <;> simp [hy]
      rw [hconv]; exact frontiersBodyDraw_not_ok_le T hHash hsep d S W
    rw [hMid_eq]
    exact abs_clean_mix_sub_le (evalSimProb_nonneg _ _ _) (evalSimProb_le_one _ _ _) hr0 hr hc
      ((frontiersBodyDraw T d S W).prob_le_one _)
  linarith [abs_sub_le Full Mid pSim]

theorem nodeEntryCount_le_freshCount {H : DigestHash O Digest} (T : TreeSpec H Val)
    (ℓ : Log O) : nodeEntryCount T ℓ ≤ Log.freshCount T.nodeIdx ℓ := by
  induction ℓ with
  | nil => simp [nodeEntryCount, Log.freshCount]
  | cons e rest ih =>
      unfold nodeEntryCount Log.freshCount at ih ⊢; simp only [List.filter_cons]
      by_cases hn : IsNodeEntry T e
      · rcases hn with ⟨hL, hR, hke⟩
        have hi : e.idx = T.nodeIdx := congrArg Sigma.fst hke
        simp [show IsNodeEntry T e from ⟨hL, hR, hke⟩, hi]; omega
      · by_cases hi : e.idx = T.nodeIdx <;> simp [hn, hi] <;> omega

private theorem merkle_commit_hiding_sim_pointwise {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) (S : BitPath d → Prop) (W openedVal : BitPath d → Val)
    (hopen : ∀ p, S p → W p = openedVal p) (hinj : Function.Injective W)
    (ℓ₀ : Log O) (D : Digest × (BitPath d → Option (MerkleProof Digest d)) → SimAlgo O Bool) :
    |evalSimProb (SimAlgo.ofPAlgo (commitTree T d W) >>= fun r => D (r.1, restrictOpenings S r.2))
        ℓ₀ (fun _ b => b = true) -
      evalSimProb (SimAlgo.ofPAlgo (simCommitTree T digestDraw d S openedVal) >>= D)
        ℓ₀ (fun _ b => b = true)| ≤
      treeHidingErr H hMax d +
      (hitCount (unopenedLeafKeys T S W) ℓ₀ +
        (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax) +
      evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ_pub out =>
        evalSimMean (D out) ℓ_pub (fun ℓ' _ =>
          (hitCount (unopenedLeafKeys T S W) ℓ' - hitCount (unopenedLeafKeys T S W) ℓ_pub) +
          ((nodeEntryCount T ℓ' : ℝ) - (nodeEntryCount T ℓ_pub : ℝ)) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax)) := by
  obtain ⟨h₀, _⟩ := digestDraw.support_nonempty
  have hh1 := hop1_commitTree_vs_frontiers T huni hHash hsep h₀ d S hinj ℓ₀ D (· = true)
  have hh2 := hop2_frontiers_vs_sim T huni hHash hsep h₀ d S hinj ℓ₀ D (· = true)
  rw [simCommitTree_congr_opened T digestDraw S hopen] at hh2
  have htri := abs_sub_le
    (evalSimProb (SimAlgo.ofPAlgo (commitTree T d W) >>= fun r => D (r.1, restrictOpenings S r.2)) ℓ₀ (fun _ b => b = true))
    ((frontiersDraw T h₀ d S W).mean (fun x =>
      evalMean (openSkeleton T d S W x.2.2) ℓ₀ (fun ℓ_pub out =>
        evalSimProb (D out) (ℓ_pub ++ x.2.1) (fun _ b => b = true))))
    (evalSimProb (SimAlgo.ofPAlgo (simCommitTree T digestDraw d S openedVal) >>= D) ℓ₀ (fun _ b => b = true))
  have hpost :
      evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ_pub out =>
        evalSimMean (D out) ℓ_pub (fun ℓ' _ =>
          (frontiersBodyDraw T d S W).mean (fun y => if y.1 then hitCount y.2 ℓ' - hitCount y.2 ℓ_pub else 0))) ≤
      evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ_pub out =>
        evalSimMean (D out) ℓ_pub (fun ℓ' _ =>
          (hitCount (unopenedLeafKeys T S W) ℓ' - hitCount (unopenedLeafKeys T S W) ℓ_pub) +
          ((nodeEntryCount T ℓ' : ℝ) - (nodeEntryCount T ℓ_pub : ℝ)) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax)) := by
    refine evalMean.mono _ ℓ₀ fun ℓ_pub out => evalSimMean.mono_suffix (D out) ℓ_pub fun suf _ => ?_
    rw [frontiersBodyDraw_hitCount_sub_eq, hitCount_append, nodeEntryCount_append]; push_cast
    linarith [frontiersBodyDraw_hitCount_le T huni hsep d S hinj suf]
  unfold treeHidingErr; linarith

/-- **Adaptive Binary Merkle Tree Hiding for Programmable Continuations (`merkle_commit_hiding_sim`).** -/
theorem merkle_commit_hiding_sim {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    {Ω : Type} (d_W : Draw Ω) (d : ℕ) (S : BitPath d → Prop)
    (W : Ω → BitPath d → Val) (openedVal : BitPath d → Val)
    (hopen : ∀ u ∈ d_W.support, ∀ p, S p → W u p = openedVal p)
    (hinj : ∀ u ∈ d_W.support, Function.Injective (W u))
    (εLeaf : ℝ)
    (hleaf : ∀ x : O.In T.leafIdx,
      d_W.prob (fun u => ∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (W u p) = x) ≤ εLeaf)
    (ℓ₀ : Log O) (D : Digest × (BitPath d → Option (MerkleProof Digest d)) → SimAlgo O Bool) :
    |d_W.mean (fun u =>
        evalSimProb (SimAlgo.ofPAlgo (commitTree T d (W u)) >>= fun r => D (r.1, restrictOpenings S r.2))
          ℓ₀ (fun _ b => b = true)) -
      evalSimProb (SimAlgo.ofPAlgo (simCommitTree T digestDraw d S openedVal) >>= D)
        ℓ₀ (fun _ b => b = true)| ≤
      treeHidingErr H hMax d +
      totalWork (merkleWorkRate T d εLeaf) ℓ₀ +
      evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ_pub out =>
        evalSimMean (D out) ℓ_pub (fun ℓ' _ =>
          totalWork (merkleWorkRate T d εLeaf) ℓ' - totalWork (merkleWorkRate T d εLeaf) ℓ_pub)) := by
  have hwork_suf : ∀ suf : Log O,
      d_W.mean (fun u => hitCount (unopenedLeafKeys T S (W u)) suf) +
      (nodeEntryCount T suf : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax ≤
      totalWork (merkleWorkRate T d εLeaf) suf := by
    intro suf
    have hleaf_suf : d_W.mean (fun u => hitCount (unopenedLeafKeys T S (W u)) suf) ≤
        totalWork (fun i => if i = T.leafIdx then εLeaf else 0) suf := by
      refine draw_mean_hitCount_le d_W (fun u => unopenedLeafKeys T S (W u))
        (fun i => if i = T.leafIdx then εLeaf else 0) (fun i x => ?_) suf
      by_cases hi : i = T.leafIdx
      · subst hi; simp only [↓reduceIte]
        refine (d_W.mean_congr fun u _ => ?_).trans_le (hleaf x)
        have hiff : (⟨T.leafIdx, x⟩ : Oracles.Key O) ∈ unopenedLeafKeys T S (W u) ↔
            ∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (W u p) = x := by
          simp only [unopenedLeafKeys, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        by_cases h : ∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (W u p) = x <;> simp [hiff, h]
      · simp only [hi, ↓reduceIte]; unfold Draw.prob
        refine ((d_W.mean_congr fun u _ => ?_).trans (d_W.mean_const 0)).le
        have hnot : (⟨i, x⟩ : Oracles.Key O) ∉ unopenedLeafKeys T S (W u) := by
          simp only [unopenedLeafKeys, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, not_exists, not_and]
          intro p _ heq; exact hi (congrArg Sigma.fst heq).symm
        simp [hnot]
    have hnode_suf : (nodeEntryCount T suf : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax ≤
        totalWork (fun i => if i = T.nodeIdx then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0) suf := by
      rw [totalWork_indicator_eq_freshCount]
      have hfc : (nodeEntryCount T suf : ℝ) ≤ (Log.freshCount T.nodeIdx suf : ℝ) := by
        exact_mod_cast nodeEntryCount_le_freshCount T suf
      linarith [mul_le_mul_of_nonneg_right hfc (mul_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ d - 1)) H.pMax_nonneg)]
    have htot_split : totalWork (merkleWorkRate T d εLeaf) suf =
        totalWork (fun i => if i = T.leafIdx then εLeaf else 0) suf +
        totalWork (fun i => if i = T.nodeIdx then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0) suf := by
      clear hleaf_suf hnode_suf
      induction suf with
      | nil => simp [totalWork]
      | cons _ _ ihs => simp only [totalWork, merkleWorkRate, List.map_cons, List.sum_cons] at ihs ⊢; linarith
    linarith
  have h1 : |d_W.mean (fun u =>
        evalSimProb (SimAlgo.ofPAlgo (commitTree T d (W u)) >>= fun r => D (r.1, restrictOpenings S r.2))
          ℓ₀ (fun _ b => b = true)) -
      evalSimProb (SimAlgo.ofPAlgo (simCommitTree T digestDraw d S openedVal) >>= D) ℓ₀ (fun _ b => b = true)| ≤
      d_W.mean (fun u =>
        treeHidingErr H hMax d +
        (hitCount (unopenedLeafKeys T S (W u)) ℓ₀ +
          (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax) +
        evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ_pub out =>
          evalSimMean (D out) ℓ_pub (fun ℓ' _ =>
            (hitCount (unopenedLeafKeys T S (W u)) ℓ' - hitCount (unopenedLeafKeys T S (W u)) ℓ_pub) +
            ((nodeEntryCount T ℓ' : ℝ) - (nodeEntryCount T ℓ_pub : ℝ)) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax))) := by
    rw [← d_W.mean_const (evalSimProb _ _ _), ← d_W.mean_sub]
    exact (d_W.abs_mean_le _).trans (d_W.mean_mono fun u hu =>
      merkle_commit_hiding_sim_pointwise T huni hHash hsep d S (W u) openedVal (hopen u hu) (hinj u hu) ℓ₀ D)
  refine h1.trans ?_
  rw [d_W.mean_add, d_W.mean_add, d_W.mean_const, d_W.mean_add, d_W.mean_const, draw_mean_evalMean_comm]
  have hpost : evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ_pub out =>
        d_W.mean (fun u => evalSimMean (D out) ℓ_pub (fun ℓ' _ =>
          (hitCount (unopenedLeafKeys T S (W u)) ℓ' - hitCount (unopenedLeafKeys T S (W u)) ℓ_pub) +
          ((nodeEntryCount T ℓ' : ℝ) - (nodeEntryCount T ℓ_pub : ℝ)) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax))) ≤
      evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ_pub out =>
        evalSimMean (D out) ℓ_pub (fun ℓ' _ =>
          totalWork (merkleWorkRate T d εLeaf) ℓ' - totalWork (merkleWorkRate T d εLeaf) ℓ_pub)) := by
    refine evalMean.mono _ ℓ₀ fun ℓ_pub out => ?_
    rw [draw_mean_evalSimMean_comm]
    refine evalSimMean.mono_suffix (D out) ℓ_pub fun suf _ => ?_
    rw [totalWork_sub_append, d_W.mean_add, d_W.mean_const]
    have hsub1 : ∀ u, hitCount (unopenedLeafKeys T S (W u)) (ℓ_pub ++ suf) -
        hitCount (unopenedLeafKeys T S (W u)) ℓ_pub = hitCount (unopenedLeafKeys T S (W u)) suf :=
      fun u => by rw [hitCount_append]; ring
    simp only [hsub1, nodeEntryCount_append, Nat.cast_add, add_sub_cancel_left]
    exact hwork_suf suf
  linarith [hwork_suf ℓ₀]

/-- **Adaptive Binary Merkle Tree Hiding (`merkle_commit_hiding`).** -/
theorem merkle_commit_hiding {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    {Ω : Type} (d_W : Draw Ω) (d : ℕ) (S : BitPath d → Prop)
    (W : Ω → BitPath d → Val) (openedVal : BitPath d → Val)
    (hopen : ∀ u ∈ d_W.support, ∀ p, S p → W u p = openedVal p)
    (hinj : ∀ u ∈ d_W.support, Function.Injective (W u))
    (εLeaf : ℝ)
    (hleaf : ∀ x : O.In T.leafIdx,
      d_W.prob (fun u => ∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (W u p) = x) ≤ εLeaf)
    (ℓ₀ : Log O) (D : Digest × (BitPath d → Option (MerkleProof Digest d)) → PAlgo O Bool) :
    |d_W.mean (fun u =>
        evalProb (commitTree T d (W u) >>= fun r => D (r.1, restrictOpenings S r.2))
          ℓ₀ (fun _ b => b = true)) -
      evalProb (simCommitTree T digestDraw d S openedVal >>= D) ℓ₀ (fun _ b => b = true)| ≤
      treeHidingErr H hMax d +
      totalWork (merkleWorkRate T d εLeaf) ℓ₀ +
      postWorkFrom (merkleWorkRate T d εLeaf)
        (SimAlgo.ofPAlgo (simCommitTree T digestDraw d S openedVal)) ℓ₀ D := by
  have h := merkle_commit_hiding_sim T huni hHash hsep d_W d S W openedVal hopen hinj εLeaf hleaf
    ℓ₀ (fun out => SimAlgo.ofPAlgo (D out))
  have hp : evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ_pub out =>
        evalSimMean (SimAlgo.ofPAlgo (D out)) ℓ_pub (fun ℓ' _ =>
          totalWork (merkleWorkRate T d εLeaf) ℓ' - totalWork (merkleWorkRate T d εLeaf) ℓ_pub)) =
      postWorkFrom (merkleWorkRate T d εLeaf)
        (SimAlgo.ofPAlgo (simCommitTree T digestDraw d S openedVal)) ℓ₀ D := by
    unfold postWorkFrom; rw [evalSimMean.ofPAlgo_eq]
    exact evalMean.congr _ ℓ₀ fun _ _ => evalSimMean.ofPAlgo_eq _ _ _
  simpa only [← SimAlgo.ofPAlgo_bind, evalSimProb_ofPAlgo, hp] using h

/-- **Root-Hit Bound on Leaf-Disjoint Pre-Logs (`commitTree_root_in_set_le`).** -/
theorem commitTree_root_in_set_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    (ℓ₀ : Log O) (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ₀))
    (R_bad : Finset Digest) :
    evalProb (commitTree T d W) ℓ₀ (fun _ res => res.1 ∈ R_bad) ≤
      2 * treeCleanErr H hMax d +
      (R_bad.card : ℝ) * H.pMax +
      (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
  have hdisj0 : Disjoint (leafKeys T W) (Log.keysOf ([] : Log O)) := by simp [Log.keysOf]
  have hdec := (le_abs_self _).trans (evalMean_decouple (commitTree T d W)
    (fun _ res => @ite ℝ (res.1 ∈ R_bad) (Classical.propDecidable _) 1 0)
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num) ℓ₀)
  have hroot_empty : evalProb (commitTree T d W) [] (fun _ res => res.1 ∈ R_bad) ≤
      treeCleanErr H hMax d + (R_bad.card : ℝ) * H.pMax := by
    have hsplit : evalProb (commitTree T d W) [] (fun _ res => res.1 ∈ R_bad) ≤
        evalProb (commitTree T d W) [] (fun ℓ' _ => ¬ Clean H ℓ') +
        ∑ h₀ ∈ R_bad, evalProb (commitTree T d W) [] (fun ℓ' res => Clean H ℓ' ∧ res.1 = h₀) := by
      unfold evalProb; rw [evalMean_finset_sum, ← evalMean.add]
      refine evalMean.mono _ [] fun ℓ' res => ?_; dsimp only
      have hnn : 0 ≤ ∑ h₀ ∈ R_bad, @ite ℝ (Clean H ℓ' ∧ res.1 = h₀) (Classical.propDecidable _) 1 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      by_cases hcl : Clean H ℓ'
      · have hnot : (@ite ℝ (¬ Clean H ℓ') (Classical.propDecidable _) 1 0) = 0 := by simp [hcl]
        by_cases hmem : res.1 ∈ R_bad
        · have hle : (@ite ℝ (Clean H ℓ' ∧ res.1 = res.1) (Classical.propDecidable _) 1 0) ≤
              ∑ h₀ ∈ R_bad, @ite ℝ (Clean H ℓ' ∧ res.1 = h₀) (Classical.propDecidable _) 1 0 :=
            Finset.single_le_sum (f := fun h₀ => @ite ℝ (Clean H ℓ' ∧ res.1 = h₀) (Classical.propDecidable _) 1 0)
              (fun _ _ => by split_ifs <;> norm_num) hmem
          have hone : (@ite ℝ (Clean H ℓ' ∧ res.1 = res.1) (Classical.propDecidable _) 1 0) = 1 := by simp [hcl]
          have hlhs : (@ite ℝ (res.1 ∈ R_bad) (Classical.propDecidable _) 1 0) = 1 := by simp [hmem]
          linarith
        · have hlhs : (@ite ℝ (res.1 ∈ R_bad) (Classical.propDecidable _) 1 0) = 0 := by simp [hmem]
          linarith
      · have hnot : (@ite ℝ (¬ Clean H ℓ') (Classical.propDecidable _) 1 0) = 1 := by simp [hcl]
        have hlhs : (@ite ℝ (res.1 ∈ R_bad) (Classical.propDecidable _) 1 0) ≤ 1 := by split_ifs <;> norm_num
        linarith
    have hsum_le : ∑ h₀ ∈ R_bad, evalProb (commitTree T d W) [] (fun ℓ' res => Clean H ℓ' ∧ res.1 = h₀) ≤
        (R_bad.card : ℝ) * H.pMax := by
      calc _ ≤ ∑ _h₀ ∈ R_bad, H.pMax := Finset.sum_le_sum fun h₀ _ => commitTree_clean_root_prob_le T huni hsep d hinj hdisj0 h₀
        _ = (R_bad.card : ℝ) * H.pMax := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith [commitTree_not_clean_le T hHash hsep d W]
  have hcol_empty : evalProb (commitTree T d W) [] (fun ℓ_p _ => ¬ Disjoint (Log.keysOf ℓ_p) (Log.keysOf ℓ₀)) ≤
      treeCleanErr H hMax d + (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
    have hsplit : evalProb (commitTree T d W) [] (fun ℓ_p _ => ¬ Disjoint (Log.keysOf ℓ_p) (Log.keysOf ℓ₀)) ≤
        evalProb (commitTree T d W) [] (fun ℓ_p _ => ¬ Clean H ℓ_p) +
        evalMean (commitTree T d W) [] (fun ℓ_p _ => if Clean H ℓ_p then hitCount (Log.keysOf ℓ_p) ℓ₀ else 0) := by
      unfold evalProb; rw [← evalMean.add]; refine evalMean.mono _ [] fun ℓ_p _ => ?_
      by_cases hcl : Clean H ℓ_p
      · simp only [hcl, not_true_eq_false, ↓reduceIte, zero_add]; convert not_disjoint_le_hitCount (Log.keysOf ℓ_p) ℓ₀
      · simp only [hcl, not_false_eq_true, ↓reduceIte, add_zero]; split_ifs <;> norm_num
    have hhit_le : evalMean (commitTree T d W) [] (fun ℓ_p _ => if Clean H ℓ_p then hitCount (Log.keysOf ℓ_p) ℓ₀ else 0) ≤
        (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
      clear hsplit hroot_empty hdec
      induction ℓ₀ with
      | nil => simp [hitCount, nodeEntryCount, evalMean.const]
      | cons e rest ih0 =>
          have hdisj_head : Log.entryKey e ∉ leafKeys T W := fun hmem =>
            Finset.disjoint_left.mp hdisj hmem (by simp [Log.keysOf])
          have hdisj_rest : Disjoint (leafKeys T W) (Log.keysOf rest) :=
            Finset.disjoint_of_subset_right (by intro k hk; simp [Log.keysOf] at hk ⊢; exact Or.inr hk) hdisj
          have hcons_eq : evalMean (commitTree T d W) [] (fun ℓ_p _ => if Clean H ℓ_p then hitCount (Log.keysOf ℓ_p) (e :: rest) else 0) =
              evalProb (commitTree T d W) [] (fun ℓ_p _ => Clean H ℓ_p ∧ Log.entryKey e ∈ Log.keysOf ℓ_p \ Log.keysOf ([] : Log O)) +
              evalMean (commitTree T d W) [] (fun ℓ_p _ => if Clean H ℓ_p then hitCount (Log.keysOf ℓ_p) rest else 0) := by
            unfold evalProb; rw [← evalMean.add]
            refine evalMean.congr _ [] fun ℓ_p _ => by
              by_cases hcl : Clean H ℓ_p
              · by_cases he : Log.entryKey e ∈ Log.keysOf ℓ_p <;> simp [hcl, hitCount, Log.keysOf]
              · simp [hcl]
          have hnc : (nodeEntryCount T (e :: rest) : ℝ) =
              (if IsNodeKey T (Log.entryKey e) then (1 : ℝ) else 0) + (nodeEntryCount T rest : ℝ) := by
            unfold nodeEntryCount IsNodeEntry; simp only [List.filter_cons]
            by_cases hn : IsNodeKey T (Log.entryKey e) <;> simp [hn]; ring
          have hhead := commitTree_clean_nonleaf_hit_le T huni hsep d hinj hdisj0 hdisj_head
          rw [hcons_eq, hnc]; have := ih0 hdisj_rest
          by_cases hn : IsNodeKey T (Log.entryKey e) <;> simp only [hn, ↓reduceIte] at hhead ⊢ <;> linarith
    linarith [commitTree_not_clean_le T hHash hsep d W]
  change evalMean (commitTree T d W) ℓ₀ _ ≤ _
  linarith [show evalProb (commitTree T d W) [] (fun _ res => res.1 ∈ R_bad) =
    evalMean (commitTree T d W) [] (fun _ res => @ite ℝ (res.1 ∈ R_bad) (Classical.propDecidable _) 1 0) from rfl]

/-! ## 6. Key-Disjoint Multi-Stage Merkle Chain Hiding (`MerkleChain`) -/

private theorem freshCount_eq_zero_of_forall_ne (i : O.Idx) {ℓ : Log O}
    (h : ∀ e ∈ ℓ, e.idx ≠ i) : Log.freshCount i ℓ = 0 := by
  induction ℓ with
  | nil => rfl
  | cons e rest ih =>
      unfold Log.freshCount at ih ⊢
      simp [h e List.mem_cons_self, ih fun e' he' => h e' (List.mem_cons_of_mem e he')]

private theorem freshCount_node_le_of_shape {H : DigestHash O Digest} (T : TreeSpec H Val)
    (hneq : T.leafIdx ≠ T.nodeIdx) {d : ℕ} (W : BitPath d → Val) {ℓ : Log O}
    (hshape : ∀ e ∈ ℓ, Log.entryKey e ∈ leafKeys T W ∨ IsNodeEntry T e) :
    Log.freshCount T.nodeIdx ℓ ≤ nodeEntryCount T ℓ := by
  induction ℓ with
  | nil => simp [Log.freshCount, nodeEntryCount]
  | cons e rest ih =>
      have hrest := ih fun e' he' => hshape e' (List.mem_cons_of_mem e he')
      unfold Log.freshCount nodeEntryCount at hrest ⊢; simp only [List.filter_cons]
      by_cases hi : e.idx = T.nodeIdx
      · have hn : IsNodeEntry T e :=
          (hshape e List.mem_cons_self).resolve_left fun hL => hneq ((mem_leafKeys_idx hL).symm.trans hi)
        simp [hi, hn]; omega
      · by_cases hn : IsNodeEntry T e <;> simp [hi, hn] <;> omega

private theorem evalSimMean_mono_onlyIdx {α : Type} {P : O.Idx → Prop} {s : SimAlgo O α}
    (honly : s.OnlyIdx P) (ℓ : Log O) {f g : Log O → α → ℝ}
    (h : ∀ suf a, (∀ e ∈ suf, P e.idx) → f (ℓ ++ suf) a ≤ g (ℓ ++ suf) a) :
    evalSimMean s ℓ f ≤ evalSimMean s ℓ g := by
  rw [evalSimMean_congr_onlyIdx honly ℓ (g := fun ℓ' a => min (f ℓ' a) (g ℓ' a))
    fun suf a hs => (min_eq_left (h suf a hs)).symm]
  exact evalSimMean.mono _ _ fun _ _ => min_le_right _ _

/-- Sequential multi-stage Merkle commitment chain interleaved with disjoint auxiliary `SimAlgo`
steps (such as chained `.fs` programming and sequential PoW `grindSimFrom`). -/
inductive MerkleChain {O : Oracles} {Digest : Type} (H : DigestHash O Digest) :
    Type → Type → Type 1 where
  | nil {St : Type} : MerkleChain H St St
  | cons {St Mid FinSt Val : Type}
      (T : TreeSpec H Val) (d : ℕ)
      (S : BitPath d → Prop) (W openedVal : BitPath d → Val)
      (aux : St → Digest × (BitPath d → Option (MerkleProof Digest d)) → SimAlgo O Mid)
      (rest : MerkleChain H Mid FinSt) :
      MerkleChain H St FinSt

namespace MerkleChain

variable {H : DigestHash O Digest}

def toReal : ∀ {St FinSt : Type}, MerkleChain H St FinSt → St → SimAlgo O FinSt
  | _, _, .nil, st => pure st
  | _, _, .cons T d S W _ aux rest, st => do
      let r ← SimAlgo.ofPAlgo (commitTree T d W)
      let mid ← aux st (r.1, restrictOpenings S r.2)
      rest.toReal mid

def toSim (digestDraw : Draw Digest) :
    ∀ {St FinSt : Type}, MerkleChain H St FinSt → St → SimAlgo O FinSt
  | _, _, .nil, st => pure st
  | _, _, .cons T d S _ openedVal aux rest, st => do
      let out ← SimAlgo.ofPAlgo (simCommitTree T digestDraw d S openedVal)
      let mid ← aux st out
      rest.toSim digestDraw mid

def toFrontiersSim (h₀ : Digest) :
    ∀ {St FinSt : Type}, MerkleChain H St FinSt → St → SimAlgo O (Bool × Log O × FinSt)
  | _, _, .nil, st => pure (true, [], st)
  | _, _, .cons T d S W _ aux rest, st => do
      let x ← SimAlgo.draw (frontiersDraw T h₀ d S W)
      let out ← SimAlgo.ofPAlgo (openSkeleton T d S W x.2.2)
      let mid ← aux st out
      let r ← rest.toFrontiersSim h₀ mid
      pure (x.1 && r.1, x.2.1 ++ r.2.1, r.2.2)

/-- Union of leaf oracle keys across all stages in the chain. -/
def allLeafKeys : ∀ {St FinSt : Type}, MerkleChain H St FinSt → Finset (Oracles.Key O)
  | _, _, .nil => ∅
  | _, _, .cons T _ _ W _ _ rest => leafKeys T W ∪ rest.allLeafKeys

/-- Union of unopened leaf oracle keys across all stages in the chain. -/
def allUnopenedKeys : ∀ {St FinSt : Type}, MerkleChain H St FinSt → Finset (Oracles.Key O)
  | _, _, .nil => ∅
  | _, _, .cons T _ S W _ _ rest => unopenedLeafKeys T S W ∪ rest.allUnopenedKeys

def totalNodes : ∀ {St FinSt : Type}, MerkleChain H St FinSt → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ d _ _ _ _ rest => (2 ^ d - 1) + rest.totalNodes

def sumTreeCleanErr (hMax : ℕ) : ∀ {St FinSt : Type}, MerkleChain H St FinSt → ℝ
  | _, _, .nil => 0
  | _, _, .cons _ d _ _ _ _ rest => treeCleanErr H hMax d + rest.sumTreeCleanErr hMax

def chainHop1Err (hMax : ℕ) : ∀ {St FinSt : Type}, MerkleChain H St FinSt → ℝ
  | _, _, .nil => 0
  | _, _, .cons _ d _ _ _ _ rest =>
      (2 * treeCleanErr H hMax d + hop1Err H hMax d) +
      3 * ((2 ^ d - 1 : ℕ) : ℝ) * (rest.totalNodes : ℝ) * H.pMax +
      rest.chainHop1Err hMax

def chainStatErr (hMax : ℕ) {St FinSt : Type} (c : MerkleChain H St FinSt) : ℝ :=
  c.chainHop1Err hMax + c.sumTreeCleanErr hMax

def leafHitCount : ∀ {St FinSt : Type}, MerkleChain H St FinSt → Log O → ℝ
  | _, _, .nil, _ => 0
  | _, _, .cons T _ S W _ _ rest, ℓ => hitCount (unopenedLeafKeys T S W) ℓ + rest.leafHitCount ℓ

def cleanProb : ∀ {St FinSt : Type}, MerkleChain H St FinSt → ℝ
  | _, _, .nil => 1
  | _, _, .cons T d S W _ _ rest =>
      (frontiersBodyDraw T d S W).prob (fun y => y.1 = true) * rest.cleanProb

/-- Structural validity of a multi-stage `MerkleChain`:
requires only **key-level** leaf disjointness `Disjoint (leafKeys T W) rest.allLeafKeys`,
allowing all stages to share a single `.base .leaf` oracle (e.g., via stage-tagged leaf values)! -/
def Valid (IsAuxIdx : O.Idx → Prop) (nodeIdx : O.Idx) :
    ∀ {St FinSt : Type}, MerkleChain H St FinSt → Prop
  | _, _, .nil => True
  | _, _, .cons T _ S W openedVal aux rest =>
      T.nodeIdx = nodeIdx ∧
      ¬ IsAuxIdx T.leafIdx ∧
      T.leafIdx ≠ nodeIdx ∧
      Disjoint (leafKeys T W) rest.allLeafKeys ∧
      (∀ p, S p → W p = openedVal p) ∧
      Function.Injective W ∧
      (∀ st out, (aux st out).OnlyIdx IsAuxIdx) ∧
      rest.Valid IsAuxIdx nodeIdx

private theorem hsep_of_ne {Val : Type} {T : TreeSpec H Val} (hne : T.leafIdx ≠ T.nodeIdx) :
    ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩ := by
  intro _ _ _ heq; exact hne (congrArg Sigma.fst heq)

theorem leafHitCount_nonneg {St FinSt : Type} (c : MerkleChain H St FinSt) (ℓ : Log O) :
    0 ≤ c.leafHitCount ℓ := by
  induction c with
  | nil => simp [leafHitCount]
  | cons T' _ S' W' _ _ _ ih =>
      simp only [leafHitCount]
      linarith [hitCount_nonneg (unopenedLeafKeys T' S' W') ℓ]

theorem leafHitCount_append {St FinSt : Type} (c : MerkleChain H St FinSt) (ℓ₁ ℓ₂ : Log O) :
    c.leafHitCount (ℓ₁ ++ ℓ₂) = c.leafHitCount ℓ₁ + c.leafHitCount ℓ₂ := by
  induction c with
  | nil => simp [leafHitCount]
  | cons _ _ _ _ _ _ _ ih => simp only [leafHitCount, hitCount_append, ih]; ring

/-- When stages are pairwise key-disjoint (`Valid`), `c.leafHitCount ℓ` equals `hitCount c.allUnopenedKeys ℓ`! -/
theorem leafHitCount_eq_hitCount_allUnopened {IsAuxIdx : O.Idx → Prop} {nodeIdx : O.Idx}
    {St FinSt : Type} (c : MerkleChain H St FinSt) (hv : c.Valid IsAuxIdx nodeIdx) (ℓ : Log O) :
    c.leafHitCount ℓ = hitCount c.allUnopenedKeys ℓ := by
  have hsub : ∀ {St' FinSt' : Type} (c' : MerkleChain H St' FinSt'),
      c'.allUnopenedKeys ⊆ c'.allLeafKeys := by
    intro _ _ c'
    induction c' with
    | nil => exact Finset.Subset.refl _
    | cons T _ S W _ _ _ ihs =>
        exact Finset.union_subset_union (unopenedLeafKeys_subset_leafKeys T S W) ihs
  induction c with
  | nil => simp [leafHitCount, allUnopenedKeys, hitCount_empty]
  | cons T _ S W _ _ rest ih =>
      rcases hv with ⟨_, _, _, hdisj, _, _, _, hrest⟩
      simp only [leafHitCount, allUnopenedKeys]
      rw [ih hrest]
      exact hitCount_disjoint_union
        (hdisj.mono (unopenedLeafKeys_subset_leafKeys T S W) (hsub rest)) ℓ

private theorem allLeafKeys_valid {IsAuxIdx : O.Idx → Prop} {nodeIdx : O.Idx}
    {St FinSt : Type} (c : MerkleChain H St FinSt) (hv : c.Valid IsAuxIdx nodeIdx) :
    ∀ k ∈ c.allLeafKeys, ¬ IsAuxIdx k.1 ∧ k.1 ≠ nodeIdx := by
  induction c with
  | nil => intro _ hk; simp [allLeafKeys] at hk
  | cons T _ _ W _ _ rest ih =>
      rcases hv with ⟨_, ha, hne, _, _, _, _, hrest⟩
      intro k hk
      rcases Finset.mem_union.mp hk with hL | hr
      · rw [mem_leafKeys_fst hL]; exact ⟨ha, hne⟩
      · exact ih hrest k hr

private theorem leafHitCount_eq_zero_of_disj {St FinSt : Type} (c : MerkleChain H St FinSt)
    {ℓ : Log O} (h : ∀ e ∈ ℓ, Log.entryKey e ∉ c.allLeafKeys) : c.leafHitCount ℓ = 0 := by
  induction c with
  | nil => rfl
  | cons T _ S W _ _ rest ih =>
      simp only [leafHitCount]
      have h0 : hitCount (unopenedLeafKeys T S W) ℓ = 0 :=
        hitCount_eq_zero_of_disj fun e he hmem =>
          h e he (Finset.mem_union_left _ (unopenedLeafKeys_subset_leafKeys T S W hmem))
      have hr : rest.leafHitCount ℓ = 0 :=
        ih fun e he hmem => h e he (Finset.mem_union_right _ hmem)
      rw [h0, hr, add_zero]

private theorem cleanProb_nonneg {St FinSt : Type} (c : MerkleChain H St FinSt) :
    0 ≤ c.cleanProb := by
  induction c with
  | nil => norm_num [cleanProb]
  | cons T d S W _ _ _ ih =>
      exact mul_nonneg ((frontiersBodyDraw T d S W).prob_nonneg _) ih

private theorem cleanProb_le_one {St FinSt : Type} (c : MerkleChain H St FinSt) :
    c.cleanProb ≤ 1 := by
  induction c with
  | nil => norm_num [cleanProb]
  | cons T d S W _ _ rest ih =>
      have h1 := (frontiersBodyDraw T d S W).prob_le_one (fun y => y.1 = true)
      have h0 := (frontiersBodyDraw T d S W).prob_nonneg (fun y => y.1 = true)
      have h2 := cleanProb_nonneg rest
      simp only [cleanProb]; nlinarith

private theorem one_sub_cleanProb_le {hMax : ℕ}
    (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    {IsAuxIdx : O.Idx → Prop} {nodeIdx : O.Idx}
    {St FinSt : Type} (c : MerkleChain H St FinSt) (hv : c.Valid IsAuxIdx nodeIdx) :
    1 - c.cleanProb ≤ c.sumTreeCleanErr hMax := by
  induction c with
  | nil => simp [cleanProb, sumTreeCleanErr]
  | cons T d S W _ _ rest ih =>
      rcases hv with ⟨hnode, _, hne, _, _, _, _, hrest⟩
      have hsep := hsep_of_ne (hnode ▸ hne)
      have hp1 : 1 - (frontiersBodyDraw T d S W).prob (fun y => y.1 = true) ≤ treeCleanErr H hMax d := by
        have hnot := frontiersBodyDraw_not_ok_le T hHash hsep d S W
        have heq : 1 - (frontiersBodyDraw T d S W).prob (fun y => y.1 = true) =
            (frontiersBodyDraw T d S W).mean (fun y => if y.1 then 0 else 1) := by
          unfold Draw.prob
          rw [← (frontiersBodyDraw T d S W).mean_const 1, ← Draw.mean_sub]
          exact (frontiersBodyDraw T d S W).mean_congr fun y _ => by cases hy : y.1 <;> simp [hy]
        linarith
      have hih := ih hrest
      have hp0 := (frontiersBodyDraw T d S W).prob_nonneg (fun y => y.1 = true)
      have hple := (frontiersBodyDraw T d S W).prob_le_one (fun y => y.1 = true)
      have hr1 : 1 - rest.cleanProb ≥ 0 := by linarith [cleanProb_le_one rest]
      simp only [cleanProb, sumTreeCleanErr]; nlinarith

private theorem toFrontiersSim_congr_shape {IsAuxIdx : O.Idx → Prop} {nodeIdx : O.Idx}
    (hAuxNode : ¬ IsAuxIdx nodeIdx) (h₀ : Digest)
    {St FinSt : Type} (c : MerkleChain H St FinSt) (hv : c.Valid IsAuxIdx nodeIdx)
    (st : St) (ℓ : Log O) {f g : Log O → Bool × Log O × FinSt → ℝ}
    (h : ∀ suf r,
      (∀ e ∈ suf, IsAuxIdx e.idx ∨ e.idx = nodeIdx ∨ Log.entryKey e ∈ c.allLeafKeys) →
      Log.freshCount nodeIdx suf ≤ c.totalNodes →
      f (ℓ ++ suf) r = g (ℓ ++ suf) r) :
    evalSimMean (c.toFrontiersSim h₀ st) ℓ f = evalSimMean (c.toFrontiersSim h₀ st) ℓ g := by
  induction c generalizing ℓ with
  | nil =>
      simpa [toFrontiersSim, Pure.pure, evalSimMean] using
        h [] (true, [], st) (by simp) (by simp [totalNodes, Log.freshCount])
  | cons T d S W _ aux rest ih =>
      rcases hv with ⟨hnode, _, hne, _, _, _, haux, hrest⟩
      have hsep := hsep_of_ne (hnode ▸ hne)
      simp only [toFrontiersSim, evalSimMean.bind_eq, SimAlgo.draw, Pure.pure, evalSimMean,
        evalSimMean.ofPAlgo_eq]
      refine (frontiersDraw T h₀ d S W).mean_congr fun x _ => ?_
      refine evalMean_congr_everyLeaf (openSkeleton_everyLeaf_shape T hsep d S W x.2.2 ℓ)
        fun ℓ₁ out ⟨suf₁, hℓ₁, hsh₁, hnc₁⟩ => ?_
      subst hℓ₁
      have hfc₁ : Log.freshCount nodeIdx suf₁ ≤ 2 ^ d - 1 := by
        rw [← hnode]; exact (freshCount_node_le_of_shape T (hnode ▸ hne) W hsh₁).trans hnc₁
      refine evalSimMean_congr_onlyIdx (haux st out) (ℓ ++ suf₁) fun suf₂ mid hsuf₂ => ?_
      have hfc₂ : Log.freshCount nodeIdx suf₂ = 0 :=
        freshCount_eq_zero_of_forall_ne nodeIdx fun e he hidx => hAuxNode (hidx ▸ hsuf₂ e he)
      refine ih hrest mid ((ℓ ++ suf₁) ++ suf₂) fun suf₃ r hsh₃ hfc₃ => ?_
      have hmem : ∀ e ∈ suf₁ ++ suf₂ ++ suf₃,
          IsAuxIdx e.idx ∨ e.idx = nodeIdx ∨ Log.entryKey e ∈ (leafKeys T W ∪ rest.allLeafKeys) := by
        intro e he
        simp only [List.mem_append] at he
        rcases he with (he₁ | he₂) | he₃
        · rcases hsh₁ e he₁ with hL | ⟨_, _, hkey⟩
          · exact Or.inr (Or.inr (Finset.mem_union_left _ hL))
          · exact Or.inr (Or.inl ((congrArg Sigma.fst hkey).trans hnode))
        · exact Or.inl (hsuf₂ e he₂)
        · rcases hsh₃ e he₃ with ha | hn | hl
          · exact Or.inl ha
          · exact Or.inr (Or.inl hn)
          · exact Or.inr (Or.inr (Finset.mem_union_right _ hl))
      have hfc_tot : Log.freshCount nodeIdx (suf₁ ++ suf₂ ++ suf₃) ≤ (2 ^ d - 1) + rest.totalNodes := by
        rw [Log.freshCount_append, Log.freshCount_append, hfc₂, add_zero]; omega
      have hcat : ((ℓ ++ suf₁) ++ suf₂) ++ suf₃ = ℓ ++ (suf₁ ++ suf₂ ++ suf₃) := by
        simp only [List.append_assoc]
      rw [hcat]
      exact h (suf₁ ++ suf₂ ++ suf₃) (x.1 && r.1, x.2.1 ++ r.2.1, r.2.2) hmem hfc_tot

private theorem toFrontiersSim_mono_shape {IsAuxIdx : O.Idx → Prop} {nodeIdx : O.Idx}
    (hAuxNode : ¬ IsAuxIdx nodeIdx) (h₀ : Digest)
    {St FinSt : Type} (c : MerkleChain H St FinSt) (hv : c.Valid IsAuxIdx nodeIdx)
    (st : St) (ℓ : Log O) {f g : Log O → Bool × Log O × FinSt → ℝ}
    (h : ∀ suf r,
      (∀ e ∈ suf, IsAuxIdx e.idx ∨ e.idx = nodeIdx ∨ Log.entryKey e ∈ c.allLeafKeys) →
      Log.freshCount nodeIdx suf ≤ c.totalNodes →
      f (ℓ ++ suf) r ≤ g (ℓ ++ suf) r) :
    evalSimMean (c.toFrontiersSim h₀ st) ℓ f ≤ evalSimMean (c.toFrontiersSim h₀ st) ℓ g := by
  have heq : evalSimMean (c.toFrontiersSim h₀ st) ℓ f =
      evalSimMean (c.toFrontiersSim h₀ st) ℓ (fun ℓ' r => min (f ℓ' r) (g ℓ' r)) :=
    toFrontiersSim_congr_shape hAuxNode h₀ c hv st ℓ fun suf r hm hc =>
      (min_eq_left (h suf r hm hc)).symm
  rw [heq]; exact evalSimMean.mono _ _ fun _ _ => min_le_right _ _

private theorem hop1_chain {digestDraw : Draw Digest}
    (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    {IsAuxIdx : O.Idx → Prop} {nodeIdx : O.Idx} (hAuxNode : ¬ IsAuxIdx nodeIdx)
    (h₀ : Digest) {St FinSt : Type} (c : MerkleChain H St FinSt) (hv : c.Valid IsAuxIdx nodeIdx)
    (st : St) (ℓ₀ : Log O) (D : FinSt → PAlgo O Bool) :
    |evalSimProb (c.toReal st >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true) -
      evalSimMean (c.toFrontiersSim h₀ st) ℓ₀
        (fun ℓ_pub r => evalProb (D r.2.2) (ℓ_pub ++ r.2.1) (fun _ b => b = true))| ≤
      c.chainHop1Err hMax +
      c.leafHitCount ℓ₀ +
      (Log.freshCount nodeIdx ℓ₀ : ℝ) * (c.totalNodes : ℝ) * H.pMax := by
  induction c generalizing ℓ₀ with
  | nil =>
      simp only [toReal, toFrontiersSim, chainHop1Err, leafHitCount, totalNodes,
        Nat.cast_zero, mul_zero, zero_mul, add_zero, evalSimProb, evalSimMean.bind_eq,
        Pure.pure, evalSimMean, evalSimMean.ofPAlgo_eq, List.append_nil]
      change |evalProb (D st) ℓ₀ (fun _ b => b = true) - evalProb (D st) ℓ₀ (fun _ b => b = true)| ≤ 0
      simp
  | cons T d S W openedVal aux rest ih =>
      rcases hv with ⟨hnode, hauxLeaf, hne, hdisjRest, hopen, hinj, haux, hrest⟩
      have hsep := hsep_of_ne (hnode ▸ hne)
      have hidx_of_tree : ∀ {e : Entry O}, (Log.entryKey e ∈ leafKeys T W ∨ IsNodeEntry T e) →
          e.idx = T.leafIdx ∨ e.idx = nodeIdx := fun h =>
        h.elim (fun hL => Or.inl (mem_leafKeys_idx hL))
          (fun ⟨_, _, hk⟩ => Or.inr ((congrArg Sigma.fst hk).trans hnode))
      let K_real : Digest × (BitPath d → Option (MerkleProof Digest d)) → SimAlgo O Bool := fun out =>
        aux st out >>= fun mid => rest.toReal mid >>= fun fin => SimAlgo.ofPAlgo (D fin)
      have hreal_eq : evalSimProb ((MerkleChain.cons T d S W openedVal aux rest).toReal st >>=
            fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true) =
          evalSimProb (SimAlgo.ofPAlgo (commitTree T d W) >>= fun r => K_real (r.1, restrictOpenings S r.2))
            ℓ₀ (fun _ b => b = true) := by simp [toReal, K_real, bind_assoc]
      have h1 := hop1_commitTree_vs_frontiers T huni hHash hsep h₀ d S hinj ℓ₀ K_real (· = true)
      rw [← hreal_eq] at h1
      let M₁ := (frontiersDraw T h₀ d S W).mean fun x =>
        evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ₁ out =>
          evalSimProb (K_real out) (ℓ₁ ++ x.2.1) (fun _ b => b = true)
      have hM₁_eq : M₁ = (frontiersDraw T h₀ d S W).mean fun x =>
          evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ₁ out =>
            evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
              evalSimProb (rest.toReal mid >>= fun fin => SimAlgo.ofPAlgo (D fin))
                (ℓ₂ ++ x.2.1) (fun _ b => b = true) := by
        refine (frontiersDraw T h₀ d S W).mean_congr fun x hx => evalMean.congr _ ℓ₀ fun ℓ₁ out => ?_
        have hdisj_aux : ∀ e ∈ x.2.1, ¬ IsAuxIdx e.idx := fun e he =>
          (hidx_of_tree ((frontiersDraw_support_shape T hsep h₀ d S W hx).1 e he)).elim
            (fun h => h ▸ hauxLeaf) (fun h => h ▸ hAuxNode)
        dsimp only [K_real]; rw [evalSimProb_bind]
        exact evalSimMean_commute_hidden_of_onlyIdx (haux st out)
          (fun ℓ mid => evalSimProb (rest.toReal mid >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ (fun _ b => b = true))
          (fun _ _ _ hagr => evalSimProb_agreeOutside_empty _ hagr (· = true)) ℓ₁ x.2.1 hdisj_aux
      let M₂ := (frontiersDraw T h₀ d S W).mean fun x =>
        evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ₁ out =>
          evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
            evalSimMean (rest.toFrontiersSim h₀ mid) (ℓ₂ ++ x.2.1) fun ℓ_pub r =>
              evalProb (D r.2.2) (ℓ_pub ++ r.2.1) (fun _ b => b = true)
      have h12 : |M₁ - M₂| ≤
          rest.chainHop1Err hMax + rest.leafHitCount ℓ₀ +
          ((Log.freshCount nodeIdx ℓ₀ : ℝ) + 2 * ((2 ^ d - 1 : ℕ) : ℝ)) *
            (rest.totalNodes : ℝ) * H.pMax := by
        rw [hM₁_eq]; refine (abs_draw_mean_sub_le _ _ _).trans
          (((frontiersDraw T h₀ d S W).mean_mono fun x hx => ?_).trans ((frontiersDraw T h₀ d S W).mean_const _).le)
        have ⟨hsh_hid, hnc_hid⟩ := frontiersDraw_support_shape T hsep h₀ d S W hx
        have hfc_hid : Log.freshCount nodeIdx x.2.1 ≤ 2 ^ d - 1 := by
          rw [← hnode]; exact (freshCount_node_le_of_shape T (hnode ▸ hne) W hsh_hid).trans hnc_hid
        refine (abs_evalMean_sub_le _ _ _ _).trans
          ((EveryLeaf.evalMean_mono (openSkeleton_everyLeaf_shape T hsep d S W x.2.2 ℓ₀)
            fun ℓ₁ out ⟨suf₁, hℓ₁, hsh₁, hnc₁⟩ => ?_).trans (evalMean.const _ _ _).le)
        subst hℓ₁
        have hfc₁ : Log.freshCount nodeIdx suf₁ ≤ 2 ^ d - 1 := by
          rw [← hnode]; exact (freshCount_node_le_of_shape T (hnode ▸ hne) W hsh₁).trans hnc₁
        refine (abs_evalSimMean_sub_le _ _ _ _).trans
          ((evalSimMean_mono_onlyIdx (haux st out) (ℓ₀ ++ suf₁) fun suf₂ mid hsuf₂ => ?_).trans
            (evalSimMean.const _ _ _).le)
        refine (ih hrest mid (((ℓ₀ ++ suf₁) ++ suf₂) ++ x.2.1) D).trans ?_
        have hleaf_in_rest := allLeafKeys_valid rest hrest
        have hno_leaf : ∀ e ∈ suf₁ ++ suf₂ ++ x.2.1, Log.entryKey e ∉ rest.allLeafKeys := by
          intro e he hmem; simp only [List.mem_append] at he
          rcases he with (he₁ | he₂) | he₃
          · rcases hsh₁ e he₁ with hL | ⟨_, _, hk⟩
            · exact Finset.disjoint_left.mp hdisjRest hL hmem
            · exact (hleaf_in_rest (Log.entryKey e) hmem).2 ((congrArg Sigma.fst hk).trans hnode)
          · exact (hleaf_in_rest (Log.entryKey e) hmem).1 (hsuf₂ e he₂)
          · rcases hsh_hid e he₃ with hL | ⟨_, _, hk⟩
            · exact Finset.disjoint_left.mp hdisjRest hL hmem
            · exact (hleaf_in_rest (Log.entryKey e) hmem).2 ((congrArg Sigma.fst hk).trans hnode)
        have hlh : rest.leafHitCount (((ℓ₀ ++ suf₁) ++ suf₂) ++ x.2.1) = rest.leafHitCount ℓ₀ := by
          rw [List.append_assoc, List.append_assoc, ← List.append_assoc suf₁ suf₂ x.2.1,
              leafHitCount_append, leafHitCount_eq_zero_of_disj rest hno_leaf, add_zero]
        have hfc₂ : Log.freshCount nodeIdx suf₂ = 0 :=
          freshCount_eq_zero_of_forall_ne nodeIdx fun e he hidx => hAuxNode (hidx ▸ hsuf₂ e he)
        have hfc_le : (Log.freshCount nodeIdx (((ℓ₀ ++ suf₁) ++ suf₂) ++ x.2.1) : ℝ) ≤
            (Log.freshCount nodeIdx ℓ₀ : ℝ) + 2 * ((2 ^ d - 1 : ℕ) : ℝ) := by
          rw [Log.freshCount_append, Log.freshCount_append, Log.freshCount_append, hfc₂, add_zero]
          exact_mod_cast (by omega : Log.freshCount nodeIdx ℓ₀ + Log.freshCount nodeIdx suf₁ + Log.freshCount nodeIdx x.2.1 ≤
            Log.freshCount nodeIdx ℓ₀ + 2 * (2 ^ d - 1))
        rw [hlh]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfc_le (Nat.cast_nonneg (α := ℝ) rest.totalNodes)) H.pMax_nonneg
        linarith
      let M₃ := evalSimMean ((MerkleChain.cons T d S W openedVal aux rest).toFrontiersSim h₀ st) ℓ₀
        (fun ℓ_pub r => evalProb (D r.2.2) (ℓ_pub ++ r.2.1) (fun _ b => b = true))
      have hM₃_eq : M₃ = (frontiersDraw T h₀ d S W).mean fun x =>
          evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ₁ out =>
            evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
              evalSimMean (rest.toFrontiersSim h₀ mid) ℓ₂ fun ℓ_pub r =>
                evalProb (D r.2.2) ((ℓ_pub ++ x.2.1) ++ r.2.1) (fun _ b => b = true) := by
        simp only [M₃, toFrontiersSim, evalSimMean.bind_eq, SimAlgo.draw, Pure.pure, evalSimMean,
          evalSimMean.ofPAlgo_eq, List.append_assoc]
      have h23 : |M₂ - M₃| ≤
          treeCleanErr H hMax d + ((2 ^ d - 1 : ℕ) : ℝ) * (rest.totalNodes : ℝ) * H.pMax := by
        rw [hM₃_eq]; refine (abs_draw_mean_sub_le _ _ _).trans ?_
        refine le_trans (b := (frontiersDraw T h₀ d S W).mean (fun x => if x.1 then 0 else 1) +
            (frontiersDraw T h₀ d S W).mean (fun x =>
              if x.1 then evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ₁ out =>
                evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
                  evalSimMean (rest.toFrontiersSim h₀ mid) ℓ₂ fun ℓ_pub _ =>
                    hitCount (Log.keysOf x.2.1) ℓ_pub - hitCount (Log.keysOf x.2.1) ℓ₂
              else 0)) ?_ ?_
        · rw [← Draw.mean_add]; refine (frontiersDraw T h₀ d S W).mean_mono fun x _ => ?_
          cases hok : x.1
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact abs_sub_le_one_of_unit
              (evalMean_unit _ _ _ fun _ _ => evalSimMean_unit _ _ _ fun _ _ => evalSimMean_unit _ _ _ fun _ _ =>
                ⟨evalProb_nonneg _ _ _, evalProb_le_one _ _ _⟩)
              (evalMean_unit _ _ _ fun _ _ => evalSimMean_unit _ _ _ fun _ _ => evalSimMean_unit _ _ _ fun _ _ =>
                ⟨evalProb_nonneg _ _ _, evalProb_le_one _ _ _⟩)
          · simp only [↓reduceIte, zero_add]
            refine (abs_evalMean_sub_le _ _ _ _).trans (evalMean.mono _ _ fun ℓ₁ out =>
              (abs_evalSimMean_sub_le _ _ _ _).trans (evalSimMean.mono _ _ fun ℓ₂ mid => ?_))
            refine (evalSimMean_commute_hidden (rest.toFrontiersSim h₀ mid)
              (fun ℓ r => evalProb (D r.2.2) (ℓ ++ r.2.1) (fun _ b => b = true))
              (fun _ _ => evalProb_nonneg _ _ _) (fun _ _ => evalProb_le_one _ _ _)
              (fun _ _ r hagr => evalProb_agreeOutside_empty (D r.2.2) (Log.agreeOutside_empty_append_right hagr r.2.1) (· = true))
              ℓ₂ x.2.1).trans (evalSimMean.mono_suffix _ ℓ₂ fun suf _ => ?_)
            rw [hitCount_append, hitCount_append]
            linarith [hitCount_mono (Finset.sdiff_subset (s := Log.keysOf x.2.1) (t := Log.keysOf ℓ₂)) suf]
        · have hnotok := frontiersDraw_not_ok_le T huni hHash hsep h₀ d S hinj
          have hbody_le : (frontiersDraw T h₀ d S W).mean (fun x =>
                if x.1 then evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ₁ out =>
                  evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
                    evalSimMean (rest.toFrontiersSim h₀ mid) ℓ₂ fun ℓ_pub _ =>
                      hitCount (Log.keysOf x.2.1) ℓ_pub - hitCount (Log.keysOf x.2.1) ℓ₂
                else 0) ≤ ((2 ^ d - 1 : ℕ) : ℝ) * (rest.totalNodes : ℝ) * H.pMax := by
            rw [frontiersDraw_eq_body_sim T huni hsep h₀ d S hinj
              (fun B t => evalMean (openSkeleton T d S W t) ℓ₀ fun ℓ₁ out =>
                evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
                  evalSimMean (rest.toFrontiersSim h₀ mid) ℓ₂ fun ℓ_pub _ => hitCount B ℓ_pub - hitCount B ℓ₂)]
            rw [draw_mean_ite_draw]
            refine ((simFrontiersDraw digestDraw h₀ d S).mean_mono fun t _ => ?_).trans
              ((simFrontiersDraw digestDraw h₀ d S).mean_const _).le
            rw [draw_mean_ite_evalMean]
            refine (evalMean.mono _ ℓ₀ fun ℓ₁ out => ?_).trans (evalMean.const _ _ _).le
            rw [draw_mean_ite_evalSimMean]
            refine (evalSimMean.mono _ ℓ₁ fun ℓ₂ mid => ?_).trans (evalSimMean.const _ _ _).le
            rw [draw_mean_ite_evalSimMean]
            refine (toFrontiersSim_mono_shape hAuxNode h₀ rest hrest mid ℓ₂ fun suf _ hsh hfc => ?_).trans
              (evalSimMean.const _ _ _).le
            rw [frontiersBodyDraw_hitCount_sub_eq]
            refine (frontiersBodyDraw_hitCount_le T huni hsep d S hinj suf).trans ?_
            have hnoT : hitCount (unopenedLeafKeys T S W) suf = 0 :=
              hitCount_eq_zero_of_disj fun e he hmem => by
                have hmemL := unopenedLeafKeys_subset_leafKeys T S W hmem
                have hidx : e.idx = T.leafIdx := mem_leafKeys_idx hmemL
                rcases hsh e he with ha | hn | hl
                · exact hauxLeaf (hidx ▸ ha)
                · exact hne (hidx ▸ hn)
                · exact Finset.disjoint_left.mp hdisjRest hmemL hl
            have hnc_suf : (nodeEntryCount T suf : ℝ) ≤ (rest.totalNodes : ℝ) := by
              have h1 := nodeEntryCount_le_freshCount T suf; rw [hnode] at h1; exact_mod_cast h1.trans hfc
            rw [hnoT, zero_add]
            linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnc_suf (Nat.cast_nonneg (α := ℝ) (2 ^ d - 1))) H.pMax_nonneg]
          linarith
      have hnc₀ : (nodeEntryCount T ℓ₀ : ℝ) ≤ (Log.freshCount nodeIdx ℓ₀ : ℝ) := by
        have := nodeEntryCount_le_freshCount T ℓ₀; rw [hnode] at this; exact_mod_cast this
      have hnc_mul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnc₀ (Nat.cast_nonneg (α := ℝ) (2 ^ d - 1))) H.pMax_nonneg
      have htri1 := abs_sub_le
        (evalSimProb ((MerkleChain.cons T d S W openedVal aux rest).toReal st >>=
          fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true)) M₁ M₃
      have htri2 := abs_sub_le M₁ M₂ M₃
      simp only [chainHop1Err, leafHitCount, totalNodes, Nat.cast_add]; linarith

private theorem toFrontiersSim_clean_factor {digestDraw : Draw Digest}
    (huni : UniformHash H digestDraw)
    {IsAuxIdx : O.Idx → Prop} {nodeIdx : O.Idx}
    (h₀ : Digest) {St FinSt : Type} (c : MerkleChain H St FinSt) (hv : c.Valid IsAuxIdx nodeIdx)
    (st : St) (ℓ₀ : Log O) (F : Log O → FinSt → ℝ) :
    evalSimMean (c.toFrontiersSim h₀ st) ℓ₀ (fun ℓ_pub r => if r.1 then F ℓ_pub r.2.2 else 0) =
      c.cleanProb * evalSimMean (c.toSim digestDraw st) ℓ₀ F := by
  induction c generalizing ℓ₀ with
  | nil => simp [toFrontiersSim, toSim, cleanProb, Pure.pure, evalSimMean]
  | cons T d S W openedVal aux rest ih =>
      rcases hv with ⟨hnode, _, hne, _, hopen, hinj, _, hrest⟩
      have hsep := hsep_of_ne (hnode ▸ hne)
      simp only [toFrontiersSim, toSim, cleanProb, evalSimMean.bind_eq, SimAlgo.draw, Pure.pure,
        evalSimMean, evalSimMean.ofPAlgo_eq]
      have hsplit : ∀ x : Bool × Log O × DigestTree Digest d,
          evalMean (openSkeleton T d S W x.2.2) ℓ₀ (fun ℓ₁ out =>
            evalSimMean (aux st out) ℓ₁ (fun ℓ₂ mid =>
              evalSimMean (rest.toFrontiersSim h₀ mid) ℓ₂ (fun ℓ_pub r =>
                if (x.1 && r.1) = true then F ℓ_pub r.2.2 else 0))) =
          if x.1 then evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ₁ out =>
            evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid => rest.cleanProb * evalSimMean (rest.toSim digestDraw mid) ℓ₂ F
          else 0 := fun x => by
        cases hx : x.1
        · simp [evalMean.const, evalSimMean.const]
        · simp only [Bool.true_and, ↓reduceIte]
          exact evalMean.congr _ ℓ₀ fun ℓ₁ out => evalSimMean.congr _ ℓ₁ fun ℓ₂ mid => ih hrest mid ℓ₂ F
      simp_rw [hsplit]
      rw [frontiersDraw_eq_body_sim T huni hsep h₀ d S hinj
        (fun _ t => evalMean (openSkeleton T d S W t) ℓ₀ fun ℓ₁ out =>
          evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid => rest.cleanProb * evalSimMean (rest.toSim digestDraw mid) ℓ₂ F)]
      simp_rw [simFrontiersDraw_openSkeleton_eq T digestDraw h₀ d S W ℓ₀,
        simCommitTree_congr_opened T digestDraw S hopen]
      have hpull : evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ₁ out =>
            evalSimMean (aux st out) ℓ₁ (fun ℓ₂ mid => rest.cleanProb * evalSimMean (rest.toSim digestDraw mid) ℓ₂ F)) =
          rest.cleanProb * evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ₁ out =>
            evalSimMean (aux st out) ℓ₁ (fun ℓ₂ mid => evalSimMean (rest.toSim digestDraw mid) ℓ₂ F)) := by
        rw [← evalMean.scale]; exact evalMean.congr _ ℓ₀ fun _ _ => evalSimMean.scale _ _ _ _
      rw [hpull]; unfold Draw.prob
      rw [mul_assoc, mul_comm ((frontiersBodyDraw T d S W).mean _), ← Draw.mean_scale]
      exact (frontiersBodyDraw T d S W).mean_congr fun y _ => by cases hy : y.1 <;> simp [hy]

private theorem toFrontiersSim_hitCount_le {digestDraw : Draw Digest}
    (huni : UniformHash H digestDraw)
    {IsAuxIdx : O.Idx → Prop} {nodeIdx : O.Idx}
    (h₀ : Digest) {St FinSt : Type} (c : MerkleChain H St FinSt) (hv : c.Valid IsAuxIdx nodeIdx)
    (st : St) (ℓ₀ : Log O) (D : FinSt → PAlgo O Bool) :
    evalSimMean (c.toFrontiersSim h₀ st) ℓ₀ (fun ℓ_pub r =>
        if r.1 then evalMean (D r.2.2) ℓ_pub (fun ℓ₂ _ =>
          hitCount (Log.keysOf r.2.1) ℓ₂ - hitCount (Log.keysOf r.2.1) ℓ_pub) else 0) ≤
      evalSimMean (c.toSim digestDraw st) ℓ₀ (fun ℓ_pub fin =>
        evalMean (D fin) ℓ_pub (fun ℓ₂ _ =>
          (c.leafHitCount ℓ₂ - c.leafHitCount ℓ_pub) +
          ((Log.freshCount nodeIdx ℓ₂ : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
            (c.totalNodes : ℝ) * H.pMax)) := by
  induction c generalizing ℓ₀ with
  | nil =>
      simp only [toFrontiersSim, toSim, leafHitCount, totalNodes, Nat.cast_zero, mul_zero,
        zero_mul, sub_self, add_zero, Pure.pure, evalSimMean, Log.keysOf, List.map_nil,
        List.toFinset_nil, hitCount_empty, ↓reduceIte]; exact le_rfl
  | cons T d S W openedVal aux rest ih =>
      rcases hv with ⟨hnode, _, hne, _, hopen, hinj, _, hrest⟩
      have hsep := hsep_of_ne (hnode ▸ hne)
      simp only [toFrontiersSim, toSim, evalSimMean.bind_eq, SimAlgo.draw, Pure.pure, evalSimMean,
        evalSimMean.ofPAlgo_eq]
      let headF := fun (x : Bool × Log O × DigestTree Digest d) =>
        if x.1 then evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ₁ out =>
          evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
            evalSimMean (rest.toFrontiersSim h₀ mid) ℓ₂ fun ℓ_pub r =>
              if r.1 then evalMean (D r.2.2) ℓ_pub fun ℓ_end _ =>
                hitCount (Log.keysOf x.2.1) ℓ_end - hitCount (Log.keysOf x.2.1) ℓ_pub else 0 else 0
      let tailF := fun (x : Bool × Log O × DigestTree Digest d) =>
        if x.1 then evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ₁ out =>
          evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
            evalSimMean (rest.toFrontiersSim h₀ mid) ℓ₂ fun ℓ_pub r =>
              if r.1 then evalMean (D r.2.2) ℓ_pub fun ℓ_end _ =>
                hitCount (Log.keysOf r.2.1) ℓ_end - hitCount (Log.keysOf r.2.1) ℓ_pub else 0 else 0
      refine le_trans (b := (frontiersDraw T h₀ d S W).mean headF + (frontiersDraw T h₀ d S W).mean tailF) ?_ ?_
      · rw [← Draw.mean_add]; refine (frontiersDraw T h₀ d S W).mean_mono fun x _ => ?_
        dsimp only [headF, tailF]; cases hx : x.1
        · simp [evalMean.const, evalSimMean.const]
        · simp only [Bool.true_and, ↓reduceIte]
          rw [← evalMean.add]; refine evalMean.mono _ ℓ₀ fun _ _ => ?_
          rw [← evalSimMean.add]; refine evalSimMean.mono _ _ fun _ _ => ?_
          rw [← evalSimMean.add]; refine evalSimMean.mono _ _ fun ℓ_pub r => ?_
          cases hr : r.1
          · simp
          · simp only [↓reduceIte]; rw [← evalMean.add]
            refine evalMean.mono_suffix (D r.2.2) ℓ_pub fun suf _ => ?_
            rw [hitCount_append, hitCount_append, hitCount_append, Log.keysOf_append]
            linarith [hitCount_union_le (Log.keysOf x.2.1) (Log.keysOf r.2.1) suf]
      have hhead : (frontiersDraw T h₀ d S W).mean headF ≤
          evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ fun ℓ₁ out =>
            evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
              evalSimMean (rest.toSim digestDraw mid) ℓ₂ fun ℓ_pub fin =>
                evalMean (D fin) ℓ_pub fun ℓ_end _ =>
                  (hitCount (unopenedLeafKeys T S W) ℓ_end - hitCount (unopenedLeafKeys T S W) ℓ_pub) +
                  ((Log.freshCount nodeIdx ℓ_end : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
                    ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
        have hstep_head : (frontiersDraw T h₀ d S W).mean headF ≤
            (frontiersDraw T h₀ d S W).mean (fun x => if x.1 then
              evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ₁ out =>
                evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
                  evalSimMean (rest.toSim digestDraw mid) ℓ₂ fun ℓ_pub fin =>
                    evalMean (D fin) ℓ_pub fun ℓ_end _ =>
                      hitCount (Log.keysOf x.2.1) ℓ_end - hitCount (Log.keysOf x.2.1) ℓ_pub else 0) :=
          (frontiersDraw T h₀ d S W).mean_mono fun x _ => by
            dsimp only [headF]; cases hx : x.1
            · simp
            · simp only [↓reduceIte]
              refine evalMean.mono _ ℓ₀ fun _ _ => evalSimMean.mono _ _ fun ℓ₂ mid => ?_
              rw [toFrontiersSim_clean_factor huni h₀ rest hrest mid ℓ₂
                (F := fun ℓ_pub fin => evalMean (D fin) ℓ_pub fun ℓ_end _ =>
                  hitCount (Log.keysOf x.2.1) ℓ_end - hitCount (Log.keysOf x.2.1) ℓ_pub)]
              have hnn : 0 ≤ evalSimMean (rest.toSim digestDraw mid) ℓ₂ fun ℓ_pub fin =>
                  evalMean (D fin) ℓ_pub fun ℓ_end _ =>
                    hitCount (Log.keysOf x.2.1) ℓ_end - hitCount (Log.keysOf x.2.1) ℓ_pub :=
                (evalSimMean.const _ _ 0).symm.trans_le (evalSimMean.mono _ _ fun ℓ_pub fin =>
                  (evalMean.const _ _ 0).symm.trans_le (evalMean.mono_suffix (D fin) ℓ_pub fun suf _ => by
                    rw [hitCount_append]; linarith [hitCount_nonneg (Log.keysOf x.2.1) suf]))
              nlinarith [cleanProb_le_one rest]
        refine hstep_head.trans ?_
        rw [frontiersDraw_eq_body_sim T huni hsep h₀ d S hinj
          (fun B t => evalMean (openSkeleton T d S W t) ℓ₀ fun ℓ₁ out =>
            evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
              evalSimMean (rest.toSim digestDraw mid) ℓ₂ fun ℓ_pub fin =>
                evalMean (D fin) ℓ_pub fun ℓ_end _ => hitCount B ℓ_end - hitCount B ℓ_pub)]
        simp_rw [simFrontiersDraw_openSkeleton_eq T digestDraw h₀ d S W ℓ₀,
          simCommitTree_congr_opened T digestDraw S hopen]
        rw [draw_mean_ite_evalMean]
        refine evalMean.mono _ ℓ₀ fun _ _ => ?_; rw [draw_mean_ite_evalSimMean]
        refine evalSimMean.mono _ _ fun _ _ => ?_; rw [draw_mean_ite_evalSimMean]
        refine evalSimMean.mono _ _ fun ℓ_pub fin => ?_; rw [draw_mean_ite_evalMean]
        refine evalMean.mono_suffix (D fin) ℓ_pub fun suf _ => ?_
        rw [frontiersBodyDraw_hitCount_sub_eq, hitCount_append, Log.freshCount_append, Nat.cast_add]
        have hnc : (nodeEntryCount T suf : ℝ) ≤ (Log.freshCount nodeIdx suf : ℝ) := by
          have := nodeEntryCount_le_freshCount T suf; rw [hnode] at this; exact_mod_cast this
        linarith [frontiersBodyDraw_hitCount_le T huni hsep d S hinj suf,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnc (Nat.cast_nonneg (α := ℝ) (2 ^ d - 1))) H.pMax_nonneg]
      have htail : (frontiersDraw T h₀ d S W).mean tailF ≤
          evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ fun ℓ₁ out =>
            evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
              evalSimMean (rest.toSim digestDraw mid) ℓ₂ fun ℓ_pub fin =>
                evalMean (D fin) ℓ_pub fun ℓ_end _ =>
                  (rest.leafHitCount ℓ_end - rest.leafHitCount ℓ_pub) +
                  ((Log.freshCount nodeIdx ℓ_end : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
                    (rest.totalNodes : ℝ) * H.pMax := by
        have hstep_tail : (frontiersDraw T h₀ d S W).mean tailF ≤
            (frontiersDraw T h₀ d S W).mean (fun x => if x.1 then
              evalMean (openSkeleton T d S W x.2.2) ℓ₀ fun ℓ₁ out =>
                evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
                  evalSimMean (rest.toSim digestDraw mid) ℓ₂ fun ℓ_pub fin =>
                    evalMean (D fin) ℓ_pub fun ℓ_end _ =>
                      (rest.leafHitCount ℓ_end - rest.leafHitCount ℓ_pub) +
                      ((Log.freshCount nodeIdx ℓ_end : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
                        (rest.totalNodes : ℝ) * H.pMax else 0) :=
          (frontiersDraw T h₀ d S W).mean_mono fun x _ => by
            dsimp only [tailF]; cases hx : x.1
            · simp
            · simp only [↓reduceIte]
              exact evalMean.mono _ ℓ₀ fun _ _ => evalSimMean.mono _ _ fun ℓ₂ mid => ih hrest mid ℓ₂ D
        refine hstep_tail.trans ?_
        rw [frontiersDraw_eq_body_sim T huni hsep h₀ d S hinj
          (fun _ t => evalMean (openSkeleton T d S W t) ℓ₀ fun ℓ₁ out =>
            evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
              evalSimMean (rest.toSim digestDraw mid) ℓ₂ fun ℓ_pub fin =>
                evalMean (D fin) ℓ_pub fun ℓ_end _ =>
                  (rest.leafHitCount ℓ_end - rest.leafHitCount ℓ_pub) +
                  ((Log.freshCount nodeIdx ℓ_end : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
                    (rest.totalNodes : ℝ) * H.pMax)]
        simp_rw [simFrontiersDraw_openSkeleton_eq T digestDraw h₀ d S W ℓ₀,
          simCommitTree_congr_opened T digestDraw S hopen]
        have hnn : 0 ≤ evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ fun ℓ₁ out =>
            evalSimMean (aux st out) ℓ₁ fun ℓ₂ mid =>
              evalSimMean (rest.toSim digestDraw mid) ℓ₂ fun ℓ_pub fin =>
                evalMean (D fin) ℓ_pub fun ℓ_end _ =>
                  (rest.leafHitCount ℓ_end - rest.leafHitCount ℓ_pub) +
                  ((Log.freshCount nodeIdx ℓ_end : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
                    (rest.totalNodes : ℝ) * H.pMax :=
          (evalMean.const _ _ 0).symm.trans_le (evalMean.mono _ _ fun _ _ =>
            (evalSimMean.const _ _ 0).symm.trans_le (evalSimMean.mono _ _ fun _ _ =>
              (evalSimMean.const _ _ 0).symm.trans_le (evalSimMean.mono _ _ fun ℓ_pub fin =>
                (evalMean.const _ _ 0).symm.trans_le (evalMean.mono_suffix (D fin) ℓ_pub fun suf _ => by
                  rw [leafHitCount_append, Log.freshCount_append, Nat.cast_add]
                  have := leafHitCount_nonneg rest suf
                  have : 0 ≤ (Log.freshCount nodeIdx suf : ℝ) * (rest.totalNodes : ℝ) * H.pMax :=
                    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) H.pMax_nonneg
                  linarith))))
        exact ((frontiersBodyDraw T d S W).mean_mono fun y _ => by
          cases y.1 <;> simp [hnn]).trans ((frontiersBodyDraw T d S W).mean_const _).le
      refine (add_le_add hhead htail).trans ?_
      rw [← evalMean.add]; refine evalMean.mono _ ℓ₀ fun _ _ => ?_
      rw [← evalSimMean.add]; refine evalSimMean.mono _ _ fun _ _ => ?_
      rw [← evalSimMean.add]; refine evalSimMean.mono _ _ fun _ _ => ?_
      rw [← evalMean.add]; refine evalMean.mono _ _ fun _ _ => ?_
      simp only [leafHitCount, totalNodes, Nat.cast_add]; ring_nf; exact le_rfl

private theorem hop2_chain {digestDraw : Draw Digest}
    (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    {IsAuxIdx : O.Idx → Prop} {nodeIdx : O.Idx}
    (h₀ : Digest) {St FinSt : Type} (c : MerkleChain H St FinSt) (hv : c.Valid IsAuxIdx nodeIdx)
    (st : St) (ℓ₀ : Log O) (D : FinSt → PAlgo O Bool) :
    |evalSimMean (c.toFrontiersSim h₀ st) ℓ₀
        (fun ℓ_pub r => evalProb (D r.2.2) (ℓ_pub ++ r.2.1) (fun _ b => b = true)) -
      evalSimProb (c.toSim digestDraw st >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true)| ≤
      c.sumTreeCleanErr hMax +
      evalSimMean (c.toSim digestDraw st) ℓ₀ (fun ℓ_pub fin =>
        evalMean (D fin) ℓ_pub (fun ℓ₂ _ =>
          (c.leafHitCount ℓ₂ - c.leafHitCount ℓ_pub) +
          ((Log.freshCount nodeIdx ℓ₂ : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
            (c.totalNodes : ℝ) * H.pMax)) := by
  let Full := evalSimMean (c.toFrontiersSim h₀ st) ℓ₀
    (fun ℓ_pub r => evalProb (D r.2.2) (ℓ_pub ++ r.2.1) (fun _ b => b = true))
  let Mid := evalSimMean (c.toFrontiersSim h₀ st) ℓ₀
    (fun ℓ_pub r => if r.1 then evalProb (D r.2.2) ℓ_pub (fun _ b => b = true)
      else evalProb (D r.2.2) (ℓ_pub ++ r.2.1) (fun _ b => b = true))
  let pSim := evalSimProb (c.toSim digestDraw st >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true)
  have hpSim_eq : pSim = evalSimMean (c.toSim digestDraw st) ℓ₀
      (fun ℓ_pub fin => evalProb (D fin) ℓ_pub (fun _ b => b = true)) := by
    unfold pSim; rw [evalSimProb_bind]; exact evalSimMean.congr _ ℓ₀ fun _ _ => evalSimProb_ofPAlgo _ _ _
  have hA : |Full - Mid| ≤
      evalSimMean (c.toSim digestDraw st) ℓ₀ (fun ℓ_pub fin =>
        evalMean (D fin) ℓ_pub (fun ℓ₂ _ =>
          (c.leafHitCount ℓ₂ - c.leafHitCount ℓ_pub) +
          ((Log.freshCount nodeIdx ℓ₂ : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
            (c.totalNodes : ℝ) * H.pMax)) := by
    refine (abs_evalSimMean_sub_le _ _ _ _).trans ((evalSimMean.mono _ ℓ₀ fun ℓ_pub r => ?_).trans
      (toFrontiersSim_hitCount_le huni h₀ c hv st ℓ₀ D))
    cases hr : r.1
    · simp
    · simp only [↓reduceIte]
      refine (evalProb_sub_le_hitCount (D r.2.2) (Log.keysOf r.2.1 \ Log.keysOf ℓ_pub)
        (Log.agreeOutside_append_sdiff ℓ_pub r.2.1) sdiff_disjoint (· = true)).trans
        (evalMean.mono_suffix (D r.2.2) ℓ_pub fun suf _ => ?_)
      rw [hitCount_append, hitCount_append]
      linarith [hitCount_mono (Finset.sdiff_subset (s := Log.keysOf r.2.1) (t := Log.keysOf ℓ_pub)) suf]
  have hB : |Mid - pSim| ≤ c.sumTreeCleanErr hMax := by
    let rem := evalSimMean (c.toFrontiersSim h₀ st) ℓ₀
      (fun ℓ_pub r => if r.1 then 0 else evalProb (D r.2.2) (ℓ_pub ++ r.2.1) (fun _ b => b = true))
    have hMid_eq : Mid = c.cleanProb * pSim + rem := by
      have hsplit : Mid = evalSimMean (c.toFrontiersSim h₀ st) ℓ₀
          (fun ℓ_pub r => if r.1 then evalProb (D r.2.2) ℓ_pub (fun _ b => b = true) else 0) + rem := by
        unfold Mid; rw [← evalSimMean.add]; exact evalSimMean.congr _ ℓ₀ fun _ r => by cases r.1 <;> simp
      rw [hsplit, toFrontiersSim_clean_factor huni h₀ c hv st ℓ₀
        (F := fun ℓ_pub fin => evalProb (D fin) ℓ_pub (fun _ b => b = true)), hpSim_eq]
    have hrem_nn : 0 ≤ rem :=
      (evalSimMean.const _ _ 0).symm.trans_le (evalSimMean.mono _ _ fun _ r => by
        cases r.1; exact evalProb_nonneg _ _ _; exact le_rfl)
    have hrem_le : rem ≤ c.sumTreeCleanErr hMax := by
      have h1 : rem ≤ evalSimMean (c.toFrontiersSim h₀ st) ℓ₀ (fun _ r => if r.1 then 0 else 1) :=
        evalSimMean.mono _ _ fun _ r => by cases r.1; exact evalProb_le_one _ _ _; exact le_rfl
      have hadd : evalSimMean (c.toFrontiersSim h₀ st) ℓ₀ (fun _ r => if r.1 then (1 : ℝ) else 0) +
          evalSimMean (c.toFrontiersSim h₀ st) ℓ₀ (fun _ r => if r.1 then 0 else 1) = 1 := by
        rw [← evalSimMean.add]
        exact (evalSimMean.congr _ ℓ₀ fun _ r => by cases r.1 <;> simp).trans (evalSimMean.const _ _ 1)
      have hok := toFrontiersSim_clean_factor huni h₀ c hv st ℓ₀ (fun _ _ => 1)
      rw [evalSimMean.const, mul_one] at hok
      linarith [one_sub_cleanProb_le hHash c hv]
    rw [hMid_eq]
    exact abs_clean_mix_sub_le (evalSimProb_nonneg _ _ _) (evalSimProb_le_one _ _ _) hrem_nn hrem_le
      (one_sub_cleanProb_le hHash c hv) (cleanProb_le_one c)
  linarith [abs_sub_le Full Mid pSim]

/-- **Pointwise Multi-Stage Adaptive Merkle Chain Hiding (`merkle_chain_hiding_pointwise`).** -/
theorem merkle_chain_hiding_pointwise {digestDraw : Draw Digest}
    (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    {IsAuxIdx : O.Idx → Prop} {nodeIdx : O.Idx} (hAuxNode : ¬ IsAuxIdx nodeIdx)
    {St FinSt : Type} (c : MerkleChain H St FinSt) (hv : c.Valid IsAuxIdx nodeIdx)
    (st : St) (ℓ₀ : Log O) (D : FinSt → PAlgo O Bool) :
    |evalSimProb (c.toReal st >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true) -
      evalSimProb (c.toSim digestDraw st >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true)| ≤
      c.chainStatErr hMax +
      c.leafHitCount ℓ₀ +
      (Log.freshCount nodeIdx ℓ₀ : ℝ) * (c.totalNodes : ℝ) * H.pMax +
      evalSimMean (c.toSim digestDraw st) ℓ₀ (fun ℓ_pub fin =>
        evalMean (D fin) ℓ_pub (fun ℓ₂ _ =>
          (c.leafHitCount ℓ₂ - c.leafHitCount ℓ_pub) +
          ((Log.freshCount nodeIdx ℓ₂ : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
            (c.totalNodes : ℝ) * H.pMax)) := by
  obtain ⟨h₀, _⟩ := digestDraw.support_nonempty
  have h1 := hop1_chain huni hHash hAuxNode h₀ c hv st ℓ₀ D
  have h2 := hop2_chain huni hHash h₀ c hv st ℓ₀ D
  have htri := abs_sub_le
    (evalSimProb (c.toReal st >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true))
    (evalSimMean (c.toFrontiersSim h₀ st) ℓ₀
      (fun ℓ_pub r => evalProb (D r.2.2) (ℓ_pub ++ r.2.1) (fun _ b => b = true)))
    (evalSimProb (c.toSim digestDraw st >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true))
  unfold chainStatErr
  linarith

/-- **Fubini-Averaged Multi-Stage Merkle Chain Hiding (`merkle_chain_hiding`):**
averages `merkle_chain_hiding_pointwise` over a witness-hiding randomness draw `u ~ d_u`
whose ideal chain `simChain` is independent of `u`! -/
theorem merkle_chain_hiding {digestDraw : Draw Digest}
    (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    {IsAuxIdx : O.Idx → Prop} {nodeIdx : O.Idx} (hAuxNode : ¬ IsAuxIdx nodeIdx)
    {Ω St FinSt : Type} (d_u : Draw Ω)
    (c : Ω → MerkleChain H St FinSt)
    (simChain : SimAlgo O (FinSt))
    (st : St)
    {εStat : ℝ} {N : ℕ} (εLeaf : O.Idx → ℝ)
    (hvalid : ∀ u ∈ d_u.support, (c u).Valid IsAuxIdx nodeIdx)
    (hsim : ∀ u ∈ d_u.support, (c u).toSim digestDraw st = simChain)
    (hstat : ∀ u ∈ d_u.support, (c u).chainStatErr hMax ≤ εStat)
    (hnodes : ∀ u ∈ d_u.support, (c u).totalNodes = N)
    (hleaf : ∀ (i : O.Idx) (x : O.In i),
      d_u.prob (fun u => (⟨i, x⟩ : Oracles.Key O) ∈ (c u).allUnopenedKeys) ≤ εLeaf i)
    (ℓ₀ : Log O) (D : FinSt → PAlgo O Bool) :
    let wChain : O.Idx → ℝ := fun i => εLeaf i + (if i = nodeIdx then (N : ℝ) * H.pMax else 0)
    |d_u.mean (fun u =>
        evalSimProb ((c u).toReal st >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true)) -
      evalSimProb (simChain >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true)| ≤
      εStat + totalWork wChain ℓ₀ +
      evalSimMean simChain ℓ₀ (fun ℓ_pub fin =>
        evalMean (D fin) ℓ_pub (fun ℓ₂ _ => totalWork wChain ℓ₂ - totalWork wChain ℓ_pub)) := by
  intro wChain
  have hwork_suf : ∀ suf : Log O,
      d_u.mean (fun u => hitCount ((c u).allUnopenedKeys) suf) +
      (Log.freshCount nodeIdx suf : ℝ) * (N : ℝ) * H.pMax ≤
      totalWork wChain suf := by
    intro suf
    have hL := draw_mean_hitCount_le d_u (fun u => (c u).allUnopenedKeys) εLeaf hleaf suf
    have hN : (Log.freshCount nodeIdx suf : ℝ) * ((N : ℝ) * H.pMax) =
        totalWork (fun i => if i = nodeIdx then (N : ℝ) * H.pMax else 0) suf :=
      (totalWork_indicator_eq_freshCount nodeIdx ((N : ℝ) * H.pMax) suf).symm
    have hsplit : totalWork wChain suf =
        totalWork εLeaf suf + totalWork (fun i => if i = nodeIdx then (N : ℝ) * H.pMax else 0) suf := by
      clear hL hN
      induction suf with
      | nil => simp [totalWork]
      | cons _ _ ih => simp only [totalWork, wChain, List.map_cons, List.sum_cons] at ih ⊢; linarith
    linarith
  have h1 :
      |d_u.mean (fun u =>
          evalSimProb ((c u).toReal st >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true)) -
        evalSimProb (simChain >>= fun fin => SimAlgo.ofPAlgo (D fin)) ℓ₀ (fun _ b => b = true)| ≤
      d_u.mean (fun u =>
        εStat +
        hitCount ((c u).allUnopenedKeys) ℓ₀ +
        (Log.freshCount nodeIdx ℓ₀ : ℝ) * (N : ℝ) * H.pMax +
        evalSimMean simChain ℓ₀ (fun ℓ_pub fin =>
          evalMean (D fin) ℓ_pub (fun ℓ₂ _ =>
            (hitCount ((c u).allUnopenedKeys) ℓ₂ - hitCount ((c u).allUnopenedKeys) ℓ_pub) +
            ((Log.freshCount nodeIdx ℓ₂ : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
              (N : ℝ) * H.pMax))) := by
    rw [← d_u.mean_const (evalSimProb _ _ _), ← d_u.mean_sub]
    refine (d_u.abs_mean_le _).trans (d_u.mean_mono fun u hu => ?_)
    have hpt := merkle_chain_hiding_pointwise huni hHash hAuxNode (c u) (hvalid u hu) st ℓ₀ D
    rw [hsim u hu, hnodes u hu,
        leafHitCount_eq_hitCount_allUnopened (c u) (hvalid u hu) ℓ₀] at hpt
    have hpost_eq :
        evalSimMean simChain ℓ₀ (fun ℓ_pub fin =>
          evalMean (D fin) ℓ_pub (fun ℓ₂ _ =>
            ((c u).leafHitCount ℓ₂ - (c u).leafHitCount ℓ_pub) +
            ((Log.freshCount nodeIdx ℓ₂ : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
              (N : ℝ) * H.pMax)) =
        evalSimMean simChain ℓ₀ (fun ℓ_pub fin =>
          evalMean (D fin) ℓ_pub (fun ℓ₂ _ =>
            (hitCount ((c u).allUnopenedKeys) ℓ₂ - hitCount ((c u).allUnopenedKeys) ℓ_pub) +
            ((Log.freshCount nodeIdx ℓ₂ : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
              (N : ℝ) * H.pMax)) := by
      refine evalSimMean.congr _ ℓ₀ fun ℓ_pub fin => evalMean.congr _ ℓ_pub fun ℓ₂ _ => ?_
      rw [leafHitCount_eq_hitCount_allUnopened (c u) (hvalid u hu) ℓ₂,
          leafHitCount_eq_hitCount_allUnopened (c u) (hvalid u hu) ℓ_pub]
    rw [hpost_eq] at hpt
    linarith [hstat u hu]
  refine h1.trans ?_
  rw [d_u.mean_add, d_u.mean_add, d_u.mean_add, d_u.mean_const, d_u.mean_const,
      draw_mean_evalSimMean_comm]
  have hpost :
      evalSimMean simChain ℓ₀ (fun ℓ_pub fin =>
        d_u.mean (fun u => evalMean (D fin) ℓ_pub (fun ℓ₂ _ =>
          (hitCount ((c u).allUnopenedKeys) ℓ₂ - hitCount ((c u).allUnopenedKeys) ℓ_pub) +
          ((Log.freshCount nodeIdx ℓ₂ : ℝ) - (Log.freshCount nodeIdx ℓ_pub : ℝ)) *
            (N : ℝ) * H.pMax))) ≤
      evalSimMean simChain ℓ₀ (fun ℓ_pub fin =>
        evalMean (D fin) ℓ_pub (fun ℓ₂ _ => totalWork wChain ℓ₂ - totalWork wChain ℓ_pub)) := by
    refine evalSimMean.mono _ ℓ₀ fun ℓ_pub fin => ?_
    rw [draw_mean_evalMean_comm]
    refine evalMean.mono_suffix (D fin) ℓ_pub fun suf _ => ?_
    rw [totalWork_sub_append, d_u.mean_add, d_u.mean_const]
    have hsub1 : ∀ u, hitCount ((c u).allUnopenedKeys) (ℓ_pub ++ suf) -
        hitCount ((c u).allUnopenedKeys) ℓ_pub = hitCount ((c u).allUnopenedKeys) suf :=
      fun u => by rw [hitCount_append]; ring
    simp only [hsub1, Log.freshCount_append, Nat.cast_add, add_sub_cancel_left]
    exact hwork_suf suf
  linarith [hwork_suf ℓ₀]

end MerkleChain

end
end Merkle
end Drift.Core
