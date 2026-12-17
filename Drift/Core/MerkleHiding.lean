import Drift.Core.LeafTree
import Drift.Core.MerkleRoot

/-!
# Adaptive hiding for position-indexed Merkle trees

The simulator samples every unopened leaf. This costs linear work in the
tree size but avoids a hybrid argument about unopened subtrees. Even if
the observer has already queried parent nodes we use exactly those same
answers. Only guesses at unopened leaves contribute to the hiding bound.
-/
namespace Drift.Core
open Finset
open scoped BigOperators Classical

namespace Merkle

variable {O : Oracles} {Digest Val : Type}

noncomputable section

private theorem of_pure {A : Type} (a : A) :
    SimAlgo.ofPAlgo (O := O) (pure a) = pure a := rfl

private def node {H : DigestHash O Digest} (T : TreeSpec H Val) (l r : Digest) : PAlgo O Digest := do
  let y ← PAlgo.call T.nodeIdx (T.encodeNode (l,r))
  pure (H.outDigest T.nodeIdx T.nodeIdx_hash y)

def simCommitTree {H : DigestHash O Digest} (T : TreeSpec H Val) (draw : Draw Digest)
    (d : ℕ) (S : BitPath d → Prop) (opened : BitPath d → Val) :=
  simulateTree (node T) draw S (fun p => do
    let y ← PAlgo.call T.leafIdx (T.encodeLeaf (opened p))
    pure (H.outDigest T.leafIdx T.leafIdx_hash y))

theorem simCommitTree_congr_opened {H : DigestHash O Digest} (T : TreeSpec H Val)
    (draw : Draw Digest) {d : ℕ} (S : BitPath d → Prop) {W V : BitPath d → Val}
    (h : ∀ p, S p → W p = V p) :
    simCommitTree T draw d S W = simCommitTree T draw d S V := by
  unfold simCommitTree simulateTree
  congr 2
  funext p
  by_cases hp : S p
  · simp [hp, h p hp]
  · simp [hp]

private theorem real_tree {H : DigestHash O Digest} (T : TreeSpec H Val)
    (d : ℕ) (W : BitPath d → Val) :
    commitTree T d W = tree (node T) d (fun p => do
      let y ← PAlgo.call T.leafIdx (T.encodeLeaf (W p))
      pure (H.outDigest T.leafIdx T.leafIdx_hash y)) := by
  induction d with
  | zero => simp [commitTree, tree]; rfl
  | succ d ih => simp [commitTree, tree, ih, node]; rfl

private theorem hides_commit {H : DigestHash O Digest} {draw : Draw Digest}
    (T : TreeSpec H Val) (hu : UniformHash H draw)
    {B : Finset (Oracles.Key O)}
    (d : ℕ) (S : BitPath d → Prop) (W V : BitPath d → Val)
    (ho : ∀ p, S p → W p = V p) (hi : Function.Injective W)
    (scope : ∀ k ∈ leafKeys T W, k ∈ B ↔ k ∈ unopenedLeafKeys T S W)
    (safe : ∀ l r, (⟨T.nodeIdx,T.encodeNode (l,r)⟩ : Oracles.Key O) ∉ B) :
    HidesP B (unopenedLeafKeys T S W)
      (commitTree T d W >>= fun res => pure (res.1, restrictOpenings S res.2))
      (simCommitTree T draw d S V) := by
  rw [real_tree]
  refine hides_openings (node T) ?_ T.leafIdx (H.outDigest _ T.leafIdx_hash) draw
    (hu.out_law _ T.leafIdx_hash) S (T.encodeLeaf ∘ W) (T.encodeLeaf ∘ V)
    (T.encodeLeaf_inj.comp hi) (fun p hp => congrArg _ (ho p hp)) ?_
  · intro l r
    let q : PAlgo O _ := PAlgo.call T.nodeIdx (T.encodeNode (l,r))
    exact HidesP.map (p := q) (q := q) (Hides.query (safe l r)) _
  · intro p
    simp only [Function.comp_apply]
    rw [scope ⟨T.leafIdx,T.encodeLeaf (W p)⟩ (mem_image_of_mem _ (mem_univ p))]
    constructor
    · intro h
      obtain ⟨q,hq,e⟩ := mem_image.mp h
      cases hi (T.encodeLeaf_inj (eq_of_heq (Sigma.mk.inj_iff.mp e).2))
      exact (mem_filter.mp hq).2
    · exact fun hp => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ p,hp⟩)

def merkleWorkRate {H : DigestHash O Digest} (T : TreeSpec H Val) (ε : ℝ) (i : O.Idx) : ℝ :=
  if i = T.leafIdx then ε else 0

/-- **Adaptive Binary Merkle Tree Hiding for Programmable Continuations (`merkle_commit_hiding_sim`).** -/
theorem merkle_commit_hiding_sim {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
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
      totalWork (merkleWorkRate T εLeaf) ℓ₀ +
      evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ_pub out =>
        evalSimMean (D out) ℓ_pub (fun ℓ' _ =>
          totalWork (merkleWorkRate T εLeaf) ℓ' - totalWork (merkleWorkRate T εLeaf) ℓ_pub)) := by
  have hh (u) (hu : u ∈ d_W.support) := hides_commit T huni d S (W u) openedVal
    (hopen u hu) (hinj u hu) (B := unopenedLeafKeys T S (W u)) (fun _ _ => Iff.rfl)
    (fun l r hk => by obtain ⟨p,_,e⟩ := mem_image.mp hk; exact hsep _ l r e)
  have hg : ∀ i x, d_W.prob (fun u => (⟨i,x⟩ : Oracles.Key O) ∈
      unopenedLeafKeys T S (W u)) ≤ merkleWorkRate T εLeaf i := by
    intro i x
    by_cases hi : i = T.leafIdx
    · subst i
      simpa [unopenedLeafKeys, merkleWorkRate] using hleaf x
    · refine le_trans (d_W.prob_mono (Q := fun _ => False) ?_) (by simp [merkleWorkRate, hi])
      intro u _ h
      obtain ⟨_,_,e⟩ := mem_image.mp h
      exact hi (congrArg Sigma.fst e.symm)
  have bound := Hides.average d_W _ _ _ hh _ hg ℓ₀ D
  simpa only [SimAlgo.ofPAlgo_bind, bind_assoc, of_pure, pure_bind,
    evalSimMean.ofPAlgo_eq] using bound

/-- **Adaptive Binary Merkle Tree Hiding (`merkle_commit_hiding`).** -/
theorem merkle_commit_hiding {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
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
      totalWork (merkleWorkRate T εLeaf) ℓ₀ +
      postWorkFrom (merkleWorkRate T εLeaf)
        (SimAlgo.ofPAlgo (simCommitTree T digestDraw d S openedVal)) ℓ₀ D := by
  have h := merkle_commit_hiding_sim T huni hsep d_W d S W openedVal hopen hinj εLeaf hleaf
    ℓ₀ (fun out => SimAlgo.ofPAlgo (D out))
  have hp : evalMean (simCommitTree T digestDraw d S openedVal) ℓ₀ (fun ℓ_pub out =>
        evalSimMean (SimAlgo.ofPAlgo (D out)) ℓ_pub (fun ℓ' _ =>
          totalWork (merkleWorkRate T εLeaf) ℓ' - totalWork (merkleWorkRate T εLeaf) ℓ_pub)) =
      postWorkFrom (merkleWorkRate T εLeaf)
        (SimAlgo.ofPAlgo (simCommitTree T digestDraw d S openedVal)) ℓ₀ D := by
    unfold postWorkFrom; rw [evalSimMean.ofPAlgo_eq]
    exact evalMean.congr _ ℓ₀ fun _ _ => evalSimMean.ofPAlgo_eq _ _ _
  simpa only [← SimAlgo.ofPAlgo_bind, evalSimProb_ofPAlgo, hp] using h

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

theorem hitCount_eq_zero_of_disj {B : Finset (Oracles.Key O)} {suf : Log O}
    (h : ∀ e ∈ suf, Log.entryKey e ∉ B) : hitCount B suf = 0 := by
  induction suf with
  | nil => simp [hitCount]
  | cons e rest ih =>
      simp only [hitCount, List.map_cons, List.sum_cons, h e List.mem_cons_self, ↓reduceIte, zero_add]
      exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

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

/-- Union of leaf oracle keys across all stages in the chain. -/
def allLeafKeys : ∀ {St FinSt : Type}, MerkleChain H St FinSt → Finset (Oracles.Key O)
  | _, _, .nil => ∅
  | _, _, .cons T _ _ W _ _ rest => leafKeys T W ∪ rest.allLeafKeys

/-- Union of unopened leaf oracle keys across all stages in the chain. -/
def allUnopenedKeys : ∀ {St FinSt : Type}, MerkleChain H St FinSt → Finset (Oracles.Key O)
  | _, _, .nil => ∅
  | _, _, .cons T _ S W _ _ rest => unopenedLeafKeys T S W ∪ rest.allUnopenedKeys

def leafHitCount : ∀ {St FinSt : Type}, MerkleChain H St FinSt → Log O → ℝ
  | _, _, .nil, _ => 0
  | _, _, .cons T _ S W _ _ rest, ℓ => hitCount (unopenedLeafKeys T S W) ℓ + rest.leafHitCount ℓ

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

private theorem subset {A Z : Type} (c : MerkleChain H A Z) :
    c.allUnopenedKeys ⊆ c.allLeafKeys := by
  induction c with
  | nil => exact Subset.rfl
  | cons T _ S W _ _ _ ih =>
    exact union_subset_union (unopenedLeafKeys_subset_leafKeys T S W) ih

/-- Earlier trees may have consumed other keys in B. The current chain
only needs the keys on its own leaves to be classified correctly. -/
private theorem hides {draw : Draw Digest} (hu : UniformHash H draw)
    {I : O.Idx → Prop} {nodeIdx : O.Idx} {A Z : Type}
    (c : MerkleChain H A Z) (hv : c.Valid I nodeIdx)
    {B : Finset (Oracles.Key O)} (safe : ∀ k ∈ B, ¬ I k.1 ∧ k.1 ≠ nodeIdx)
    (scope : ∀ k ∈ c.allLeafKeys, k ∈ B ↔ k ∈ c.allUnopenedKeys) (st : A) :
    Hides B c.allUnopenedKeys (c.toReal st) (c.toSim draw st) := by
  induction c with
  | nil => exact .pure st
  | cons T d S W V aux rest ih =>
    obtain ⟨hn,_,_,sep,ho,hi,ha,hr⟩ := hv
    simp only [allLeafKeys, allUnopenedKeys, mem_union] at scope
    have left := unopenedLeafKeys_subset_leafKeys T S W
    have sl : ∀ k ∈ leafKeys T W, k ∈ B ↔ k ∈ unopenedLeafKeys T S W := by
      intro k hk
      rw [scope k (.inl hk), or_iff_left (fun h => disjoint_left.mp sep hk (rest.subset h))]
    have sr : ∀ k ∈ rest.allLeafKeys, k ∈ B ↔ k ∈ rest.allUnopenedKeys := by
      intro k hk
      rw [scope k (.inr hk), or_iff_right (fun h => disjoint_left.mp sep (left h) hk)]
    have sub : rest.allUnopenedKeys ⊆ B := fun k h => (sr k (rest.subset h)).mpr h
    have hh := hides_commit T hu d S W V ho hi sl (fun _ _ h => (safe _ h).2 hn)
    unfold HidesP at hh
    rw [SimAlgo.ofPAlgo_bind] at hh
    have tail (a) : Hides B rest.allUnopenedKeys
        (aux st a >>= rest.toReal) (aux st a >>= rest.toSim draw) := by
      rw [← empty_union rest.allUnopenedKeys]
      exact Hides.bind (Hides.publicStep (ha st a) (fun k h => (safe k h).1))
        (ih hr sr) sub (disjoint_empty_left _)
    have result := Hides.bind hh tail sub (sep.mono left rest.subset)
    simpa only [toReal, toSim, allUnopenedKeys, bind_assoc, of_pure, pure_bind] using result

theorem merkle_chain_hiding_pointwise {draw : Draw Digest} (hu : UniformHash H draw)
    {I : O.Idx → Prop} {nodeIdx : O.Idx} {A Z : Type}
    (c : MerkleChain H A Z) (hv : c.Valid I nodeIdx)
    (st : A) (l : Log O) (D : Z → PAlgo O Bool) :
    |evalSimProb (c.toReal st >>= fun a => SimAlgo.ofPAlgo (D a)) l (fun _ b => b = true) -
      evalSimProb (c.toSim draw st >>= fun a => SimAlgo.ofPAlgo (D a)) l (fun _ b => b = true)| ≤
      c.leafHitCount l + evalSimMean (c.toSim draw st) l (fun r a =>
        evalMean (D a) r (fun t _ => c.leafHitCount t - c.leafHitCount r)) := by
  have h := c.hides hu hv (B := c.allUnopenedKeys)
    (fun k hk => c.allLeafKeys_valid hv k (c.subset hk)) (fun _ _ => Iff.rfl) st
  simpa only [c.leafHitCount_eq_hitCount_allUnopened hv, evalSimMean.ofPAlgo_eq] using
    h.observe l (fun a => SimAlgo.ofPAlgo (D a))

theorem merkle_chain_hiding {draw : Draw Digest} (hu : UniformHash H draw)
    {I : O.Idx → Prop} {nodeIdx : O.Idx} {Ω A Z : Type}
    (d : Draw Ω) (c : Ω → MerkleChain H A Z) (q : SimAlgo O Z) (st : A)
    (valid : ∀ u ∈ d.support, (c u).Valid I nodeIdx)
    (sim : ∀ u ∈ d.support, (c u).toSim draw st = q)
    (rate : O.Idx → ℝ)
    (guess : ∀ i x, d.prob (fun u => (⟨i,x⟩ : Oracles.Key O) ∈ (c u).allUnopenedKeys) ≤ rate i)
    (l : Log O) (D : Z → PAlgo O Bool) :
    |d.mean (fun u => evalSimProb ((c u).toReal st >>= fun a => SimAlgo.ofPAlgo (D a)) l
        (fun _ b => b = true)) -
      evalSimProb (q >>= fun a => SimAlgo.ofPAlgo (D a)) l (fun _ b => b = true)| ≤
      totalWork rate l + postWorkFrom rate q l D := by
  have h u (m : u ∈ d.support) := (c u).hides hu (valid u m) (B := (c u).allUnopenedKeys)
    (fun k hk => (c u).allLeafKeys_valid (valid u m) k ((c u).subset hk)) (fun _ _ => Iff.rfl) st
  simpa only [evalSimMean.ofPAlgo_eq, postWorkFrom] using
    Hides.average d (fun u => (c u).allUnopenedKeys) (fun u => (c u).toReal st) q
      (fun u m => (sim u m) ▸ h u m) rate guess l (fun a => SimAlgo.ofPAlgo (D a))

end MerkleChain
end
end Merkle
end Drift.Core
