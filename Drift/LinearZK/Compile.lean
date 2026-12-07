import Drift.Core.MerkleHiding
import Drift.LinearZK.AffineCoset

/-!
# Unsalted Position-Indexed Leaf Guessing & Generic Linear-Merkle Hiding (`Drift.LinearZK.Compile`)

Bridges `Drift.LinearZK.AffineCoset` into `Drift.Core` over **arbitrary** `Oracles`:

1. **`positionIndexed_leaf_guessing_le`**: lifts `residual_nonvanishing_prob_le` on
   position-indexed leaves `W r p = (p, base p + E p r)` straight into the single-query
   guessing bound `≤ 1 / |F|` — with **zero `2^d` union-bound penalty** and **zero per-leaf salt**.
2. **`linear_merkle_hiding`**: one-shot wrapper around `Merkle.merkle_commit_hiding` for
   an affine position-indexed word drawn from `uniformCoset c V`.
3. **`LinearMerkleProtocol` & `.IsZK`**: single-stage pure protocol / certificate compiler
   into `ZeroKnowledgeFrom` and `ZeroKnowledge` over any `Oracles`.
-/

namespace Drift.LinearZK

open Drift.Core Drift.Core.Merkle Finset
open scoped BigOperators Classical

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ## 1. Position-indexed unsalted leaf-guessing bounds (`≤ 1 / |F|`, no `2^d` factor) -/

theorem positionIndexed_leaf_guessing_le {O : Oracles} {Digest Payload R : Type}
    [AddCommGroup R] [Module F R] [AddCommGroup Payload] [Module F Payload]
    {d : ℕ} {H : DigestHash O Digest} (T : TreeSpec H (BitPath d × Payload))
    (c : R) (V : Submodule F R) [Fintype V]
    (S : BitPath d → Prop)
    (base : BitPath d → Payload) (E : BitPath d → R →ₗ[F] Payload)
    (hne : ∀ p, ¬ S p → ∃ v ∈ V, E p v ≠ 0)
    (x : O.In T.leafIdx) :
    (uniformCoset c V).prob
        (fun r => ∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (p, base p + E p r) = x) ≤
      1 / (Fintype.card F : ℝ) := by
  by_cases hex : ∃ (r₀ : R) (p₀ : BitPath d), ¬ S p₀ ∧ T.encodeLeaf (p₀, base p₀ + E p₀ r₀) = x
  · rcases hex with ⟨r₀, p₀, hp₀, hx₀⟩
    have hsub : ∀ r : R,
        (∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (p, base p + E p r) = x) →
          base p₀ + E p₀ r = base p₀ + E p₀ r₀ := by
      rintro r ⟨p, _, hx⟩
      have heq : (p, base p + E p r) = (p₀, base p₀ + E p₀ r₀) :=
        T.encodeLeaf_inj (hx.trans hx₀.symm)
      rcases Prod.mk.inj heq with ⟨rfl, hval⟩
      exact hval
    calc
      (uniformCoset c V).prob (fun r => ∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (p, base p + E p r) = x)
        ≤ (uniformCoset c V).prob (fun r => base p₀ + E p₀ r = base p₀ + E p₀ r₀) := by
          unfold Draw.prob
          refine (uniformCoset c V).mean_mono fun r _ => ?_
          by_cases h1 : ∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (p, base p + E p r) = x
          · simp only [h1, hsub r h1, ↓reduceIte, le_rfl]
          · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
      _ ≤ 1 / (Fintype.card F : ℝ) :=
          residual_nonvanishing_prob_le c V (E p₀) (hne p₀ hp₀) (base p₀) (base p₀ + E p₀ r₀)
  · push Not at hex
    have h0 : (uniformCoset c V).prob
        (fun r => ∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (p, base p + E p r) = x) = 0 := by
      unfold Draw.prob
      refine ((uniformCoset c V).mean_congr fun r _ => ?_).trans ((uniformCoset c V).mean_const 0)
      have hnot : ¬ ∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (p, base p + E p r) = x := by
        rintro ⟨p, hp, hx⟩; exact hex r p hp hx
      simp [hnot]
    rw [h0]
    positivity

theorem positionIndexed_hitCount_coset_mean_le {O : Oracles} {Digest Payload R : Type}
    [AddCommGroup R] [Module F R] [AddCommGroup Payload] [Module F Payload]
    {d : ℕ} {H : DigestHash O Digest} (T : TreeSpec H (BitPath d × Payload))
    (c : R) (V : Submodule F R) [Fintype V]
    (S : BitPath d → Prop)
    (base : BitPath d → Payload) (E : BitPath d → R →ₗ[F] Payload)
    (hne : ∀ p, ¬ S p → ∃ v ∈ V, E p v ≠ 0) (ℓ : Log O) :
    (uniformCoset c V).mean (fun r =>
      hitCount (unopenedLeafKeys T S (fun p => (p, base p + E p r))) ℓ) ≤
      (Log.freshCount T.leafIdx ℓ : ℝ) * (1 / (Fintype.card F : ℝ)) := by
  have hsub := draw_mean_hitCount_le (uniformCoset c V)
    (fun r => unopenedLeafKeys T S (fun p => (p, base p + E p r)))
    (fun i => if i = T.leafIdx then 1 / (Fintype.card F : ℝ) else 0)
    (fun i x => by
      by_cases hi : i = T.leafIdx
      · subst hi; simp only [↓reduceIte]
        refine ((uniformCoset c V).mean_congr fun r _ => ?_).trans_le
          (positionIndexed_leaf_guessing_le T c V S base E hne x)
        have hiff : (⟨T.leafIdx, x⟩ : Oracles.Key O) ∈
              unopenedLeafKeys T S (fun p => (p, base p + E p r)) ↔
            ∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (p, base p + E p r) = x := by
          simp only [unopenedLeafKeys, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        by_cases hm : ∃ p : BitPath d, ¬ S p ∧ T.encodeLeaf (p, base p + E p r) = x <;>
          simp [hiff, hm]
      · simp only [hi, ↓reduceIte]; unfold Draw.prob
        refine ((uniformCoset c V).mean_congr fun r _ => ?_).trans_le ((uniformCoset c V).mean_const 0).le
        have hnot : (⟨i, x⟩ : Oracles.Key O) ∉ unopenedLeafKeys T S (fun p => (p, base p + E p r)) := by
          simp only [unopenedLeafKeys, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, not_exists, not_and]
          intro p _ hp; exact hi (congrArg Sigma.fst hp).symm
        simp [hnot]) ℓ
  simpa [totalWork_indicator_eq_freshCount] using hsub

theorem positionIndexed_leafDisj_prob_le {O : Oracles} {Digest Payload R : Type}
    [AddCommGroup R] [Module F R] [Fintype R] [AddCommGroup Payload] [Module F Payload]
    {d : ℕ} {H : DigestHash O Digest} (T : TreeSpec H (BitPath d × Payload))
    (base : BitPath d → Payload) (E : BitPath d → R →ₗ[F] Payload)
    (hne : ∀ p, ∃ v : R, E p v ≠ 0) (ℓ₀ : Log O) :
    (Draw.uniform R).prob (fun r =>
      ¬ Disjoint (leafKeys T (fun p => (p, base p + E p r))) (Log.keysOf ℓ₀)) ≤
      (Log.freshCount T.leafIdx ℓ₀ : ℝ) * (1 / (Fintype.card F : ℝ)) := by
  let _ : Fintype (⊤ : Submodule F R) := inferInstance
  have h1 : (Draw.uniform R).prob (fun r =>
        ¬ Disjoint (leafKeys T (fun p => (p, base p + E p r))) (Log.keysOf ℓ₀)) ≤
      (Draw.uniform R).mean (fun r =>
        hitCount (unopenedLeafKeys T (fun _ => False) (fun p => (p, base p + E p r))) ℓ₀) := by
    unfold Draw.prob
    refine (Draw.uniform R).mean_mono fun r _ => ?_
    have hall : unopenedLeafKeys T (fun _ => False) (fun p => (p, base p + E p r)) =
        leafKeys T (fun p => (p, base p + E p r)) := by
      ext k; simp [unopenedLeafKeys, leafKeys]
    rw [hall]; convert not_disjoint_le_hitCount _ ℓ₀
  refine h1.trans ?_
  rw [← mean_uniformCoset_top (F := F) (R := R)]
  exact positionIndexed_hitCount_coset_mean_le T (0 : R) (⊤ : Submodule F R) (fun _ => False)
    base E (fun p _ => by rcases hne p with ⟨v, hv⟩; exact ⟨v, trivial, hv⟩) ℓ₀

/-! ## 2. One-shot affine Merkle hiding wrapper -/

theorem linear_merkle_hiding {O : Oracles} {Digest Payload R : Type}
    [AddCommGroup R] [Module F R] [AddCommGroup Payload] [Module F Payload]
    {d : ℕ} {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H (BitPath d × Payload)) (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR,
      (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (c : R) (V : Submodule F R) [Fintype V]
    (S : BitPath d → Prop)
    (base : BitPath d → Payload) (E : BitPath d → R →ₗ[F] Payload)
    (hopen : ∀ p, S p → ∀ v ∈ V, E p v = 0)
    (hne : ∀ p, ¬ S p → ∃ v ∈ V, E p v ≠ 0)
    (ℓ₀ : Log O)
    (D : Digest × (BitPath d → Option (MerkleProof Digest d)) → PAlgo O Bool) :
    |(uniformCoset c V).mean (fun r =>
        evalProb (commitTree T d (fun p => (p, base p + E p r)) >>= fun res =>
            D (res.1, restrictOpenings S res.2))
          ℓ₀ (fun _ b => b = true)) -
      evalProb (simCommitTree T digestDraw d S (fun p => (p, base p + E p c)) >>= D)
        ℓ₀ (fun _ b => b = true)| ≤
      treeHidingErr H hMax d +
      totalWork (merkleWorkRate T d (1 / (Fintype.card F : ℝ))) ℓ₀ +
      postWorkFrom (merkleWorkRate T d (1 / (Fintype.card F : ℝ)))
        (SimAlgo.ofPAlgo (simCommitTree T digestDraw d S (fun p => (p, base p + E p c))))
        ℓ₀ D := by
  refine merkle_commit_hiding T huni hHash hsep (uniformCoset c V) d S
    (fun r p => (p, base p + E p r)) (fun p => (p, base p + E p c))
    ?_ ?_ (1 / (Fintype.card F : ℝ))
    (positionIndexed_leaf_guessing_le T c V S base E hne) ℓ₀ D
  · intro r hr p hp
    rcases mem_uniformCoset_support hr with ⟨v, hv, rfl⟩
    simp [map_add, hopen p hp v hv]
  · intro r _ p₁ p₂ h
    exact (Prod.mk.inj h).1

/-! ## 3. Single-stage protocol & certificate over arbitrary `Oracles` -/

/-- Pure protocol description for a single-stage linear-affine unsalted Merkle protocol
over arbitrary `Oracles` (zero proof fields). -/
structure LinearMerkleProtocol (F : Type*) [Field F] [Fintype F]
    {O : Oracles} {Digest Payload X : Type} (R Tr : Type) {W : X → Type}
    [AddCommGroup R] [Module F R] [Fintype R]
    [AddCommGroup Tr] [Module F Tr] [Fintype Tr]
    [AddCommGroup Payload] [Module F Payload]
    {d : ℕ} {H : DigestHash O Digest} (T : TreeSpec H (BitPath d × Payload)) where
  tr₀ : (x : X) → W x → Tr
  L_tr : X → R →ₗ[F] Tr
  base : (x : X) → W x → BitPath d → Payload
  E : X → BitPath d → R →ₗ[F] Payload
  S : X → Tr → BitPath d → Prop
  simOpen : X → Tr → BitPath d → Payload

namespace LinearMerkleProtocol

variable {O : Oracles} {Digest Payload R Tr X : Type} {W : X → Type}
  [AddCommGroup R] [Module F R] [Fintype R]
  [AddCommGroup Tr] [Module F Tr] [Fintype Tr]
  [AddCommGroup Payload] [Module F Payload]
  {d : ℕ} {H : DigestHash O Digest} {T : TreeSpec H (BitPath d × Payload)}

def prove (P : LinearMerkleProtocol F R Tr T (W := W)) (x : X) (w : W x) :
    PAlgo O (Tr × Digest × (BitPath d → Option (MerkleProof Digest d))) := do
  let r ← PAlgo.draw (Draw.uniform R)
  let tr := P.tr₀ x w + P.L_tr x r
  let res ← commitTree T d (fun p => (p, P.base x w p + P.E x p r))
  pure (tr, res.1, restrictOpenings (P.S x tr) res.2)

def sim (P : LinearMerkleProtocol F R Tr T (W := W)) (digestDraw : Draw Digest) (x : X) :
    SimAlgo O (Tr × Digest × (BitPath d → Option (MerkleProof Digest d))) := do
  let tr ← SimAlgo.draw (Draw.uniform Tr)
  let res ← SimAlgo.ofPAlgo
    (simCommitTree T digestDraw d (P.S x tr) (fun p => (p, P.simOpen x tr p)))
  pure (tr, res)

structure IsZK (P : LinearMerkleProtocol F R Tr T (W := W))
    (Rel : (x : X) → W x → Prop) where
  s_tr : X → Tr → R
  s_tr_right_inv : ∀ x tr, P.L_tr x (s_tr x tr) = tr
  opened_determined : ∀ x w, Rel x w → ∀ r p,
    P.S x (P.tr₀ x w + P.L_tr x r) p →
      P.base x w p + P.E x p r = P.simOpen x (P.tr₀ x w + P.L_tr x r) p
  unopened_nonvanishing : ∀ x tr p, ¬ P.S x tr p →
    ∃ v ∈ LinearMap.ker (P.L_tr x), P.E x p v ≠ 0

theorem zeroKnowledgeFrom (P : LinearMerkleProtocol F R Tr T (W := W))
    {Rel : (x : X) → W x → Prop} (hzk : P.IsZK Rel)
    {digestDraw : Draw Digest} (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR,
      (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩) :
    ZeroKnowledgeFrom Rel P.prove (P.sim digestDraw)
      (treeHidingErr H hMax d)
      (merkleWorkRate T d (1 / (Fintype.card F : ℝ)))
      (merkleWorkRate T d (1 / (Fintype.card F : ℝ))) := by
  intro x w hR ℓ₀ _hnd D
  let _ : Fintype (LinearMap.ker (P.L_tr x) : Submodule F R) := inferInstance
  have hreal : evalProb (P.prove x w >>= D) ℓ₀ (fun _ b => b = true) =
      (Draw.uniform Tr).mean (fun tr =>
        (uniformCoset (hzk.s_tr x (tr - P.tr₀ x w)) (LinearMap.ker (P.L_tr x))).mean (fun r =>
          evalProb (commitTree T d (fun p => (p, P.base x w p + P.E x p r)) >>= fun res =>
              D (tr, res.1, restrictOpenings (P.S x tr) res.2))
            ℓ₀ (fun _ b => b = true))) := by
    have hlhs : evalProb (P.prove x w >>= D) ℓ₀ (fun _ b => b = true) =
        (Draw.uniform R).mean (fun r =>
          evalProb (commitTree T d (fun p => (p, P.base x w p + P.E x p r)) >>= fun res =>
              D (P.tr₀ x w + P.L_tr x r, res.1,
                restrictOpenings (P.S x (P.tr₀ x w + P.L_tr x r)) res.2))
            ℓ₀ (fun _ b => b = true)) := by
      unfold prove
      rw [evalProb_bind]
      simp only [PAlgo.draw, evalMean.bind_eq, evalMean, evalMean.pure_eq, evalProb_bind]
    rw [hlhs]
    exact linear_surjection_top (P.L_tr x) (P.tr₀ x w) (hzk.s_tr x) (hzk.s_tr_right_inv x)
      (fun tr r => evalProb (commitTree T d (fun p => (p, P.base x w p + P.E x p r)) >>= fun res =>
        D (tr, res.1, restrictOpenings (P.S x tr) res.2)) ℓ₀ (fun _ b => b = true))
  have hideal : evalSimProb (P.sim digestDraw x >>= fun π => SimAlgo.ofPAlgo (D π))
        ℓ₀ (fun _ b => b = true) =
      (Draw.uniform Tr).mean (fun tr =>
        evalProb (simCommitTree T digestDraw d (P.S x tr) (fun p => (p, P.simOpen x tr p)) >>=
            fun res => D (tr, res))
          ℓ₀ (fun _ b => b = true)) := by
    unfold sim evalSimProb
    simp only [SimAlgo.draw, evalSimMean.bind_eq, evalSimMean, evalSimMean.ofPAlgo_eq,
      Pure.pure, evalProb_bind]
    rfl
  have hpost : postWorkFrom (merkleWorkRate T d (1 / (Fintype.card F : ℝ)))
        (P.sim digestDraw x) ℓ₀ D =
      (Draw.uniform Tr).mean (fun tr =>
        postWorkFrom (merkleWorkRate T d (1 / (Fintype.card F : ℝ)))
          (SimAlgo.ofPAlgo (simCommitTree T digestDraw d (P.S x tr)
            (fun p => (p, P.simOpen x tr p))))
          ℓ₀ (fun res => D (tr, res))) := by
    unfold postWorkFrom sim
    simp only [SimAlgo.draw, evalSimMean.bind_eq, evalSimMean, evalSimMean.ofPAlgo_eq,
      Pure.pure]
  rw [hreal, hideal, ← (Draw.uniform Tr).mean_sub]
  refine (Draw.abs_mean_le (Draw.uniform Tr) _).trans ?_
  calc
    (Draw.uniform Tr).mean (fun tr =>
        |(uniformCoset (hzk.s_tr x (tr - P.tr₀ x w)) (LinearMap.ker (P.L_tr x))).mean (fun r =>
            evalProb (commitTree T d (fun p => (p, P.base x w p + P.E x p r)) >>= fun res =>
                D (tr, res.1, restrictOpenings (P.S x tr) res.2))
              ℓ₀ (fun _ b => b = true)) -
          evalProb (simCommitTree T digestDraw d (P.S x tr) (fun p => (p, P.simOpen x tr p)) >>=
              fun res => D (tr, res))
            ℓ₀ (fun _ b => b = true)|)
      ≤ (Draw.uniform Tr).mean (fun tr =>
          treeHidingErr H hMax d +
          totalWork (merkleWorkRate T d (1 / (Fintype.card F : ℝ))) ℓ₀ +
          postWorkFrom (merkleWorkRate T d (1 / (Fintype.card F : ℝ)))
            (SimAlgo.ofPAlgo (simCommitTree T digestDraw d (P.S x tr)
              (fun p => (p, P.simOpen x tr p))))
            ℓ₀ (fun res => D (tr, res))) := by
        refine (Draw.uniform Tr).mean_mono fun tr _ => ?_
        let c := hzk.s_tr x (tr - P.tr₀ x w)
        have htr_c : P.tr₀ x w + P.L_tr x c = tr := by
          simp [c, hzk.s_tr_right_inv]
        have hopen_sim : ∀ r ∈ (uniformCoset c (LinearMap.ker (P.L_tr x))).support,
            ∀ p, P.S x tr p →
              (p, P.base x w p + P.E x p r) = (p, P.simOpen x tr p) := by
          intro r hr p hp
          rcases mem_uniformCoset_support hr with ⟨v, hv, rfl⟩
          have htr_r : P.tr₀ x w + P.L_tr x (c + v) = tr := by
            rw [map_add, LinearMap.mem_ker.mp hv, add_zero, htr_c]
          have hdet := hzk.opened_determined x w hR (c + v) p (by rwa [htr_r])
          rw [htr_r] at hdet
          exact Prod.ext rfl hdet
        exact merkle_commit_hiding T huni hHash hsep
          (uniformCoset c (LinearMap.ker (P.L_tr x))) d (P.S x tr)
          (fun r p => (p, P.base x w p + P.E x p r))
          (fun p => (p, P.simOpen x tr p))
          hopen_sim
          (fun _ _ _ _ h => (Prod.mk.inj h).1)
          (1 / (Fintype.card F : ℝ))
          (positionIndexed_leaf_guessing_le T c (LinearMap.ker (P.L_tr x)) (P.S x tr)
            (P.base x w) (P.E x) (hzk.unopened_nonvanishing x tr))
          ℓ₀ (fun res => D (tr, res))
    _ = treeHidingErr H hMax d +
        totalWork (merkleWorkRate T d (1 / (Fintype.card F : ℝ))) ℓ₀ +
        postWorkFrom (merkleWorkRate T d (1 / (Fintype.card F : ℝ)))
          (P.sim digestDraw x) ℓ₀ D := by
        rw [Draw.mean_add, Draw.mean_add, Draw.mean_const, Draw.mean_const, ← hpost]

theorem zeroKnowledge (P : LinearMerkleProtocol F R Tr T (W := W))
    {Rel : (x : X) → W x → Prop} (hzk : P.IsZK Rel)
    {digestDraw : Draw Digest} (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR,
      (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩) :
    ZeroKnowledge Rel P.prove (P.sim digestDraw)
      (treeHidingErr H hMax d)
      (merkleWorkRate T d (1 / (Fintype.card F : ℝ)))
      (merkleWorkRate T d (1 / (Fintype.card F : ℝ))) :=
  zeroKnowledge_of_zeroKnowledgeFrom (P.zeroKnowledgeFrom hzk huni hHash hsep)

end LinearMerkleProtocol

end
end Drift.LinearZK
