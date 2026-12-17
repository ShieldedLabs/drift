import Drift.Core.Hidden
import Drift.Core.Spec.Merkle

/-!
# Leaf-only Merkle hiding

Run exactly the same parent algorithm on both sides. It can be any pure
function, including a compressing hash. We simulate the whole tree, so
the siblings for different openings are consistent by construction.
-/
namespace Drift.Core.Merkle
open Finset
open scoped Classical
noncomputable section
variable {O : Oracles} {D : Type} {d : ℕ} {B : Finset (Oracles.Key O)}

def tree (parent : D → D → PAlgo O D) :
    (n : ℕ) → (BitPath n → PAlgo O D) → PAlgo O (D × (BitPath n → MerkleProof D n))
  | 0, leaf => do
      let h ← leaf .nil
      pure (h, fun | .nil => .nil)
  | n + 1, leaf => do
      let l ← tree parent n (fun p => leaf (.cons false p))
      let r ← tree parent n (fun p => leaf (.cons true p))
      let h ← parent l.1 r.1
      pure (h, fun
        | .cons false p => .cons r.1 (l.2 p)
        | .cons true p => .cons l.1 (r.2 p))

def restrictOpenings (S : BitPath d → Prop)
    (pf : BitPath d → MerkleProof D d) : BitPath d → Option (MerkleProof D d) :=
  fun p => if S p then some (pf p) else none

def hiddenKeys (S : BitPath d → Prop) (key : BitPath d → Oracles.Key O) :=
  (univ.filter (fun p => ¬ S p)).image key

private theorem splitKeys (S : BitPath (d+1) → Prop) (key : BitPath (d+1) → Oracles.Key O) :
    hiddenKeys S key = hiddenKeys (S ∘ BitPath.cons false) (key ∘ BitPath.cons false) ∪
      hiddenKeys (S ∘ BitPath.cons true) (key ∘ BitPath.cons true) := by
  ext k
  simp only [hiddenKeys, mem_union, mem_image, mem_filter, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨p,hp,rfl⟩
    cases p with
    | cons b p => cases b <;> [exact Or.inl ⟨p,hp,rfl⟩; exact Or.inr ⟨p,hp,rfl⟩]
  · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact ⟨.cons false p,hp,rfl⟩
    · exact ⟨.cons true p,hp,rfl⟩

/-- An untouched parent step and disjoint child keys suffice at each fork. -/
theorem hides_tree (parent : D → D → PAlgo O D)
    (safe : ∀ a b, HidesP B ∅ (parent a b) (parent a b))
    (S : BitPath d → Prop) (key : BitPath d → Oracles.Key O)
    (inj : Function.Injective key) (sub : hiddenKeys S key ⊆ B)
    (real sim : BitPath d → PAlgo O D)
    (hleaf : ∀ p, HidesP B (if S p then ∅ else {key p}) (real p) (sim p)) :
    HidesP B (hiddenKeys S key) (tree parent d real) (tree parent d sim) := by
  induction d with
  | zero =>
    have hk : hiddenKeys S key = if S .nil then ∅ else {key .nil} := by
      ext k
      simp only [hiddenKeys, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨p,hp,rfl⟩; cases p; simp [hp]
      · split <;> simp_all
        exact fun e => ⟨.nil, by assumption, rfl⟩
    rw [hk, tree, tree]
    exact HidesP.map (hleaf .nil) (fun h => (h, fun | .nil => MerkleProof.nil) : D → D × (BitPath 0 → MerkleProof D 0))
  | succ n ih =>
    rw [splitKeys] at sub ⊢
    rw [union_subset_iff] at sub
    have child (b : Bool) := ih (S ∘ BitPath.cons b) (key ∘ BitPath.cons b)
      (inj.comp (by intro x y e; cases e; rfl))
    have l := child false sub.1 (real ∘ BitPath.cons false) (sim ∘ BitPath.cons false)
      (fun p => hleaf (.cons false p))
    have r := child true sub.2 (real ∘ BitPath.cons true) (sim ∘ BitPath.cons true)
      (fun p => hleaf (.cons true p))
    simp only [tree]
    refine HidesP.bind l (fun a => ?_) sub.2 ?_
    · rw [← union_empty (hiddenKeys _ _)]
      refine HidesP.bind r (fun b => ?_) (empty_subset _) (disjoint_empty_right _)
      apply HidesP.map (safe a.1 b.1)
    · rw [disjoint_left]
      intro k h g
      obtain ⟨p,_,rfl⟩ := mem_image.mp h
      obtain ⟨q,_,e⟩ := mem_image.mp g
      cases inj e

/-- Hash the public leaves and sample private digests without their preimages. -/
def simulateTree (parent : D → D → PAlgo O D) (draw : Draw D)
    (S : BitPath d → Prop) (opened : BitPath d → PAlgo O D) := do
  let r ← tree parent d (fun p => if S p then opened p else PAlgo.draw draw)
  pure (r.1, restrictOpenings S r.2)

theorem hides_openings (parent : D → D → PAlgo O D)
    (safe : ∀ a b, HidesP B ∅ (parent a b) (parent a b))
    (i : O.Idx) (out : O.Out i → D) (draw : Draw D)
    (law : ∀ x f, (O.dist i x).mean (fun y => f (out y)) = draw.mean f)
    (S : BitPath d → Prop) (real opened : BitPath d → O.In i)
    (inj : Function.Injective real) (agree : ∀ p, S p → real p = opened p)
    (scope : ∀ p, (⟨i,real p⟩ : Oracles.Key O) ∈ B ↔ ¬ S p) :
    HidesP B (hiddenKeys S (fun p => ⟨i, real p⟩))
      (tree parent d (fun p => PAlgo.call i (real p) >>= fun y => pure (out y)) >>= fun r =>
        pure (r.1, restrictOpenings S r.2))
      (simulateTree parent draw S (fun p => PAlgo.call i (opened p) >>= fun y => pure (out y))) := by
  unfold simulateTree
  refine HidesP.map (hides_tree parent safe S _ ?_ ?_ _ _ ?_) (fun r => (r.1, restrictOpenings S r.2))
  · intro p q e
    exact inj (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  · intro k h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (scope p).mpr (mem_filter.mp hp).2
  · intro p
    by_cases h : S p
    · simp only [h, ↓reduceIte, ← agree p h]
      have hx := mt (scope p).mp (not_not.mpr h)
      exact HidesP.map (p := PAlgo.call i (real p)) (q := PAlgo.call i (real p))
        (Hides.query hx) out
    · simp only [h, ↓reduceIte]
      exact Hides.secret ((scope p).mpr h) out draw (law _)

end
end Drift.Core.Merkle
