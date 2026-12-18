module

public import Drift.Folding.Stage
public import Drift.Coding.Proofs.Inherited
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
/-! Translate the pathwise pair count to the actual inherited equations. -/
noncomputable section
namespace Drift.Folding
open Binary Coding Finset
open scoped Classical
variable {F I : Type} [Field F] [Fintype F] [Fintype I] {s : Shape} {n : ℕ}
    (v : View F I s.m s.depth) (x : State F s (n+1))

theorem pin_unique (good : v.ambiguity s.depth (fun i => (x.pins i).point) = 0) :
    ∀ a b, x.pinned v a → x.pinned v b → a = b := by
  intro a b ha hb
  apply v.unique_pin _ good (mem_filter.mpr ⟨mem_univ _, ha.1.2⟩)
    (mem_filter.mpr ⟨mem_univ _, hb.1.2⟩)
  funext i
  exact (ha.2 i).trans (hb.2 i).symm

variable (a : Packet F s)

/-- Fixed before the fresh draw. Keep even candidates failing the ordinary test. -/
def pool (r : F) :=
  (v.candidates (x.path.push r)).filter fun h =>
    ∀ i, ((x.anchors i).advance (a.2 i) r).holds h

def poolSize := ∑ r, (pool v x a r).card

theorem pool_caps {C L : ℕ} (good : v.ambiguity n (fun i => (x.pins i).point) ≤ C)
    (lists : ∀ p : Path F s.depth n, (v.candidates p).card ≤ L) :
    poolSize v x a ≤ Fintype.card F * L ∧
    poolSize v x a ≤ Fintype.card F + C ∧
    poolSize v x a ^ 2 ≤ Fintype.card F * (poolSize v x a + 2*C) := by
  have sub (r : F) : pool v x a r ⊆ v.candidates (x.path.push r) := filter_subset _ _
  constructor
  · have le (r : F) : (pool v x a r).card ≤ L := (card_le_card (sub r)).trans (lists _)
    simpa [poolSize] using sum_le_sum (s := univ) (fun r _ => le r)
  · apply pool_bound (fun r => (pool v x a r).card)
    refine (v.inherited_pairs _ x.path _ sub ?_).trans good
    intro r u hu t ht
    funext i
    exact ((mem_filter.mp hu).2 i).trans ((mem_filter.mp ht).2 i).symm

end Drift.Folding
