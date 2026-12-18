module

public import Drift.Folding.Proofs.Folding
import Drift.Coding.Proofs.Projection
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Drift
open Binary Finset
open scoped Classical
variable {F : Type} [Field F] {m n k : ℕ}

namespace Binary.Sum
open Polynomial

private def curve (g : Cubic F) (y : F) : F[X] :=
  (1-X) * C g.atZero + X * C (y - g.atZero) +
    X * (X-1) * (C g.constant + X * C g.slope)

private theorem degree_curve (g : Cubic F) (y : F) : (curve g y).natDegree ≤ 3 := by
  unfold curve
  compute_degree!

private theorem eval_curve (g : Cubic F) (y r : F) :
    (curve g y).eval r = g.atPoint y r := by simp [curve, Cubic.atPoint, -X_mul_C]

theorem false_sum [Fintype F] (s : Binary.Sum F m (n+1)) (t : Table F m (n+1))
    (bad : ¬s.holds t) (g : Cubic F) :
    #{r : F | (s.advance g r).holds (fold r t)} ≤ 3 := by
  let a := curve (s.message t) (s.value t)
  let b := curve g s.target
  have ne : a ≠ b := by
    intro same
    apply bad
    calc
      _ = a.eval 0 + a.eval 1 := by simp [a, eval_curve, Cubic.atPoint]
      _ = s.target := by simp [same, b, eval_curve, Cubic.atPoint]
  refine le_trans (card_le_degree_of_subset_roots (p := a - b) ?_)
    ((natDegree_sub_le _ _).trans (max_le (degree_curve _ _) (degree_curve _ _)))
  intro r hr
  have claim := (mem_filter.mp hr).2
  rw [mem_roots (sub_ne_zero.mpr ne), IsRoot, eval_sub, sub_eq_zero, eval_curve, eval_curve]
  have truth : ({s with target := s.value t}).holds t := rfl
  exact (honest truth r).symm.trans claim

/-- Only one independent coefficient is needed to rule out a false residual.
    Translating that coefficient injects (passing weights × F) into all weights. -/
theorem false_batch [Fintype F] (s : Binary.Sum F m n) (a : Fin k → Evaluation F m n)
    (t : Table F m n) (bad : ¬(s.holds t ∧ ∀ i, (a i).holds t)) :
    #{w : Fin k → F | (s.batch a w).holds t} * Fintype.card F ≤
      Fintype.card (Fin k → F) := by
  by_cases ha : ∀ i, (a i).holds t
  · have empty : ∀ w, ¬(s.batch a w).holds t := by
      intro w h
      apply bad
      unfold Evaluation.holds at ha
      unfold holds at *
      rw [batch_value] at h
      exact ⟨by simpa only [ha, batch, add_left_inj] using h,ha⟩
    simp [empty]
  obtain ⟨i,hi⟩ := not_forall.mp ha
  let e := fun i => eval (a i).point t - (a i).value
  have ne : e i ≠ 0 := sub_ne_zero.mpr hi
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (Coding.affine_bound e (s.target - s.value t) i ne)
  intro w hw
  have h := (mem_filter.mp hw).2
  unfold holds at h
  rw [batch_value] at h
  simp only [batch] at h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [e, mul_sub, sum_sub_distrib]
  linear_combination h

end Binary.Sum

namespace Folding
variable {s : Shape}

/-- All anchors are tested at the SAME r. A single wrong anchor restricts the
    whole intersection to at most one scalar, regardless of the fresh answers. -/
theorem false_anchor [Fintype F] (a : Evaluation F m (n+1)) (t : Table F m (n+1))
    (bad : ¬a.holds t) (δ : F) :
    #{r : F | (a.advance δ r).holds (fold r t)} ≤ 1 := by
  apply card_le_one.mpr
  intro r hr u hu
  by_contra ne
  apply bad
  have h := (mem_filter.mp hr).2
  have k := (mem_filter.mp hu).2
  simp only [Evaluation.holds, Evaluation.advance, eval_fold] at h k
  rw [Evaluation.holds, eval_split, eval_fold]
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination (a.point.1 0 - u) * h + (r - a.point.1 0) * k

/-- Before any batching of these new endpoints, simultaneous tests cost at
    most the cubic degree. No factor for the number of live equations. -/
theorem false_parent [Fintype F] (x : State F s (n+1)) (t : Table F s.m (n+1))
    (bad : ¬x.eligible t) (a : Packet F s) (p : Points F s n) (e : Reply F s n)
    (w : Weights F n (s.fresh n)) :
    #{r : F | (advance x a p e (0,r,w)).exact (fold r t)} ≤ 3 := by
  by_cases ok : x.ok
  · by_cases h : x.ready.holds t
    · have fails : ¬∀ i, (x.anchors i).holds t := fun ha => bad ⟨ok,h,ha⟩
      obtain ⟨i,hi⟩ := not_forall.mp fails
      exact (card_le_card (monotone_filter_right _ (fun r _ pass => pass.2.2.1 i))).trans
        ((false_anchor _ _ hi (a.2 i)).trans (by decide))
    · exact (card_le_card (monotone_filter_right _ (fun r _ pass => pass.2.1))).trans
        (Binary.Sum.false_sum _ _ h a.1)
  · simp [State.exact, advance, ok]

end Folding
end Drift
