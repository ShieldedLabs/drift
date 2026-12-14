module

public import library.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section
namespace DriftLab.Binary
open scoped Classical
open Finset

variable {F : Type} [Field F] {m n k : ℕ}

private theorem split_sum (f : Bits (n+1) → F) :
    ∑ i, f i = (∑ i, f (Fin.cons false i)) + ∑ i, f (Fin.cons true i) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool)
    (fun z => f (Fin.cons z.1 z.2)) f (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

theorem eval_fold (p : Point F m n) (t : Table F m (n+1)) (r : F) :
    eval p (fold r t) = (1-r) * eval p (side false t) + r * eval p (side true t) := by
  simp only [eval, fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem eval_split (a : Evaluation F m (n+1)) (t : Table F m (n+1)) :
    eval a.point t = eval (suffix a) (fold (a.point.1 0) t) := by
  rw [eval_fold, eval, split_sum]
  simp only [eval, weight, suffix, side, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [basis, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_def,
    Bool.false_eq_true, ↓reduceIte]
  ring

theorem Evaluation.honest {a : Evaluation F m (n+1)} {t : Table F m (n+1)}
    (h : a.holds t) (r : F) : (a.advance (slope a t) r).holds (fold r t) := by
  unfold holds at h
  simp only [holds, advance, slope, ← h, eval_split a t, eval_fold]
  ring

theorem Sum.batch_value (s : Sum F m n) (a : Fin k → Evaluation F m n)
    (w : Fin k → F) (t : Table F m n) :
    (s.batch a w).value t = s.value t + ∑ i, w i * eval (a i).point t := by
  simp only [value, batch, eval, add_mul, sum_mul, ← add_assoc, sum_add_distrib, mul_sum, mul_assoc]
  congr 1
  rw [sum_comm (f := fun l i => ∑ j, w l * (weight (a l).point i j * t i j))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Sum.batch_holds {s : Sum F m n} {t : Table F m n} {a : Fin k → Evaluation F m n}
    (h : s.holds t) (ha : ∀ i, (a i).holds t) (w : Fin k → F) : (s.batch a w).holds t := by
  unfold holds at *
  unfold Evaluation.holds at ha
  rw [batch_value, h]
  simp only [ha, batch]

/-- The public weights and table travel along the same line. -/
theorem Sum.honest {s : Sum F m (n+1)} {t : Table F m (n+1)}
    (h : s.holds t) (r : F) : (s.advance (s.message t) r).holds (fold r t) := by
  unfold holds at *
  rw [value, split_sum] at h
  simp only [advance, message, Cubic.atPoint, ← h, value, fold, side, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end DriftLab.Binary
