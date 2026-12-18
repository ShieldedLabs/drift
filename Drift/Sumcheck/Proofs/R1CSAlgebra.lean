module

public import Drift.Sumcheck.R1CS
import Mathlib.Algebra.CharP.Two

@[expose] public section
noncomputable section
namespace Drift.R1CS
open Binary Polynomial Finset
open scoped Classical

variable {F H : Type} [Field F] {n p t b d : ℕ} (I : Instance H n p t)
  (nodes : LaneSkip.Nodes F)

/-- Expansion in the coordinate bits, without assuming the witness is valid. -/
private def Expands (f : Bits n → F) :=
  ∀ w, f w = ∑ j, f (unitBit j) * bit (w j)

private theorem plus {f g : Bits n → F} (hf : Expands f) (hg : Expands g) :
    Expands (fun w => f w + g w) := by
  intro w
  simp only [add_mul, sum_add_distrib, ← hf w, ← hg w]

private theorem scale (a : F) {f : Bits n → F} (hf : Expands f) :
    Expands (fun w => a * f w) := by
  intro w
  simp only [hf w, mul_sum, mul_assoc]

private theorem total {J : Type} [Fintype J] {f : J → Bits n → F} (h : ∀ i, Expands (f i)) :
    Expands (fun w => ∑ i, f i w) := by
  intro w
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  exact sum_congr rfl fun i _ => h i w

private theorem interpolate (z : F) {f : Bits n → Fin 64 → F}
    (h : ∀ i, Expands (fun w => f w i)) :
    Expands (fun w => (LaneSkip.extend nodes (f w)).eval z) := by
  simp only [LaneSkip.extend, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  apply total
  intro i
  simp_rw [mul_comm (f _ i)]
  exact scale _ (h i)

private theorem path (q : Path F b d) {f : Bits n → Cube b F}
    (h : ∀ i, Expands (fun w => f w i)) (j : Bits d) :
    Expands (fun w => q.apply (f w) j) := by
  induction q with
  | start => exact h j
  | push q r ih =>
    exact plus (scale (1-r) (ih (Fin.cons false j))) (scale r (ih (Fin.cons true j)))

variable [CharP F 2]

private theorem form (l : List (Fin n)) : Expands (F := F) (fun w => bit (parity w l)) := by
  induction l with
  | nil => intro w; simp [parity, bit]
  | cons j l ih =>
    have xor (a b : Bool) : bit (a ^^ b) = (bit a + bit b : F) := by
      cases a <;> cases b <;> simp [bit, CharTwo.add_self_eq_zero]
    simp only [parity, List.foldr_cons, xor]
    apply plus _ ih
    intro w
    simp only [unitBit, bit, decide_eq_true_eq, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem contraction (x : Terminal H F (p+t)) (m : F × F) (r : Mix F) (w : Bits n) :
    (∑ j, (transpose I nodes x m r).coeff j * bit (w j)) = lhs I nodes x r w := by
  suffices h : Expands (lhs I nodes x r) from (h w).symm
  unfold lhs values Sumcheck.Tables.atPath LaneSkip.evaluate lanes copyValue copies
  apply plus
  · apply plus
    · apply plus
      · apply path
        intro j
        apply interpolate
        exact fun _ => form _
      · apply scale
        apply path
        intro j
        apply interpolate
        exact fun _ => form _
    · apply scale
      apply scale
      apply path
      intro j
      apply interpolate
      exact fun _ => form _
  · apply scale
    apply interpolate
    intro i
    apply total
    exact fun _ => scale _ (form _)

end Drift.R1CS
