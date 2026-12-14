module

public import library.Binary
public import Mathlib.Algebra.Module.LinearMap.Defs
public import library.Coding.Sampling
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
/-! Collision bounds for multilinear probes. All averages are finite and uniform. -/
noncomputable section
namespace DriftLab.Coding
open Finset Binary
open scoped Classical BigOperators

variable {F : Type} [Field F] {m n k : ℕ}

def mle (z : Fin n → F) (t : Cube n F) := ∑ i, basis z i * t i

private theorem split_mle (a : F) (z : Fin n → F) (t : Cube (n+1) F) :
    mle (Fin.cons a z) t = (1-a) * mle z (side false t) + a * mle z (side true t) := by
  unfold mle
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool)
    (fun x => basis (Fin.cons a z) (Fin.cons x.1 x.2) * t (Fin.cons x.1 x.2))
    _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp [side, basis, Fin.prod_univ_succ, mul_sum, mul_assoc]

variable [Fintype F]

theorem cube_zero (t : Cube n F) (nz : t ≠ 0) :
    chance (fun z => mle z t = 0) ≤ (n : ℝ) / Fintype.card F := by
  induction n with
  | zero =>
    have h : t default ≠ 0 := fun ht => nz (funext fun i => by
      rw [Subsingleton.elim i default]; exact ht)
    simp [chance, mle, basis]
    split
    · rename_i eq
      exact (h ((congrArg t (Subsingleton.elim _ _)).trans eq)).elim
    · exact le_rfl
  | succ n ih =>
    obtain ⟨b,hb⟩ : ∃ b, side b t ≠ 0 := by
      by_contra! h
      apply nz
      funext i
      simpa [side] using congrFun (h (i 0)) (Fin.tail i)
    let P := fun x : F × (Fin n → F) => mle (Fin.cons x.1 x.2) t = 0
    have eq : chance (fun z => mle z t = 0) = chance P :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ => F) _ _ (fun _ => rfl)).symm
    rw [eq, Nat.cast_succ, add_comm, add_div]
    refine (condition P (fun z => mle z (side b t) = 0)
      (by positivity : 0 ≤ (1 : ℝ) / Fintype.card F) ?_).trans (add_le_add_right (ih _ hb) _)
    intro z good
    rw [chance_eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_cast
    apply card_le_one.mpr
    intro r hr u hu
    by_contra ne
    apply good
    have h := (mem_filter.mp hr).2
    have k := (mem_filter.mp hu).2
    simp only [P, split_mle] at h k
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    cases b
    · linear_combination -u * h + r * k
    · linear_combination (1-u) * h - (1-r) * k

theorem eval_zero (t : Table F m n) (nz : t ≠ 0) :
    chance (fun z => eval z t = 0) ≤ ((n : ℝ) + m) / Fintype.card F := by
  obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := Function.ne_iff.mp nz
  rw [add_div]
  refine (condition _ (fun z => mle z (t i) = 0) (by positivity :
    0 ≤ (n : ℝ) / Fintype.card F) ?_).trans (add_le_add_right (cube_zero _ hi) _)
  intro z good
  have h : (fun j => mle z (t j)) ≠ 0 := fun eq => good (congrFun eq i)
  simpa only [eval, weight, mle, mul_sum, mul_assoc] using cube_zero _ h

/-- A vector of evaluations is one linear map on a table. -/
def probe (z : Fin k → Point F m n) : Table F m n →ₗ[F] (Fin k → F) where
  toFun t i := eval (z i) t
  map_add' a b := by ext; simp [eval, mul_add, sum_add_distrib]
  map_smul' r a := by ext; simp [eval, mul_sum, mul_left_comm]

theorem probe_zero (t : Table F m n) (nz : t ≠ 0) (k : ℕ) :
    chance (fun z : Fin k → Point F m n => probe z t = 0) ≤
      (((n : ℝ) + m) / Fintype.card F) ^ k := by
  have eq (z : Fin k → Point F m n) : probe z t = 0 ↔ ∀ i, eval (z i) t = 0 := funext_iff
  simp_rw [eq]
  rw [independent (fun z => eval z t = 0)]
  exact pow_le_pow_left₀ (by unfold chance; exact expect_nonneg fun _ _ => by split <;> simp)
    (eval_zero t nz) _

end DriftLab.Coding
