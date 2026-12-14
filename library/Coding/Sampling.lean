module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace DriftLab.Coding
open Finset
open scoped Classical BigOperators
variable {A B : Type} [Fintype A] [Fintype B]

def chance (P : A → Prop) := 𝔼 a, if P a then (1 : ℝ) else 0

theorem chance_eq (P : A → Prop) :
    chance P = (#{a | P a} : ℝ) / Fintype.card A := by
  simp [chance, expect_eq_sum_div_card]

theorem independent (P : A → Prop) (k : ℕ) :
    chance (fun p : Fin k → A => ∀ i, P (p i)) = chance P ^ k := by
  let e : {p : Fin k → A // ∀ i, P (p i)} ≃ (Fin k → {a // P a}) := Equiv.subtypePiEquivPi
  rw [chance_eq, chance_eq, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
  simp [div_pow]

theorem chance_prod (P : A × B → Prop) :
    chance P = 𝔼 b, chance (fun a => P (a,b)) := by
  unfold chance
  rw [← univ_product_univ, expect_product, expect_comm]

theorem condition [Nonempty A] [Nonempty B] (P : A × B → Prop) (bad : B → Prop)
    {ε : ℝ} (pos : 0 ≤ ε) (ok : ∀ b, ¬bad b → chance (fun a => P (a,b)) ≤ ε) :
    chance P ≤ ε + chance bad := by
  rw [chance_prod, chance, ← expect_const (univ_nonempty (α := B)) ε, ← expect_add_distrib]
  refine expect_le_expect fun b _ => ?_
  split
  · exact le_trans (expect_le univ_nonempty (fun _ _ => by split <;> simp)) (le_add_of_nonneg_left pos)
  · simpa using ok b ‹_›
/-- No independence between the events is required. -/
theorem union_bound (P : B → A → Prop) :
    chance (fun z => ∃ i, P i z) ≤ ∑ i, chance (P i) := by
  unfold chance
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro z _
  split
  · rename_i hit
    obtain ⟨i,hi⟩ := hit
    simpa only [ite_eq_left hi] using
      (single_le_sum (f := fun j => if P j z then (1 : ℝ) else 0)
        (fun _ _ => by split <;> simp) (mem_univ i))
  · exact sum_nonneg fun _ _ => by split <;> simp

end DriftLab.Coding
