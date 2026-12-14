module

public import library.Adaptive
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
/-! A probe enables a menu of child keys. Before the probe, an already
answered child contributes its realized gain averaged over the unknown probe.
After the probe, an unanswered child reserves its conditional excess. -/
noncomputable section
namespace DriftLab.Probe
open Finset
open scoped Classical BigOperators
variable {P K C : Type} [Fintype P] [Fintype K] [Fintype C]
  (g : P → K → C → ℝ) (q : ℝ)

def excess (p : P) (k : K) := max 0 (q * (𝔼 c, g p k c) - 1)

def amount (known : Bool) (p : P) (k : K) : Option C → ℝ
  | some c => g p k c
  | none => if known then excess g q p k / q else 0

def value (x : Option P) (t : P → K → Option C) : ℝ :=
  match x with
  | none => 𝔼 p, ∑ k, amount g q false p k (t p k)
  | some p => ∑ k, amount g q true p k (t p k)

theorem empty : value g q none (fun _ _ => none) = 0 := by simp [value,amount]

variable (pos : 0 < q) (nn : ∀ p k c, 0 ≤ g p k c)
include pos nn

omit [Fintype P] [Fintype K] in
private theorem nonneg (b : Bool) (p : P) (k : K) (o : Option C) :
    0 ≤ amount g q b p k o := by
  cases o
  · cases b <;> simp only [amount,ite_true,Bool.false_eq_true,ite_false,excess] <;> positivity
  · exact nn ..

theorem positive (x : Option P) (t : P → K → Option C) : 0 ≤ value g q x t := by
  cases x with
  | none => exact expect_nonneg fun _ _ => sum_nonneg fun _ _ => nonneg g q pos nn ..
  | some => exact sum_nonneg fun _ _ => nonneg g q pos nn ..

theorem covers (p : P) (k : K) (t : P → K → Option C) {c : C} (h : t p k = some c) :
    g p k c ≤ value g q (some p) t := by
  unfold value
  have le := single_le_sum (f := fun j => amount g q true p j (t p j))
    (fun _ _ => nonneg g q pos nn ..) (mem_univ k)
  rwa [h,amount] at le

omit nn in
theorem parent (t : P → K → Option C) (bound : (𝔼 p, ∑ k, excess g q p k) ≤ 1) :
    (𝔼 p, value g q (some p) t) ≤ value g q none t + 1/q := by
  rw [← sub_le_iff_le_add',value,← expect_sub_distrib]
  refine le_trans ?_ (div_le_div_of_nonneg_right bound pos.le)
  rw [expect_div]
  apply expect_le_expect
  intro p _
  simp only [value,div_eq_mul_inv,sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  cases t p k with
  | some => simp only [amount,sub_self,excess]; positivity
  | none => simp [amount,div_eq_mul_inv]

omit nn in
theorem child [Nonempty C] (x : Option P) (t : P → K → Option C)
    (p : P) (k : K) (next : C → P → K → Option C)
    (miss : t p k = none) (hit : ∀ c, next c p k = some c)
    (same : ∀ c a b, (a,b) ≠ (p,k) → next c a b = t a b)
    (size : q ≤ Fintype.card P) (le : ∀ c, g p k c ≤ 1) :
    (𝔼 c, value g q x (next c)) ≤ value g q x t + 1/q := by
  let diff := fun (c : C) (z : Bool) (a : P) =>
    (∑ b, amount g q z a b (next c a b)) - ∑ b, amount g q z a b (t a b)
  have zero (c z a) (ne : a ≠ p) : diff c z a = 0 := by
    unfold diff
    simp only [fun b => same c a b (by simp [ne]),sub_self]
  have atP (c z) : diff c z p = g p k c - amount g q z p k none := by
    unfold diff
    rw [← sum_sub_distrib,sum_eq_single k]
    · rw [miss,hit,amount]
    · intro b _ ne
      rw [same c p b (by simp [ne]),sub_self]
    · simp
  rw [← sub_le_iff_le_add',← expect_const (univ_nonempty (α := C)) (value g q x t),← expect_sub_distrib]
  cases x with
  | none =>
    apply expect_le univ_nonempty
    intro c _
    simp only [value,← expect_sub_distrib]
    change (𝔼 a, diff c false a) ≤ _
    rw [expect_eq_sum_div_card,card_univ,sum_eq_single p,atP]
    · simp only [amount,Bool.false_eq_true,ite_false,sub_zero]
      exact (div_le_div_of_nonneg_right (le c) (pos.le.trans size)).trans (one_div_le_one_div_of_le pos size)
    · exact fun a _ => zero c false a
    · simp
  | some a =>
    change (𝔼 c, diff c true a) ≤ _
    by_cases eq : a = p
    · subst a
      simp only [atP,amount,ite_true,expect_sub_distrib,expect_const univ_nonempty]
      rw [sub_le_iff_le_add,← add_div,le_div_iff₀' pos]
      unfold excess
      linarith [le_max_right (0:ℝ) (q * (𝔼 c, g p k c) - 1)]
    · simp only [fun c => zero c true a eq,expect_const univ_nonempty]
      positivity

end DriftLab.Probe
