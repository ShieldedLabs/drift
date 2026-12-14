module

public import library.Coding.Sampling
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
/-! Unordered collisions and the size of a family of selected fibers. -/
noncomputable section
namespace DriftLab.Coding
open Finset
open scoped Classical BigOperators
variable {M Y Z R : Type} [Fintype M] [Fintype Z]

/-- An arbitrary enumeration serves only to count each unordered pair once. -/
def pairs (S : Finset M) :=
  let _ : LinearOrder M := (Fintype.equivFin M).linearOrder
  {p ∈ S ×ˢ S | p.1 < p.2}

def collisions (S : Finset M) (f : M → Y) :=
  #{p ∈ pairs S | f p.1 = f p.2}

theorem collisions_le (S : Finset M) (f : M → Y) : collisions S f ≤ S.card.choose 2 := by
  let _ : LinearOrder M := (Fintype.equivFin M).linearOrder
  exact (card_filter_le _ _).trans card_product_filter_lt.le

theorem fiber_bound {S T : Finset M} (f : M → Y) (sub : T ⊆ S)
    (same : ∀ x ∈ T, ∀ y ∈ T, f x = f y) :
    T.card.choose 2 ≤ collisions S f := by
  let _ : LinearOrder M := (Fintype.equivFin M).linearOrder
  rw [← card_product_filter_lt]
  unfold collisions pairs
  apply card_le_card
  intro p hp
  obtain ⟨h,lt⟩ := mem_filter.mp hp
  obtain ⟨x,y⟩ := mem_product.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨sub x,sub y⟩,lt⟩,same _ x _ y⟩

theorem collision_bound (S : Finset M) (f : Z → M → Y) {ε : ℝ}
    (hit : ∀ x y, x ≠ y → chance (fun z => f z x = f z y) ≤ ε) :
    (𝔼 z, (collisions S (f z) : ℝ)) ≤ S.card.choose 2 * ε := by
  let _ : LinearOrder M := (Fintype.equivFin M).linearOrder
  have size : (pairs S).card = S.card.choose 2 := card_product_filter_lt
  simp only [collisions, ← sum_boole, expect_sum_comm]
  rw [← size, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  unfold pairs at hp
  exact hit _ _ (ne_of_lt (mem_filter.mp hp).2)

theorem tail_bound (X : Z → ℕ) (c : ℕ) :
    chance (fun z => c < X z) * (c + 1 : ℝ) ≤ 𝔼 z, (X z : ℝ) := by
  rw [chance, expect_mul]
  refine expect_le_expect fun z _ => ?_
  split
  · rw [one_mul]
    exact_mod_cast (show c + 1 ≤ X z from ‹c < X z›)
  · simp

private theorem two_pairs (n : ℕ) : n ^ 2 = n + 2 * n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

/-- The quadratic inequality is the positive-root bound without rounding.
    The linear inequality is sharper for very few collisions. -/
theorem pool_bound [Fintype R] (k : R → ℕ) {C : ℕ} (cap : ∑ r, (k r).choose 2 ≤ C) :
    (∑ r, k r) ≤ Fintype.card R + C ∧
    (∑ r, k r)^2 ≤ Fintype.card R * ((∑ r, k r) + 2*C) := by
  constructor
  · calc
      _ ≤ ∑ r, (1 + (k r).choose 2) := by
        apply sum_le_sum
        intro r _
        have eq := two_pairs (k r)
        by_cases h : k r ≤ 1
        · omega
        nlinarith
      _ ≤ _ := by simpa [sum_add_distrib] using Nat.add_le_add_left cap (Fintype.card R)
  · have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : R => (1 : ℕ)) k
    simp only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one] at h
    refine h.trans (Nat.mul_le_mul_left _ ?_)
    simp_rw [two_pairs (k _), sum_add_distrib, ← mul_sum]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _

theorem root_bound {K q C : ℕ} (h : K^2 ≤ q * (K + 2*C)) :
    K ≤ (q + Nat.sqrt (q^2 + 8*q*C)) / 2 := by
  by_cases le : 2*K ≤ q
  · omega
  have sq : (2*K - q)^2 ≤ q^2 + 8*q*C := by
    have eq : 2*K - q + q = 2*K := by omega
    nlinarith [congrArg (fun y : ℕ => y^2) eq, congrArg (fun y : ℕ => y*q) eq]
  have := Nat.le_sqrt'.mpr sq
  omega

end DriftLab.Coding
