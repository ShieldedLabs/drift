module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! List bounds from agreement sets alone. No field, polynomial basis,
decoder or random oracle is required. -/
@[expose] public section
noncomputable section
namespace Drift.Coding
open Finset
open scoped Classical

variable {D H : Type*} [Fintype D]

/-- Cauchy–Schwarz second moment on agreement supports with pairwise intersection `≤ d`. -/
theorem support_moment (L : Finset H) (I : H → Finset D) (d : ℕ)
    (apart : ∀ h ∈ L, ∀ k ∈ L, h ≠ k → (I h ∩ I k).card ≤ d) :
    let n : ℝ := Fintype.card D
    let m : ℝ := L.card
    let z := ∑ h ∈ L, ((I h).card : ℝ)
    z ^ 2 ≤ n * z + n * d * m * (m - 1) := by
  intro n m z
  let v : D → H → ℝ := fun x h => if x ∈ I h then 1 else 0
  let c : D → ℝ := fun x => ∑ h ∈ L, v x h
  have total : ∑ x, c x = z := by
    dsimp only [c, z]
    rw [sum_comm]
    apply sum_congr rfl; intro h _; simp [v]
  have pair (h k : H) : ∑ x, v x h * v x k = ((I h ∩ I k).card : ℝ) := by
    have eq (x : D) : v x h * v x k = if x ∈ I h ∩ I k then (1 : ℝ) else 0 := by
      by_cases e : x ∈ I h <;> simp [v, e]
    simp only [eq, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext x; simp
  have diagonal (h : H) (hh : h ∈ L) :
      (∑ k ∈ L, ((I h ∩ I k).card : ℝ)) ≤ ((I h).card : ℝ) + d * (m - 1) := by
    rw [← sum_erase_add _ _ hh, inter_self]
    have size : ((L.erase h).card : ℝ) = m - 1 := by
      rw [card_erase_of_mem hh, Nat.cast_sub (card_pos.mpr ⟨h, hh⟩)]
      simp [m]
    have off : (∑ k ∈ L.erase h, ((I h ∩ I k).card : ℝ)) ≤ ∑ _k ∈ L.erase h, (d : ℝ) :=
      sum_le_sum fun k hk => by
        exact_mod_cast apart h hh k (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm
    simp only [sum_const, nsmul_eq_mul, size] at off
    linarith
  have sq : (∑ x, (c x) ^ 2) ≤ z + d * m * (m - 1) := by
    calc
      ∑ x, (c x) ^ 2
          = ∑ h ∈ L, ∑ k ∈ L, ∑ x, v x h * v x k := by
              simp only [c, pow_two, sum_mul, mul_sum]
              rw [sum_comm]
              apply sum_congr rfl; intro h _
              rw [sum_comm]; simp only [mul_comm]
      _ ≤ ∑ h ∈ L, (((I h).card : ℝ) + d * (m - 1)) := by
              simp_rw [pair]; exact sum_le_sum diagonal
      _ = z + d * m * (m - 1) := by simp [sum_add_distrib, z, m]; ring
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset D)) (f := c)
  rw [total, card_univ] at cs
  calc
    z ^ 2 ≤ n * ∑ x, (c x) ^ 2 := cs
    _ ≤ n * (z + d * m * (m - 1)) := mul_le_mul_of_nonneg_left sq (by positivity)
    _ = n * z + n * d * m * (m - 1) := by ring

theorem truncated_moment (L : Finset H) (I : H → Finset D) (a : H → ℕ) (d : ℕ)
    (bounded : ∀ h, a h ≤ (I h).card)
    (apart : ∀ h ∈ L, ∀ k ∈ L, h ≠ k → (I h ∩ I k).card ≤ d) :
    let n : ℝ := Fintype.card D
    let m : ℝ := L.card
    let z := ∑ h ∈ L, (a h : ℝ)
    z ^ 2 ≤ n * z + n * d * m * (m - 1) := by
  choose J sub size using fun h => exists_subset_card_eq (s := I h) (bounded h)
  have moment := support_moment L J d fun h hh k hk ne =>
    (card_le_card (inter_subset_inter (sub h) (sub k))).trans (apart h hh k hk ne)
  simpa only [size] using moment

/-- **Exact Johnson List Bound:** any code with pairwise intersection `≤ d` has list size
at most `n (j - d) / (j² - n d)` at agreement threshold `j > √(n d)`. -/
theorem johnson_list (L : Finset H) (I : H → Finset D) (j d : ℕ)
    (close : ∀ h ∈ L, j ≤ (I h).card)
    (apart : ∀ h ∈ L, ∀ k ∈ L, h ≠ k → (I h ∩ I k).card ≤ d)
    (jle : j ≤ Fintype.card D)
    (johnson : (Fintype.card D : ℝ) * d < (j : ℝ) ^ 2) :
    (L.card : ℝ) ≤ (Fintype.card D : ℝ) * (j - d : ℝ) / ((j : ℝ) ^ 2 - (Fintype.card D : ℝ) * d) := by
  let n : ℝ := Fintype.card D
  let m : ℝ := L.card
  let a := fun h => min j (I h).card
  have raw := truncated_moment L I a d (fun h => min_le_right ..) apart
  have hsum : (∑ h ∈ L, (a h : ℝ)) = m * j := by
    rw [sum_congr rfl (g := fun _ => (j : ℝ)) (fun h hh => by simp [a, close h hh])]
    simp [m]
  dsimp only at raw
  rw [hsum] at raw
  by_cases hemp : L = ∅
  · have jnon : (0 : ℝ) ≤ j := by positivity
    have dsmall : (d : ℝ) ≤ j := by
      by_contra! hd
      nlinarith [mul_nonneg jnon (sub_nonneg.mpr (show (j : ℝ) ≤ Fintype.card D by exact_mod_cast jle)),
        mul_nonneg (sub_nonneg.mpr hd.le) (show (0 : ℝ) ≤ Fintype.card D by positivity)]
    simp only [hemp, card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr dsmall)) (sub_pos.mpr johnson).le
  · have hm : 0 < m := by
      dsimp [m]; exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hemp)
    apply (le_div_iff₀ (sub_pos.mpr johnson)).2
    apply le_of_mul_le_mul_left _ hm
    dsimp only [m] at *
    nlinarith

/-- At least j agreements per candidate and fewer than k agreements
in common for every distinct pair imply a list of size at most B. -/
def ListBound (D : Type*) (k j B : ℕ) : Prop :=
  ∀ {X : Type} (L : Finset X) (hits : X → Finset D),
    (∀ x ∈ L, j ≤ (hits x).card) →
    (∀ x ∈ L, ∀ y ∈ L, x ≠ y → (hits x ∩ hits y).card < k) →
    L.card ≤ B

namespace ListBound
variable {k j B : ℕ}

/-- A natural-number certificate for the exact Johnson bound.
Both divisions in the final conversion use a strictly positive denominator. -/
theorem johnson (dim : k ≤ j) (size : j ≤ Fintype.card D)
    (above : Fintype.card D * (k - 1) < j^2)
    (fits : Fintype.card D * (j - (k - 1)) /
      (j^2 - Fintype.card D * (k - 1)) ≤ B) : ListBound D k j B := by
  intro X L hits close apart
  have pos : (Fintype.card D : ℝ) * ((k - 1 : ℕ) : ℝ) < (j : ℝ)^2 := by
    exact_mod_cast above
  have bound := johnson_list L hits j (k - 1) close
    (fun x hx y hy ne => Nat.le_sub_one_of_lt (apart x hx y hy ne)) size pos
  rw [le_div_iff₀ (sub_pos.mpr pos)] at bound
  refine le_trans ((Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt above)).mpr ?_) fits
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_sub above.le,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub (le_trans (Nat.sub_le k 1) dim)]
  exact bound

/-- Count disjoint families of k-subsets. This also works beyond Johnson. -/
theorem packing (dim : k ≤ j) (fits : (Fintype.card D).choose k ≤ B * j.choose k) :
    ListBound D k j B := by
  intro X L hits close apart
  let sets (x : X) := (hits x).powersetCard k
  have disjoint : (↑L : Set X).PairwiseDisjoint sets := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro S sx sy
    obtain ⟨left,size⟩ := mem_powersetCard.mp sx
    have sub := subset_inter left (mem_powersetCard.mp sy).1
    exact (apart x hx y hy ne).not_ge (size ▸ card_le_card sub)
  have sub : L.biUnion sets ⊆ univ.powersetCard k := by
    intro S h
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hx).2⟩
  have count := card_le_card sub
  rw [card_biUnion disjoint,card_powersetCard,card_univ] at count
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos dim)
  refine le_trans ?_ (count.trans fits)
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => by
    rw [show sets x = (hits x).powersetCard k from rfl,card_powersetCard]
    exact Nat.choose_le_choose _ (close x hx)

end ListBound
end Drift.Coding
