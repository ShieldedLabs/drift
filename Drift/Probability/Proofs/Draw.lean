module

public import Drift.Probability.Draw
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace Drift.Probability.Draw

open Finset
open scoped BigOperators Classical

variable {Ω Ω' : Type*}

@[simp] theorem mean_const (d : Draw Ω) (c : ℝ) : d.mean (fun _ => c) = c := by
  simp [mean, ← sum_mul, d.total]

theorem mean_add (d : Draw Ω) (f g : Ω → ℝ) :
    d.mean (fun a => f a + g a) = d.mean f + d.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_sub (d : Draw Ω) (f g : Ω → ℝ) :
    d.mean (fun a => f a - g a) = d.mean f - d.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_scale (d : Draw Ω) (c : ℝ) (f : Ω → ℝ) :
    d.mean (fun a => c * f a) = c * d.mean f := by
  simp only [mean, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mean_mono (d : Draw Ω) {f g : Ω → ℝ} (h : ∀ a ∈ d.support, f a ≤ g a) :
    d.mean f ≤ d.mean g :=
  sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (d.nonneg a ha)

theorem mean_nonneg (d : Draw Ω) {f : Ω → ℝ} (h : ∀ a ∈ d.support, 0 ≤ f a) :
    0 ≤ d.mean f := by
  simpa using d.mean_mono h

theorem mean_congr (d : Draw Ω) {f g : Ω → ℝ} (h : ∀ a ∈ d.support, f a = g a) :
    d.mean f = d.mean g :=
  sum_congr rfl fun a ha => by rw [h a ha]

theorem abs_mean_le (d : Draw Ω) (f : Ω → ℝ) :
    |d.mean f| ≤ d.mean (fun a => |f a|) := by
  unfold mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun a ha => ?_
  rw [abs_mul, abs_of_nonneg (d.nonneg a ha)]

theorem mean_comm (d₁ : Draw Ω) (d₂ : Draw Ω') (f : Ω → Ω' → ℝ) :
    d₁.mean (fun a => d₂.mean (fun b => f a b)) =
      d₂.mean (fun b => d₁.mean (fun a => f a b)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mean_uniform [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (Draw.uniform Ω).mean f = (∑ a : Ω, f a) / (Fintype.card Ω : ℝ) := by
  simp [mean, uniform, ← mul_sum, div_eq_inv_mul]

theorem prob_nonneg (d : Draw Ω) (P : Ω → Prop) : 0 ≤ d.prob P :=
  d.mean_nonneg fun _ _ => by split_ifs <;> norm_num

@[simp] theorem prob_false (d : Draw Ω) : d.prob (fun _ => False) = 0 := by
  simp [prob]

theorem prob_mono (d : Draw Ω) {P Q : Ω → Prop} (h : ∀ a ∈ d.support, P a → Q a) :
    d.prob P ≤ d.prob Q := by
  refine d.mean_mono fun a ha => ?_
  by_cases hp : P a
  · simp [hp, h a ha hp]
  · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num

theorem prob_or_le (d : Draw Ω) (P Q : Ω → Prop) :
    d.prob (fun a => P a ∨ Q a) ≤ d.prob P + d.prob Q := by
  unfold prob
  rw [← d.mean_add]
  refine d.mean_mono fun a _ => ?_
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]

theorem pmf_uniform [Fintype Ω] [Nonempty Ω] (a : Ω) :
    (Draw.uniform Ω).pmf a = (Fintype.card Ω : ℝ)⁻¹ := by
  simp [pmf, uniform]

theorem prob_eq_pmf (d : Draw Ω) (a : Ω) :
    d.prob (fun y => y = a) = d.pmf a := by
  unfold prob mean pmf
  by_cases ha : a ∈ d.support
  · simp only [ha, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne; simp [hne]
    · intro hnot; exact absurd ha hnot
  · simp only [ha, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b ≠ a := fun h => ha (h ▸ hb)
    simp [hne]

theorem prob_uniform_eq [Fintype Ω] [Nonempty Ω] (a : Ω) :
    (Draw.uniform Ω).prob (fun y => y = a) = (Fintype.card Ω : ℝ)⁻¹ := by
  rw [prob_eq_pmf, pmf_uniform]

theorem mean_uniform_prod [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] (f : Ω × Ω' → ℝ) :
    (Draw.uniform (Ω × Ω')).mean f =
      (Draw.uniform Ω).mean (fun a => (Draw.uniform Ω').mean (fun b => f (a, b))) := by
  simp only [mean_uniform, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    ← Finset.sum_div, div_div, mul_comm (Fintype.card Ω : ℝ)]

theorem mean_uniform_fst [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] (f : Ω → ℝ) :
    (Draw.uniform (Ω × Ω')).mean (fun p => f p.1) = (Draw.uniform Ω).mean f := by
  rw [mean_uniform_prod]
  exact (Draw.uniform Ω).mean_congr fun a _ => (Draw.uniform Ω').mean_const (f a)

theorem mean_uniform_snd [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] (f : Ω' → ℝ) :
    (Draw.uniform (Ω × Ω')).mean (fun p => f p.2) = (Draw.uniform Ω').mean f := by
  rw [mean_uniform_prod]
  exact (Draw.uniform Ω).mean_const ((Draw.uniform Ω').mean f)

theorem prob_uniform_snd [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] (P : Ω' → Prop) :
    (Draw.uniform (Ω × Ω')).prob (fun p => P p.2) = (Draw.uniform Ω').prob P :=
  mean_uniform_snd (fun b => if P b then (1 : ℝ) else 0)

theorem mean_uniform_ite_prod [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']
    (P : Ω → Prop) (f : Ω' → ℝ) :
    (Draw.uniform (Ω × Ω')).mean (fun p => if P p.1 then f p.2 else 0) =
      (Draw.uniform Ω).prob P * (Draw.uniform Ω').mean f := by
  rw [mean_uniform_prod]
  have hinner : ∀ a : Ω,
      (Draw.uniform Ω').mean (fun b => if P a then f b else 0) =
        (if P a then (1 : ℝ) else 0) * (Draw.uniform Ω').mean f := by
    intro a; by_cases ha : P a <;> simp [ha, mean_const]
  simp_rw [hinner]
  rw [mul_comm ((Draw.uniform Ω).prob P), prob, ← mean_scale]
  exact (Draw.uniform Ω).mean_congr fun _ _ => mul_comm _ _

end Drift.Probability.Draw
