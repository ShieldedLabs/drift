import Drift.Core.Spec.ROM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite Probability Distributions (`Drift.Core.Draw`)

Algebraic toolkit for `Draw Ω`:
- Expectation (`mean`) linearity, monotonicity, congruence, triangle inequality (`abs_mean_le`), Fubini (`mean_comm`).
- Uniform product marginals (`mean_uniform_prod`, `prob_uniform_fst`, `prob_uniform_snd`).
- Monadic composition (`bind`, `map`, `prod`).
- Exact conditioning (`cond`), Bernoulli draws (`bernoulli`), and Law of Total Expectation (`mean_split_cond`).
-/

namespace Drift.Core.Draw

open Finset
open scoped BigOperators Classical

variable {Ω Ω' : Type*}

theorem pmf_nonneg (d : Draw Ω) (a : Ω) : 0 ≤ d.pmf a := by
  unfold pmf
  split_ifs with h
  · exact d.nonneg a h
  · exact le_rfl

theorem pmf_le_one (d : Draw Ω) (a : Ω) : d.pmf a ≤ 1 := by
  unfold pmf
  split_ifs with h
  · exact (Finset.single_le_sum (fun b hb => d.nonneg b hb) h).trans d.total.le
  · exact zero_le_one

theorem support_nonempty (d : Draw Ω) : d.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have htot := d.total
  rw [h, Finset.sum_empty] at htot
  exact zero_ne_one htot

theorem mean_eq_sum_pmf [Fintype Ω] (d : Draw Ω) (f : Ω → ℝ) :
    d.mean f = ∑ a : Ω, d.pmf a * f a := by
  unfold mean pmf
  rw [← Finset.sum_subset (Finset.subset_univ d.support)]
  · exact Finset.sum_congr rfl fun a ha => by simp [ha]
  · intro a _ ha; simp [ha]

theorem sum_pmf [Fintype Ω] (d : Draw Ω) : ∑ a : Ω, d.pmf a = 1 := by
  have h := d.mean_eq_sum_pmf (fun _ => 1)
  simpa [mean, d.total] using h.symm

/-! ## Linearity, monotonicity, and Fubini for `mean` -/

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

@[simp] theorem mean_pure (a : Ω) (f : Ω → ℝ) : (Draw.pure a).mean f = f a := by
  simp [mean, Draw.pure]

@[simp] theorem prob_pure (a : Ω) (P : Ω → Prop) :
    (Draw.pure a).prob P = if P a then 1 else 0 := by
  simp [prob]

theorem mean_uniform [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (Draw.uniform Ω).mean f = (∑ a : Ω, f a) / (Fintype.card Ω : ℝ) := by
  simp [mean, uniform, ← mul_sum, div_eq_inv_mul]

/-! ## Event probability lemmas (`prob`) -/

theorem prob_nonneg (d : Draw Ω) (P : Ω → Prop) : 0 ≤ d.prob P :=
  d.mean_nonneg fun _ _ => by split_ifs <;> norm_num

theorem prob_le_one (d : Draw Ω) (P : Ω → Prop) : d.prob P ≤ 1 := by
  calc
    d.prob P ≤ d.mean (fun _ => 1) := d.mean_mono fun _ _ => by split_ifs <;> norm_num
    _ = 1 := d.mean_const 1

@[simp] theorem prob_false (d : Draw Ω) : d.prob (fun _ => False) = 0 := by
  simp [prob]

@[simp] theorem prob_true (d : Draw Ω) : d.prob (fun _ => True) = 1 := by
  simp [prob]

theorem prob_mono (d : Draw Ω) {P Q : Ω → Prop} (h : ∀ a ∈ d.support, P a → Q a) :
    d.prob P ≤ d.prob Q := by
  refine d.mean_mono fun a ha => ?_
  by_cases hp : P a
  · simp [hp, h a ha hp]
  · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num

theorem prob_congr (d : Draw Ω) {P Q : Ω → Prop} (h : ∀ a ∈ d.support, P a ↔ Q a) :
    d.prob P = d.prob Q :=
  le_antisymm (d.prob_mono fun a ha hp => (h a ha).mp hp)
    (d.prob_mono fun a ha hq => (h a ha).mpr hq)

theorem prob_or_le (d : Draw Ω) (P Q : Ω → Prop) :
    d.prob (fun a => P a ∨ Q a) ≤ d.prob P + d.prob Q := by
  unfold prob
  rw [← d.mean_add]
  refine d.mean_mono fun a _ => ?_
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]

theorem prob_not (d : Draw Ω) (P : Ω → Prop) :
    d.prob (fun a => ¬ P a) = 1 - d.prob P := by
  unfold prob
  rw [← d.mean_const 1, ← d.mean_sub]
  refine d.mean_congr fun a _ => ?_
  by_cases h : P a <;> simp [h]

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

theorem prob_uniform_fst [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] (a : Ω) :
    (Draw.uniform (Ω × Ω')).prob (fun y => y.1 = a) = (Fintype.card Ω : ℝ)⁻¹ := by
  unfold prob
  rw [mean_uniform, Fintype.card_prod]
  have hsum : (∑ p : Ω × Ω', if p.1 = a then (1 : ℝ) else 0) = (Fintype.card Ω' : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Ω, (∑ _ : Ω', if x = a then (1 : ℝ) else 0) =
        if x = a then (Fintype.card Ω' : ℝ) else 0 := by
      intro x; by_cases hx : x = a <;> simp [hx]
    simp_rw [hinner]
    simp
  rw [hsum, Nat.cast_mul]
  have hne : (Fintype.card Ω' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_comm (Fintype.card Ω : ℝ), ← div_div, div_self hne, one_div]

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

/-! ## Monadic bind, map, and product of distributions -/

noncomputable def bind (d : Draw Ω) (f : Ω → Draw Ω') : Draw Ω' where
  support := d.support.biUnion (fun a => (f a).support)
  mass b := ∑ a ∈ d.support, d.mass a * (f a).pmf b
  nonneg b _ := Finset.sum_nonneg fun a ha => mul_nonneg (d.nonneg a ha) ((f a).pmf_nonneg b)
  total := by
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ d.support,
        ∑ b ∈ d.support.biUnion (fun a => (f a).support), d.mass a * (f a).pmf b = d.mass a := by
      intro a ha
      rw [← Finset.mul_sum]
      have hsub : (f a).support ⊆ d.support.biUnion (fun a => (f a).support) :=
        Finset.subset_biUnion_of_mem (fun a => (f a).support) ha
      have hsum : ∑ b ∈ d.support.biUnion (fun a => (f a).support), (f a).pmf b = 1 := by
        rw [← Finset.sum_subset hsub]
        · rw [← (f a).total]
          exact Finset.sum_congr rfl fun b hb => by simp [pmf, hb]
        · intro b _ hb; simp [pmf, hb]
      rw [hsum, mul_one]
    rw [Finset.sum_congr rfl hinner, d.total]

noncomputable def map (g : Ω → Ω') (d : Draw Ω) : Draw Ω' :=
  d.bind (fun a => Draw.pure (g a))

noncomputable def prod (d₁ : Draw Ω) (d₂ : Draw Ω') : Draw (Ω × Ω') :=
  d₁.bind (fun a => d₂.map (fun b => (a, b)))

@[simp] theorem mean_bind (d : Draw Ω) (f : Ω → Draw Ω') (g : Ω' → ℝ) :
    (d.bind f).mean g = d.mean (fun a => (f a).mean g) := by
  unfold bind mean
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hsub : (f a).support ⊆ d.support.biUnion (fun a => (f a).support) :=
    Finset.subset_biUnion_of_mem (fun a => (f a).support) ha
  have hrew : ∑ b ∈ d.support.biUnion (fun a => (f a).support), d.mass a * (f a).pmf b * g b =
      ∑ b ∈ (f a).support, d.mass a * ((f a).mass b * g b) := by
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun b hb => by simp [pmf, hb, mul_assoc]
    · intro b _ hb; simp [pmf, hb]
  rw [hrew, ← Finset.mul_sum]

@[simp] theorem prob_bind (d : Draw Ω) (f : Ω → Draw Ω') (P : Ω' → Prop) :
    (d.bind f).prob P = d.mean (fun a => (f a).prob P) :=
  mean_bind d f _

@[simp] theorem mean_map (g : Ω → Ω') (d : Draw Ω) (f : Ω' → ℝ) :
    (d.map g).mean f = d.mean (fun a => f (g a)) := by
  simp [map]

@[simp] theorem prob_map (g : Ω → Ω') (d : Draw Ω) (P : Ω' → Prop) :
    (d.map g).prob P = d.prob (fun a => P (g a)) := by
  simp [prob, map]

@[simp] theorem mean_prod (d₁ : Draw Ω) (d₂ : Draw Ω') (f : Ω × Ω' → ℝ) :
    (d₁.prod d₂).mean f = d₁.mean (fun a => d₂.mean (fun b => f (a, b))) := by
  simp [prod]

/-! ## Conditional and Bernoulli distributions (`cond`, `bernoulli`) -/

/-- Exact conditional distribution `d | P` given `0 < d.prob P`. -/
noncomputable def cond (d : Draw Ω) (P : Ω → Prop) (hpos : 0 < d.prob P) : Draw Ω where
  support := d.support.filter (fun a => P a)
  mass a := d.mass a / d.prob P
  nonneg a ha := div_nonneg (d.nonneg a (Finset.mem_filter.mp ha).1) hpos.le
  total := by
    rw [← Finset.sum_div]
    have hnum : ∑ a ∈ d.support.filter (fun a => P a), d.mass a = d.prob P := by
      unfold Draw.prob Draw.mean
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : P a <;> simp [h]
    rw [hnum, div_self hpos.ne']

theorem mem_cond_support {d : Draw Ω} {P : Ω → Prop} {hpos : 0 < d.prob P} {a : Ω}
    (ha : a ∈ (d.cond P hpos).support) : a ∈ d.support ∧ P a :=
  Finset.mem_filter.mp ha

/-- Exact Bernoulli distribution on `Bool` with parameter `p ∈ [0, 1]`. -/
noncomputable def bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Draw Bool where
  support := Finset.univ
  mass b := if b then p else 1 - p
  nonneg b _ := by cases b <;> simp <;> linarith
  total := by simp

@[simp] theorem mean_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    (Draw.bernoulli p hp0 hp1).mean f = p * f true + (1 - p) * f false := by
  simp [Draw.mean, Draw.bernoulli]

/-- Exact Law of Total Expectation splitting `d.mean f` into `P` and `¬ P`. -/
theorem mean_split_cond (d : Draw Ω) (P : Ω → Prop)
    (hpos : 0 < d.prob P) (hfail : 0 < d.prob (fun a => ¬ P a)) (f : Ω → ℝ) :
    d.mean f =
      d.prob P * (d.cond P hpos).mean f +
      (1 - d.prob P) * (d.cond (fun a => ¬ P a) hfail).mean f := by
  have h1 : d.prob P * (d.cond P hpos).mean f =
      ∑ a ∈ d.support, if P a then d.mass a * f a else 0 := by
    unfold Draw.mean Draw.cond
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : P a
    · simp only [h, ↓reduceIte]; field_simp [hpos.ne']
    · simp [h]
  have h2 : (1 - d.prob P) * (d.cond (fun a => ¬ P a) hfail).mean f =
      ∑ a ∈ d.support, if ¬ P a then d.mass a * f a else 0 := by
    have hpn : d.prob (fun a => ¬ P a) = 1 - d.prob P := prob_not d P
    unfold Draw.mean Draw.cond
    rw [← hpn, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : P a
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte]; field_simp [hfail.ne']
  rw [h1, h2, ← Finset.sum_add_distrib]
  unfold Draw.mean
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P a <;> simp [h]

end Drift.Core.Draw
