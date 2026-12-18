module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Drift.Probability
open Finset
open scoped BigOperators Classical

/-- A finitely supported probability distribution over `Ω` (`Ω` itself need not be finite). -/
structure Draw (Ω : Type*) where
  support : Finset Ω
  mass : Ω → ℝ
  nonneg : ∀ a ∈ support, 0 ≤ mass a
  total : ∑ a ∈ support, mass a = 1

namespace Draw

variable {Ω : Type*}

/-- Point mass function: `d.mass a` on `d.support`, `0` outside. -/
noncomputable def pmf (d : Draw Ω) (a : Ω) : ℝ :=
  if a ∈ d.support then d.mass a else 0

/-- Expectation `𝔼_{a ~ d}[f a]` as an exact finite sum over `d.support`. -/
def mean (d : Draw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ a ∈ d.support, d.mass a * f a

/-- Uniform distribution on a finite nonempty type `Ω`. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Draw Ω where
  support := univ
  mass := fun _ => (Fintype.card Ω : ℝ)⁻¹
  nonneg := fun _ _ => by positivity
  total := by simp [Fintype.card_ne_zero]

/-- Probability of an event `P : Ω → Prop` under `d`. -/
noncomputable def prob (d : Draw Ω) (P : Ω → Prop) : ℝ :=
  d.mean (fun a => if P a then 1 else 0)

end Draw

end Drift.Probability
