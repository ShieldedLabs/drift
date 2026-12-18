module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace Drift
variable {C : Type}

open scoped BigOperators

/-- The challenge alone has this law. It may share bits with other outputs. -/
def Uniform {A : Type} [Fintype A] [Fintype C] (decode : A → C) : Prop :=
  ∀ f : C → ℝ, (𝔼 a, f (decode a)) = 𝔼 c, f c

end Drift
