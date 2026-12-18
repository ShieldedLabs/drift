module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace Drift.Coding
open Finset
open scoped Classical BigOperators
variable {A B : Type} [Fintype A] [Fintype B]

def chance (P : A → Prop) := 𝔼 a, if P a then (1 : ℝ) else 0

end Drift.Coding
