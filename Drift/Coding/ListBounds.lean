module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset

/-! List bounds from agreement sets alone. No field, polynomial basis,
decoder or random oracle is required. -/
@[expose] public section
noncomputable section
namespace Drift.Coding
open Finset
open scoped Classical

variable {D H : Type*} [Fintype D]

/-- At least j agreements per candidate and fewer than k agreements
in common for every distinct pair imply a list of size at most B. -/
def ListBound (D : Type*) (k j B : ℕ) : Prop :=
  ∀ {X : Type} (L : Finset X) (hits : X → Finset D),
    (∀ x ∈ L, j ≤ (hits x).card) →
    (∀ x ∈ L, ∀ y ∈ L, x ≠ y → (hits x ∩ hits y).card < k) →
    L.card ≤ B

end Drift.Coding
