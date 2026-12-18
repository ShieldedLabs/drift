module

public import Drift.Coding.Sampling
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! Unordered collisions and the size of a family of selected fibers. -/
noncomputable section
namespace Drift.Coding
open Finset
open scoped Classical BigOperators
variable {M Y Z R : Type} [Fintype M] [Fintype Z]

/-- An arbitrary enumeration serves only to count each unordered pair once. -/
def pairs (S : Finset M) :=
  let _ : LinearOrder M := (Fintype.equivFin M).linearOrder
  {p ∈ S ×ˢ S | p.1 < p.2}

def collisions (S : Finset M) (f : M → Y) :=
  #{p ∈ pairs S | f p.1 = f p.2}

end Drift.Coding
