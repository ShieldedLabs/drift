module

public import Drift.Coding.Triples
public import Drift.Coding.Sampling
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! A shared probe bounds the total excess over every possible reply.
    A different maximizing candidate may be chosen at every scalar and reply. -/
noncomputable section
namespace Drift.Coding
open Finset
open scoped BigOperators Classical

variable {F M Y Z E : Type} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup Y] [Module F Y] [Fintype F] [Fintype M] [Fintype Y] [Fintype Z] [Fintype E]

def excess (B : ℝ) (g : F → M → ℝ) :=
  max 0 ((∑ r, univ.sup' univ_nonempty (g r)) - B)

end Drift.Coding
