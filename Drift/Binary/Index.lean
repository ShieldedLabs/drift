module

public import Drift.Binary.Tables
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Drift.Coding
open Drift.Binary

/-- Little-endian coefficient indices. -/
def index (t : ℕ) : Bits t ≃ Fin (2^t) :=
  ((Equiv.refl _).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

end Drift.Coding
