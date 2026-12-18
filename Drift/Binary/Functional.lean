module

public import Mathlib.Algebra.Field.Defs

@[expose] public section
namespace Drift.Binary

def bit {F : Type} [Field F] (v : Bool) : F := if v then 1 else 0

/-- An equation on a vector identified by its handle. -/
structure Functional (H F : Type) (n : ℕ) where
  handle : H
  coeff : Fin n → F
  value : F

end Drift.Binary
