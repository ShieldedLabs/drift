module

public import Mathlib.FieldTheory.Perfect

@[expose] public section
/-! One step halves the number of active coefficients and corrections. -/
noncomputable section
namespace DriftLab.Frobenius

variable {H F : Type} [Field F] [Fintype F] [CharP F 2] {N k : ℕ}

abbrev phi (j : ℕ) : F ≃+* F := iterateFrobeniusEquiv F 2 j

abbrev Words (F : Type) (N : ℕ) := Fin N → F

/-- Definitional doubling lets the type itself track the active slots. -/
def width : ℕ → ℕ
  | 0 => 1
  | j+1 => width j + width j

structure State (H F : Type) (N k : ℕ) where
  handle : H
  q : Fin (width k) → Fin N → F
  c : Fin (width k) → F

/-- At width two, both corrections contribute to the same slot. -/
def advance (x : State H F N (k+1)) (m r : F) : State H F N k where
  handle := x.handle
  q j u := x.q (j.castAdd (width k)) u + (phi j.val).symm r * x.q (Fin.natAdd (width k) j) u
  c j := x.c (j.castAdd (width k)) + (phi j.val).symm r * x.c (Fin.natAdd (width k) j)
    + (if j.val = 0 then r*m else 0) + (if j.val+1 = width k then m^2 else 0)

end DriftLab.Frobenius
