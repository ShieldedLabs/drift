module

public import library.Review.Library.Binary
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
/-! The verifier receives two coefficients per round. The new claim has
one fewer coordinate and a nonzero scale. -/
noncomputable section
namespace DriftLab.Sumcheck
open Binary Polynomial
open scoped Classical

variable {H F : Type} [Field F] {b n : ℕ}

def eqWeight (y r : F) := (1-y)*(1-r) + y*r

structure State (H F : Type) [Field F] (b n : ℕ) where
  handle : H
  path : Path F b n
  y : Fin n → F
  scale : F
  target : F
  nonzero : scale ≠ 0

def start (h : H) (y : Fin b → F) (s : F) : State H F b b := ⟨h,.start,y,1,s,one_ne_zero⟩

/-- Send only the linear and quadratic coefficients. Recover the constant
from (1-y)g(0) + yg(1) = target. In characteristic two subtraction is addition. -/
abbrev Message (F : Type) := F × F
abbrev Request (H F : Type) [Field F] (b n : ℕ) := State H F b (n+1) × Message F

def proposed (x : State H F b (n+1)) (m : Message F) : F[X] :=
  C (x.target - x.y 0 * (m.1 + m.2)) + C m.1 * X + C m.2 * X^2

def advance (k : Request H F b n) (r : {r : F // eqWeight (k.1.y 0) r ≠ 0}) :
    State H F b n :=
  let x := k.1
  let e := eqWeight (x.y 0) r.val
  ⟨x.handle,x.path.push r.val,Fin.tail x.y,x.scale * e,e * (proposed x k.2).eval r.val,
    mul_ne_zero x.nonzero r.property⟩

end DriftLab.Sumcheck
