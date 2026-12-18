module

public import Drift.Data.Bits
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Field.Defs

@[expose] public section
/-! Evaluate multilinear tables and update their public claims after a fold.
The first coordinate is the one consumed next. -/
noncomputable section
namespace Drift.Binary
open scoped Classical

export Drift.Data (Bits)

abbrev Cube (n : ℕ) (V : Type) := Bits n → V
abbrev Table (F : Type) (m n : ℕ) := Cube n (Cube m F)
abbrev Point (F : Type) (m n : ℕ) := (Fin n → F) × (Fin m → F)

variable {F V : Type} [Field F] {b m n k : ℕ}

def side (b : Bool) (t : Cube (n+1) V) : Cube n V := fun i => t (Fin.cons b i)

def fold [AddCommGroup V] [Module F V] (r : F) (t : Cube (n+1) V) : Cube n V :=
  (1-r) • side false t + r • side true t

def basis (p : Fin n → F) (b : Bits n) := ∏ i, if b i then p i else 1 - p i

def weight (p : Point F m n) : Table F m n :=
  fun i j => basis p.1 i * basis p.2 j

def eval (p : Point F m n) (t : Table F m n) : F :=
  ∑ i, ∑ j, weight p i j * t i j

structure Evaluation (F : Type) (m n : ℕ) where
  point : Point F m n
  value : F

def Evaluation.holds (a : Evaluation F m n) (t : Table F m n) := eval a.point t = a.value

def suffix (a : Evaluation F m (n+1)) : Point F m n :=
  (Fin.tail a.point.1, a.point.2)

def Evaluation.advance (a : Evaluation F m (n+1)) (δ r : F) : Evaluation F m n :=
  ⟨suffix a, a.value + (r - a.point.1 0) * δ⟩

/-- A weighted quadratic sum. Includes weighted bit checks and linear evaluations.
    Folding the public weights and the private table gives a cubic in r. -/
structure Sum (F : Type) (m n : ℕ) where
  quadratic : Table F m n
  linear : Table F m n
  target : F

namespace Sum

def value (s : Sum F m n) (t : Table F m n) :=
  ∑ i, ∑ j, (s.quadratic i j * t i j ^ 2 + s.linear i j * t i j)

def holds (s : Sum F m n) (t : Table F m n) := s.value t = s.target

def batch (s : Sum F m n) (a : Fin k → Evaluation F m n) (w : Fin k → F) : Sum F m n :=
  { s with
    linear := fun b j => s.linear b j + ∑ i, w i * weight (a i).point b j
    target := s.target + ∑ i, w i * (a i).value }

/-- Three fields specify a cubic whose endpoints add to the current target.
    The last two fields give the quotient by X(X−1) after linear interpolation. -/
structure Cubic (F : Type) where
  atZero : F
  constant : F
  slope : F

def Cubic.atPoint (g : Cubic F) (target r : F) :=
  (1-r) * g.atZero + r * (target - g.atZero) + r * (r-1) * (g.constant + r * g.slope)

variable (s : Sum F m (n+1))

def advance (g : Cubic F) (r : F) : Sum F m n :=
  ⟨fold r s.quadratic, fold r s.linear, g.atPoint s.target r⟩

end Sum

inductive Path (F : Type) (b : ℕ) : ℕ → Type where
  | start : Path F b b
  | push {n : ℕ} : Path F b (n+1) → F → Path F b n

def Path.apply [AddCommGroup V] [Module F V] : {n : ℕ} → Path F b n → Cube b V → Cube n V
  | _, .start, t => t
  | _, .push p r, t => fold r (p.apply t)

/-- Drop the coordinates already consumed by the path. -/
def Path.project : {n : ℕ} → Path F b n → Point F m b → Point F m n
  | _, .start, z => z
  | _, .push p _, z => (Fin.tail (p.project z).1, (p.project z).2)

end Drift.Binary
