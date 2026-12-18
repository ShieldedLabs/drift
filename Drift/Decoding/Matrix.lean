module

public import Mathlib.Algebra.Polynomial.FieldDivision

/-! A two-by-two polynomial change of basis for rational interpolation.
Each row (P,Q) is tested by evaluating P − y Q at a sample point x.
An update kills both discrepancies, charging one degree to a pivot of
minimum weight among the rows with nonzero discrepancy. -/
@[expose] public section
noncomputable section
namespace Drift.Coding.Decode
open Polynomial
open scoped Classical

variable {F : Type} [Field F]

structure Matrix (F : Type) [Field F] where
  a : F[X]
  b : F[X]
  c : F[X]
  d : F[X]

abbrev Weights := ℕ × ℕ

namespace Matrix

def unit : Matrix F := ⟨1,0,0,1⟩

def mul (m n : Matrix F) : Matrix F :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d,
   m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩

def reduce (m : Matrix F) (p : F[X]) : Matrix F :=
  ⟨m.a % p,m.b % p,m.c % p,m.d % p⟩

def test (m : Matrix F) (x y : F) : F × F :=
  (m.a.eval x - y*m.b.eval x,m.c.eval x - y*m.d.eval x)

def act (m : Matrix F) (x : F) (v : F × F) :=
  (m.a.eval x * v.1 + m.b.eval x * v.2,m.c.eval x * v.1 + m.d.eval x * v.2)

def full (m : Matrix F) := m.a*m.d - m.b*m.c ≠ 0

/-- A shift of k for Q records the degree budget of the message
polynomial that will multiply it. A zero component always fits. -/
def Fits (p : F[X]) (k w : ℕ) := p = 0 ∨ p.natDegree + k ≤ w

def Bounded (m : Matrix F) (k : ℕ) (w : Weights) :=
  Fits m.a 0 w.1 ∧ Fits m.b k w.1 ∧ Fits m.c 0 w.2 ∧ Fits m.d k w.2

end Matrix

structure Change (F : Type) [Field F] where
  mat : Matrix F
  weights : Weights

namespace Change
open Drift.Coding.Decode.Matrix

def pivot (x : F) (e : F × F) (w : Weights) : Change F :=
  if e.1 = 0 ∧ e.2 = 0 then ⟨unit,w⟩
  else if e.2 = 0 ∨ (e.1 ≠ 0 ∧ w.1 ≤ w.2) then
    ⟨⟨X-C x,0,C (-e.2),C e.1⟩,(w.1+1,w.2)⟩
  else ⟨⟨C e.2,C (-e.1),0,X-C x⟩,(w.1,w.2+1)⟩

structure Valid (w : Weights) (n : ℕ) (r : Change F) : Prop where
  full : r.mat.full
  size : r.mat.Bounded 0 (n,n)
  cost : r.weights.1 + r.weights.2 ≤ w.1 + w.2 + n
  apply : ∀ {k} {m : Matrix F}, m.Bounded k w → (r.mat.mul m).Bounded k r.weights

end Change
end Drift.Coding.Decode
