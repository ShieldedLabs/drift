module

public import Drift.Decoding.Tree

/-! Recover the message from the lower-weight row of the interpolation
basis. Its two polynomials P and Q satisfy P = Q f at enough correct
points to imply the polynomial identity. Full rank then forces Q ≠ 0. -/
@[expose] public section
noncomputable section
namespace Drift.Coding.Decode
open Polynomial Finset
variable {F I : Type} [Field F]

def Change.read (r : Change F) :=
  if r.weights.1 ≤ r.weights.2 then r.mat.a / r.mat.b else r.mat.c / r.mat.d

variable [LinearOrder I] [Fintype I]

def prepare (points : I → F) (S : Finset I) (k : ℕ) :=
  let tree := Tree.plan points
  fun values => (tree.solve S values Matrix.unit (0,k-1)).read

end Drift.Coding.Decode
