module

public import Drift.Decoding.Matrix
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Sort

/-! Balanced rational interpolation. Each subtree returns a matrix of
degree at most its number of retained points. Reduce the incoming matrix
modulo the child's product so only local-size polynomials descend. -/
@[expose] public section
noncomputable section
namespace Drift.Coding.Decode
open Polynomial Finset Lagrange

structure Tree (I F : Type) [Field F] where
  poly : F[X]
  /-- Sum a local cost over the tree, indexed by the degree of each modulus. -/
  charge : (ℕ → ℕ) → ℕ
  solve : Finset I → (I → F) → Matrix F → Weights → Change F

namespace Tree
variable {I F : Type} [Field F]

def empty : Tree I F := ⟨1,fun _ => 0,fun _ _ _ w => ⟨Matrix.unit,w⟩⟩

def leaf [DecidableEq I] (i : I) (x : F) : Tree I F :=
  ⟨X - C x,fun cost => cost 1,fun keep y m w =>
    if i ∈ keep then Change.pivot x (m.test x (y i)) w else ⟨Matrix.unit,w⟩⟩

def join (a b : Tree I F) : Tree I F where
  poly := a.poly * b.poly
  charge cost := a.charge cost + b.charge cost + cost (a.poly * b.poly).natDegree
  solve keep y m w :=
    let l := a.solve keep y (m.reduce a.poly) w
    let r := b.solve keep y ((l.mat.mul (m.reduce b.poly)).reduce b.poly) l.weights
    ⟨r.mat.mul l.mat,r.weights⟩

/-- The shape and position order are fixed before seeing any symbol.
All moduli are fixed. An erasure performs the identity update. -/
def build [DecidableEq I] (x : I → F) : ℕ → List I → Tree I F
  | _, [] => empty
  | 0, i::_ => leaf i (x i)
  | n+1, is => join (build x n (is.take (2^n))) (build x n (is.drop (2^n)))

section Correctness
variable [DecidableEq I] {x : I → F} {S T : Finset I} {a b : Tree I F}

def Valid (x : I → F) (S : Finset I) (a : Tree I F) :=
  a.poly = nodal S x ∧ ∀ keep y m w,
    let r := a.solve keep y m w
    r.Valid w (S ∩ keep).card ∧ ∀ i ∈ S ∩ keep, (r.mat.mul m).test (x i) (y i) = (0,0)

end Correctness

variable [Fintype I] [LinearOrder I]

/-- Positions are fixed in increasing order. On a binary domain the
program walks consecutive indices without materializing a permutation. -/
def plan (x : I → F) :=
  build x (Nat.clog 2 (Fintype.card I)) (univ.sort (· ≤ ·))

section Intervals
variable {N : ℕ} (x : Fin N → F)

def interval (base height : ℕ) (bound : base + 2^height ≤ N) :=
  build x height (List.ofFn fun i : Fin (2^height) => (⟨base+i.val,by omega⟩ : Fin N))

end Intervals

end Tree
end Drift.Coding.Decode
