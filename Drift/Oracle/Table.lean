module

public import Drift.Core.Oracle
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-! Replace lazy sampling by an independent table for proofs about changes
of oracle coordinates. The algorithm observes only the answers it requests. -/
@[expose] public section
noncomputable section
namespace Drift.Table
open Finset
open scoped BigOperators
variable {Q X : Type} {O : Q → Type} [DecidableEq Q]

def play (t : ∀ i, O i) (g : Algo O X) (l : Log O) : Log O × X :=
  match g with
  | .done x => (l,x)
  | .query i next =>
    match l.lookup i with
    | some a => play t (next a) l
    | none => play t (next (t i)) (l ++ [⟨i,t i⟩])

variable [Fintype Q] [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]

section Search
end Search
end Drift.Table
