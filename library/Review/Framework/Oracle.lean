module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section
namespace DriftLab
open scoped BigOperators Classical

variable {Q : Type} {O : Q → Type} {X Y : Type}

/-! ## Oracle algorithms and their shared log

`Q` is the type of complete queries, including all arguments. For several oracles
use a tagged union of their input types. `O q` is the type of an answer to `q`.
A sampled oracle would have type `(q : Q) → O q`. We sample only on demand. -/

/-- A terminating algorithm. The key determines the answer type. -/
inductive Algo (O : Q → Type) (A : Type) where
  | done (result : A)
  | query (q : Q) (next : O q → Algo O A)

structure Entry (O : Q → Type) where
  input : Q
  output : O input

/-- First answers in chronological order, including abandoned attempts. -/
abbrev Log (O : Q → Type) := List (Entry O)

def Algo.bind (p : Algo O X) (f : X → Algo O Y) : Algo O Y :=
  match p with
  | .done x => f x
  | .query i next => .query i fun a => (next a).bind f

variable [DecidableEq Q]

def Log.lookup (l : Log O) (i : Q) : Option (O i) :=
  l.findSome? fun e =>
    if h : e.input = i then some (h ▸ e.output) else none

/-- Each key appears at most once. Repeated queries leave the log unchanged. -/
inductive Log.Clean : Log O → Prop where
  | empty : Clean []
  | fresh {l : Log O} {i : Q} (a : O i)
      (ok : Clean l) (miss : Log.lookup l i = none) : Clean (l ++ [⟨i,a⟩])

/-- Run using only recorded answers. A missing key causes replay to fail. -/
def Algo.replay (p : Algo O X) (l : Log O) : Option X :=
  match p with
  | .done x => some x
  | .query i next => (Log.lookup l i).bind fun a => (next a).replay l

variable [∀ i, Fintype (O i)]

/-- A fresh query takes the uniform average over all possible answers.
    A repeated query reuses the logged answer. Every answer type must be nonempty. -/
noncomputable def Algo.expect [∀ i, Nonempty (O i)] (p : Algo O X) (l : Log O)
    (f : Log O → X → ℝ) : ℝ :=
  match p with
  | .done x => f l x
  | .query i next =>
    match Log.lookup l i with
    | some a => (next a).expect l f
    | none => 𝔼 a : O i, (next a).expect (l ++ [⟨i,a⟩]) f

variable [∀ i, Nonempty (O i)]

noncomputable def Algo.prob (p : Algo O X) (event : Log O → X → Prop) : ℝ :=
  p.expect [] fun l x => if event l x then 1 else 0

/-- The submitted proof carries one prover message per round. The verifier recovers the challenges. -/
def Messages (M : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => M × Messages M n

end DriftLab
