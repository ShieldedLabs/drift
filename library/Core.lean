module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

/-! DriftLab. A reduction transforms public and private states forward and
extracts witnesses backwards. `Sound` bounds its drift. `KnowledgeSound`
states the end-to-end guarantee against an adaptive oracle algorithm. -/

namespace DriftLab
open scoped BigOperators Classical

variable {Q : Type} {O : Q → Type} {X Y : Type}

/-! ## Oracle algorithms and their shared log

`Q` is the type of complete queries, including all arguments. For several oracles
use a tagged union of their input types. `O q` is the type of an answer to `q`.
A sampled oracle would have type `(q : Q) → O q`. We sample only on demand. -/
section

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

end

/-! ## Boundaries and reductions -/

/-- Adjacent reductions share the public and private state types, the witness
    passed back by extraction, and the potential used in both soundness proofs. -/
structure Boundary (O : Q → Type) where
  /-- The current statement and any context the verifier carries with it. -/
  Public : Type
  /-- The honest prover's working state, including its private randomness. -/
  Private : Type
  /-- What extraction from the remaining reductions should recover. -/
  Witness : Type
  /-- A real value used only in the proof. It may depend on the entire log,
      even when extraction returns none. -/
  potential : Log O → Public → Option Witness → ℝ

/-- One reduction from A to B. Only the prover message M goes into the proof. -/
structure Reduction {O : Q → Type} (A B : Boundary O) (M : Type) where
  reduce : A.Public → M → Algo O B.Public
  prove : A.Public → A.Private → Algo O (M × B.Private)
  /-- Recover an input witness from the downstream witness and the final log. -/
  extract : Log O → A.Public → M → B.Witness → Option A.Witness

/-- The initial potential is one exactly when extraction recovers a valid witness. -/
noncomputable abbrev Boundary.input {W : Type} (rel : X → W → Prop)
    (Private : Type := Unit) : Boundary O where
  Public := X
  Private := Private
  Witness := W
  potential _ x a := if ∃ w, a = some w ∧ rel x w then 1 else 0

/-- Start extraction at the final check, typically with the trivial witness (). -/
noncomputable abbrev Boundary.output (accept : X → Prop)
    (Private : Type := Unit) (W : Type := Unit) : Boundary O :=
  .input (fun y (_ : W) => accept y) Private

variable {M N : Type} {A B C : Boundary O}

/-! ## Sequential composition -/
variable [DecidableEq Q]

/-- Empty composition passes all three kinds of state through unchanged. -/
def Reduction.id (A : Boundary O) : Reduction A A Unit where
  reduce x _ := .done x
  prove _ s := .done ((), s)
  extract _ _ _ w := some w

/-- Run both reductions in one oracle experiment. Extraction uses the completed log of this run. -/
def Reduction.compose (R : Reduction A B M) (S : Reduction B C N) :
    Reduction A C (M × N) where
  reduce x mn := (R.reduce x mn.1).bind fun y => S.reduce y mn.2
  prove x s :=
    (R.prove x s).bind fun (m,t) =>
    (R.reduce x m).bind fun y =>
    (S.prove y t).bind fun (n,u) => .done ((m,n),u)
  extract l x mn w := do
    let y ← (R.reduce x mn.1).replay l
    let v ← S.extract l y mn.2 w
    R.extract l x mn.1 v

/-- The submitted proof carries one prover message per round. The verifier recovers the challenges. -/
def Messages (M : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => M × Messages M n

def Reduction.iterate {A : Boundary O} (r : Reduction A A M) : (n : ℕ) →
    Reduction A A (Messages M n)
  | 0 => .id _
  | n + 1 => r.compose (Reduction.iterate r n)

/-- Change the representation of the message and public output. The private state
    and extraction witness pass through unchanged. -/
def Reduction.repack {Y : Type} (R : Reduction A B M) (e : M ≃ N) (pack : B.Public → Y)
    {potential : Log O → Y → Option B.Witness → ℝ} :
    Reduction A ⟨Y, B.Private, B.Witness, potential⟩ N where
  reduce x n := (R.reduce x (e.symm n)).bind fun y => .done (pack y)
  prove x s := (R.prove x s).bind fun (m,t) => .done (e m,t)
  extract l x n := R.extract l x (e.symm n)

/-- A deterministic statement and an optional oracle computation initialize
    the reduction. Extraction replays the same calls on the final log. -/
def Reduction.initialize {I D : Type} {P : X → Prop}
    (r : Reduction (O := O) (.output fun z : D × X => P z.2) A M)
    (init : I → X) (beginAt : I → Algo O D) :
    Reduction (O := O) (.output fun i => P (init i)) A M where
  reduce i m := (beginAt i).bind fun u => r.reduce (u,init i) m
  prove i w := (beginAt i).bind fun u => r.prove (u,init i) w
  extract l i m w := ((beginAt i).replay l).bind fun u => r.extract l (u,init i) m w

/-- Run the reduction and check the public predicate on its final boundary. -/
def Reduction.verify {V W : Type} {accept : Y → Prop}
    (r : Reduction A (.output accept V W) M) (x : A.Public) (m : M) : Algo O Prop :=
  (r.reduce x m).bind fun y => .done (accept y)

/-! ## Soundness -/
variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]

/-- The adversary chooses the input and proof. Public replay uses the same oracle table. -/
def Reduction.run (R : Reduction A B M) (adv : Algo O (A.Public × M)) :
    Algo O (A.Public × M × B.Public) :=
  adv.bind fun (x,m) => (R.reduce x m).bind fun y => .done (x,m,y)

/-- Expected change in potential. Both boundaries see the same final log.
    The downstream witness can be chosen after seeing the result. -/
noncomputable def Reduction.drift (R : Reduction A B M)
    (adv : Algo O (A.Public × M))
    (choose : Log O → A.Public → M → B.Public → Option B.Witness) : ℝ :=
  (R.run adv).expect [] fun l (x,m,y) =>
    let b := choose l x m y
    let a := b.bind (R.extract l x m)
    B.potential l y b - A.potential l x a

/-- Bound the drift for every adversary and every downstream witness rule.
    The right side can use any real expression on the final log. -/
def Sound (R : Reduction A B M) (f : Log O → ℝ) : Prop :=
  ∀ adv choose, R.drift adv choose ≤ (R.run adv).expect [] (fun l _ => f l)

/-- The adversary and verifier share one log. A fixed extractor sees that log,
    the statement and the submitted proof. Failure means acceptance without a valid extracted witness. -/
def KnowledgeSound {M W : Type} (rel : X → W → Prop) (verify : X → M → Algo O Prop)
    (extract : Log O → X → M → Option W) (bound : Log O → ℝ) : Prop :=
  ∀ adv : Algo O (X × M),
    let run := adv.bind fun (x,m) => (verify x m).bind fun ok => .done (x,m,ok)
    run.prob (fun l (x,m,ok) => ok ∧ ¬ ∃ w, extract l x m = some w ∧ rel x w) ≤
      run.expect [] (fun l _ => bound l)

end DriftLab
