module

public import Drift.Probability.Uniform
public import Drift.Core.Knowledge
public import Mathlib.Data.Fintype.BigOperators

/-!
One compressed Fiat–Shamir chain. The adversary can call the raw oracle on
any state and block. Only the proof reconstructs the state of the protocol.
-/
@[expose] public section
noncomputable section
namespace Drift.Chain
open scoped Classical BigOperators

abbrev Raw (D B E : Type) (_ : D × B) := D × E

variable {D B E X Y : Type} [DecidableEq D] (seed : D)

/-- A fresh answer cannot be allowed to join a previously queried subtree. -/
def avoid (l : Log (Raw D B E)) (d : D) : Finset D :=
  (seed :: d :: (l.map fun e => e.input.1) ++ (l.map fun e => e.output.1)).toFinset

/-- Record the first violation anywhere in the log. A fixed predicate allows
    the same argument to protect every subcomputation in the chain. -/
def failed (loss : Log (Raw D B E) → Entry (Raw D B E) → Prop)
    (l : Log (Raw D B E)) : Prop :=
  List.reverseRec (motive := fun _ => Prop) False
    (fun h e earlier => earlier ∨ e.output.1 ∈ avoid seed h e.input.1 ∨ loss h e) l

variable (loss : Log (Raw D B E) → Entry (Raw D B E) → Prop)

variable [Fintype D] [Fintype E] [Nonempty E]

def bound {D : Type} [Fintype D] (n : ℕ) : ℝ := ((n : ℝ) * (n + 1)) / Fintype.card D

end Drift.Chain
