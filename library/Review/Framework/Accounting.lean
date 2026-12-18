module

public import library.Review.Framework.Oracle
public import Mathlib.Data.List.Induction

@[expose] public section
namespace DriftLab
open scoped BigOperators

variable {Q : Type} {O : Q → Type}

/-- Count distinct queries with a weight for each key, including abandoned attempts. -/
noncomputable def Log.weightedCount (rate : Q → ℝ) (l : Log O) : ℝ :=
  (l.map fun e => rate e.input).sum

/-- Apply a term to each first answer with the history just before that answer. -/
noncomputable def Log.sumFresh (f : Log O → Entry O → ℝ) (l : Log O) : ℝ :=
  List.reverseRec (motive := fun _ => ℝ) 0 (fun h e s => s + f h e) l

variable [DecidableEq Q] [∀ i, Fintype (O i)]

/-- Conditional on each fresh query, the expected change in φ is at most
    the expected change in f. -/
def HasDrift [∀ i, Nonempty (O i)] (φ f : Log O → ℝ) : Prop :=
  ∀ l, Log.Clean l → ∀ i, Log.lookup l i = none →
    (𝔼 a : O i,
      let t := l ++ [⟨i,a⟩]
      φ t - f t) ≤ φ l - f l

end DriftLab
