module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Drift.Core.Accounting
public import Drift.Core.Knowledge

/-! Keep the local proof of soundness available after the adversary chooses
which branch to use. Each log earns a nonnegative allowance. A successful
replay spends at most that allowance, for any downstream witness. -/
@[expose] public section
noncomputable section
namespace Drift
open scoped Classical BigOperators

variable {Q : Type} {O : Q → Type} [DecidableEq Q]
    [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)] {f g : Log O → ℝ}

structure Allowance (cost : Log O → ℝ) where
  value : Log O → ℝ
  empty : value [] = 0
  nonneg : ∀ l, 0 ≤ value l
  drift : HasDrift value cost

/-- A local charge can be transported to another representation of
the request, provided the response is renamed by a bijection. -/
structure Loss (O : Q → Type) [∀ i, Fintype (O i)] (rate : Q → ℝ) where
  value : Entry O → ℝ
  nonneg : ∀ e, 0 ≤ value e
  mean : ∀ i, (𝔼 a : O i, value ⟨i,a⟩) ≤ rate i

variable {A B C : Boundary O} {M N : Type} {r : Reduction A B M} {s : Reduction B C N}

/-- The two seam potentials cancel on the same replay, even when the
    choice of this replay is made after seeing the whole log. -/
def Covers (r : Reduction A B M) (l : Log O) (v : ℝ) :=
  ∀ x m y, (r.reduce x m).replay l = some y → ∀ w,
    B.potential l y w - A.potential l x (w.bind (r.extract l x m)) ≤ v

def Accounted (r : Reduction A B M) (cost : Log O → ℝ) : Prop :=
  ∃ a : Allowance cost, ∀ l, Covers r l (a.value l)

end Drift
