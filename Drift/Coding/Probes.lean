module

public import Drift.Binary.Prover
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Drift.Coding.Sampling

@[expose] public section

/-! Collision bounds for multilinear probes. All averages are finite and uniform. -/
noncomputable section
namespace Drift.Coding
open Finset Binary
open scoped Classical BigOperators

variable {F : Type} [Field F] {m n k : ℕ}

def mle (z : Fin n → F) (t : Cube n F) := ∑ i, basis z i * t i

variable [Fintype F]

/-- A vector of evaluations is one linear map on a table. -/
def probe (z : Fin k → Point F m n) : Table F m n →ₗ[F] (Fin k → F) where
  toFun t i := eval (z i) t
  map_add' a b := by ext; simp [eval, mul_add, sum_add_distrib]
  map_smul' r a := by ext; simp [eval, mul_sum, mul_left_comm]

end Drift.Coding
