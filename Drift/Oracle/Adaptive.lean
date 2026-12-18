module

public import Drift.Core.Knowledge

@[expose] public section

/-! Group related oracle keys under one account. Each first answer changes
only its own account, even if it is a child asked before its parent. -/
noncomputable section
namespace Drift.Adaptive
open Finset
open scoped Classical BigOperators

variable {Q : Type} {O : Q → Type} [DecidableEq Q]

variable (root : Q → Q) (value : Log O → Q → ℝ)

def active (l : Log O) := (l.map fun e => root e.input).toFinset

def total (l : Log O) := ∑ j ∈ active root l, value l j

end Drift.Adaptive
