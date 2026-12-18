module

public import Drift.Oracle.Adaptive

@[expose] public section

/-! A probe enables a menu of child keys. Before the probe, an already
answered child contributes its realized gain averaged over the unknown probe.
After the probe, an unanswered child reserves its conditional excess. -/
noncomputable section
namespace Drift.Probe
open Finset
open scoped Classical BigOperators
variable {P K C : Type} [Fintype P] [Fintype K] [Fintype C]
  (g : P → K → C → ℝ) (q : ℝ)

def excess (p : P) (k : K) := max 0 (q * (𝔼 c, g p k c) - 1)

def amount (known : Bool) (p : P) (k : K) : Option C → ℝ
  | some c => g p k c
  | none => if known then excess g q p k / q else 0

def value (x : Option P) (t : P → K → Option C) : ℝ :=
  match x with
  | none => 𝔼 p, ∑ k, amount g q false p k (t p k)
  | some p => ∑ k, amount g q true p k (t p k)

end Drift.Probe
