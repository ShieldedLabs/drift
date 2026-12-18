module

public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
/-! The first 64 nodes are lanes. The other 63 carry prover values. -/
noncomputable section
namespace Drift.LaneSkip
variable {F : Type} [Field F]
open Polynomial

abbrev Nodes (F : Type) := (Fin 64 ⊕ Fin 63) ↪ F
abbrev Message (F : Type) := Fin 63 → F
abbrev Input (H F : Type) (b : ℕ) := H × (Fin b → F)

variable (nodes : Nodes F)

def lane : Fin 64 ↪ F := ⟨fun i => nodes (.inl i), fun _ _ h => Sum.inl.inj (nodes.injective h)⟩

def extend (v : Fin 64 → F) : F[X] := Lagrange.interpolate Finset.univ (lane nodes) v

/-- Interpolate zero on all lanes and the submitted values on the other nodes. -/
def proposed (m : Message F) : F[X] :=
  Lagrange.interpolate Finset.univ nodes (Sum.elim (fun _ => 0) m)

end Drift.LaneSkip
