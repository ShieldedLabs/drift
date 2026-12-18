module

public import library.Review.Library.Sumcheck
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
/-! The first 64 nodes are lanes. The other 63 carry prover values.
The terminal equation mixes three gate claims and a copy check. -/
noncomputable section
namespace DriftLab
open scoped Classical
variable {H F : Type} [Field F]

namespace LaneSkip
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

end LaneSkip

namespace R1CS
open Binary

variable {n : ℕ}

def parity (w : Bits n) (l : List (Fin n)) := l.foldr (fun j b => w j ^^ b) false

def bit (v : Bool) : F := if v then 1 else 0

abbrev Input (H F : Type) (b : ℕ) := LaneSkip.Input H F b
abbrev Terminal (H F : Type) [Field F] (b : ℕ) :=
  Sumcheck.State (Input H F b × F) F b 0

abbrev Mix (F : Type) := Fin 3 → F

def rhs {b : ℕ} (x : Terminal H F b) (m : F × F) (r : Mix F) :=
  m.1 + r 0 * m.2 + r 1 * (x.target + x.scale * (m.1 * m.2))

end R1CS
end DriftLab
