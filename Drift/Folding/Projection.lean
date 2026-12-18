module

public import Drift.Binary.Tables

/-! The opening carries every lane except the all-zero lane. The missing
scalar is determined by the fold result, supplied by the prover at a link
and computed from the reconstructed column at the terminal check. -/

@[expose] public section
noncomputable section
namespace Drift.Projection
open Drift.Binary
open scoped Classical

variable {F : Type} [Field F] {b n : ℕ}

def zero (b : ℕ) : Bits b := fun _ => false

abbrev Sent (F : Type) (b : ℕ) := {i : Bits b // i ≠ zero b} → F

def fill (v : Sent F b) (u : F) : Cube b F :=
  fun i => if h : i = zero b then u else v ⟨i,h⟩

def coefficient : {n : ℕ} → Path F b n → F
  | _, .start => 1
  | _, .push p r => coefficient p * (1-r)

def restore (p : Path F b 0) (y : F) (v : Sent F b) : Cube b F :=
  fill v ((y - p.apply (fill v 0) Fin.elim0) / coefficient p)

end Drift.Projection
