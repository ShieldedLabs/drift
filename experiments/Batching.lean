module

import examples.Folding
import Mathlib.Algebra.Field.ZMod

/-! Two folds over five elements. Send opposite false values at two fresh points.
    The first batch cancels with unit weights. An anchor cannot cancel with it. -/
noncomputable section
namespace DriftLab.Folding.Batching
open Binary

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev K := ZMod 5
abbrev shape : Shape := ⟨1, 2, 1, fun _ => 2, 0⟩

def initial (y : K) : State K shape 2 :=
  start ⟨0,0,0⟩ (fun _ => (0,0)) (fun _ => y)

def opposite {n : ℕ} : Reply K shape n :=
  fun i => if i.val = 0 then (1,1) else (-1,-1)

def interior (y : K) : State K shape 1 :=
  advance (initial y) (⟨0,0,0⟩,0) (fun i => (0, fun _ => i.val)) opposite (0,0,fun _ => 1)

example : ¬ (interior 0).exact 0 := by
  intro h
  have k := h.2.2.2 (0 : Fin 2)
  simp [interior, advance, opposite, Evaluation.holds, eval] at k

example : (interior 0).eligible 0 := by
  simp [State.eligible, interior, advance, initial, start, State.ready, Binary.Sum.batch,
    Binary.Sum.advance, Binary.Sum.Cubic.atPoint, Binary.Sum.holds, Binary.Sum.value,
    Evaluation.advance, opposite, Evaluation.holds, eval]
  decide

-- Change only the entry answer.
example : ¬ (interior 1).eligible 0 := by
  intro h
  have k := h.2.2 (0 : Fin 1)
  simp [interior, advance, initial, start, State.anchors, Evaluation.advance, Evaluation.holds, eval] at k

-- The identical opposite pair is caught at exit.
def last : State K shape 0 :=
  advance (interior 0) (⟨0,0,0⟩,0) (fun i => (0, fun _ => i.val)) opposite (0,0,())

example : ¬ last.eligible 0 := by
  intro h
  have k := h.2.2.2 (0 : Fin 2)
  simp [last, advance, opposite, Evaluation.holds, eval] at k

end DriftLab.Folding.Batching
