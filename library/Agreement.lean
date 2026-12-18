module

public import library.Binary
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Defs

@[expose] public section
/-! One fixed partial word. An erasure hides the entire tuple of symbols at a position.
    Paths act on the table and on each available tuple by exactly the same folds. -/
noncomputable section
namespace DriftLab.Binary
open scoped Classical

variable {F I : Type} [Field F] {b m n : ℕ}

structure View (F : Type) [Field F] (I : Type) (m b : ℕ) where
  encode : Cube m F →ₗ[F] (I → F)
  word : I → Option (Cube b F)
  cutoff : ℕ
  width : ℕ+

namespace View
variable [Fintype I] (v : View F I m b)

def matchesAt (p : Path F b n) (t : Table F m n) (i : I) : Prop :=
  (v.word i).map p.apply = some (fun j => v.encode (t j) i)

def support (p : Path F b n) (t : Table F m n) :=
  Finset.univ.filter (v.matchesAt p t)

def valid (s : Sum F m b) (t : Table F m b) : Prop :=
  s.holds t ∧ v.cutoff < (v.support .start t).card

def ramp (base x : ℕ) : ℝ :=
  min 1 (((x - base : ℕ) : ℝ) / (v.width.val : ℝ))

/-- The proof can refer to the unique pinned table before extraction finds it.
    On an ambiguous pin the stage proof must pay for that event separately. -/
def baseline (p : Path F b n) (pinned : Table F m b → Prop) (h : Table F m n) : ℕ :=
  if a : ∃ t, pinned t ∧ p.apply t = h then (v.support .start a.choose).card else v.cutoff

def score (p : Path F b n) (pinned : Table F m b → Prop) (h : Table F m n) : ℝ :=
  v.ramp (v.baseline p pinned h) (v.support p h).card

/-- The decoder receives each original column punctured to the very same support.
    Only the exit consumer needs this operation. -/
def recover (decode : (I → Option F) → Option (Cube m F))
    (p : Path F b 0) (h : Table F m 0) : Option (Table F m b) :=
  let keep := v.support p h
  let lane := fun j : Bits b => decode fun i =>
    if i ∈ keep then (v.word i).map (fun x => x j) else none
  if ok : ∀ j, (lane j).isSome then some (fun j => (lane j).get (ok j)) else none

end View
end DriftLab.Binary
