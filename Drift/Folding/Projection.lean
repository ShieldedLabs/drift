module

public import Drift.Binary.Tables
import Mathlib.Tactic.Ring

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

private theorem cons_zero (i : Bits n) (a : Bool) :
    Fin.cons a i = zero (n+1) ↔ a = false ∧ i = zero n := by
  constructor
  · intro h
    exact ⟨by simpa [zero] using congrFun h 0, funext fun j => by
      simpa [zero] using congrFun h j.succ⟩
  · rintro ⟨rfl,rfl⟩
    funext j
    cases j using Fin.cases <;> simp [zero]

/-- At every intermediate fold only the all-zero lane changes. -/
private theorem change_first (p : Path F b n) (v : Sent F b) (u : F) (i : Bits n) :
    p.apply (fill v u) i = p.apply (fill v 0) i +
      if i = zero n then u * coefficient p else 0 := by
  induction p with
  | start =>
    by_cases h : i = zero b <;> simp [Path.apply, fill, coefficient, h]
  | @push n p r ih =>
    simp only [Path.apply, fold, Pi.add_apply, Pi.smul_apply, smul_eq_mul, side,
      ih, cons_zero, coefficient]
    by_cases h : i = zero n <;> simp [h]
    ring

def restore (p : Path F b 0) (y : F) (v : Sent F b) : Cube b F :=
  fill v ((y - p.apply (fill v 0) Fin.elim0) / coefficient p)

variable (p : Path F b 0) (ok : coefficient p ≠ 0)
include ok

theorem project (y : F) (v : Sent F b) : p.apply (restore p y v) Fin.elim0 = y := by
  unfold restore
  rw [change_first, ite_eq_left (Subsingleton.elim _ _), div_mul_cancel₀ _ ok, add_sub_cancel]

theorem roundtrip (x : Cube b F) :
    restore p (p.apply x Fin.elim0) (fun i => x i.val) = x := by
  let v : Sent F b := fun i => x i.val
  have eq : fill v (x (zero b)) = x := by
    funext i
    by_cases h : i = zero b <;> simp [fill, v, h]
  have value := change_first p v (x (zero b)) Fin.elim0
  rw [eq, ite_eq_left (Subsingleton.elim _ _)] at value
  change fill v ((p.apply x Fin.elim0 - p.apply (fill v 0) Fin.elim0) / coefficient p) = x
  rw [value, add_sub_cancel_left, mul_div_cancel_right₀ _ ok, eq]

end Drift.Projection
