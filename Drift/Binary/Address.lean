module
public import Drift.Binary.Index
import Mathlib.Tactic.Ring

/-! The same little-endian address is used by the leaf verifier and
by the backwards proof of mask placement. -/
@[expose] public section
noncomputable section
namespace Drift.Address
open Drift.Binary
variable {m n : ℕ}

theorem cons_index (d : Bool) (i : Bits n) :
    (Coding.index (n+1) (Fin.cons d i)).val =
      2 * (Coding.index n i).val + (if d then 1 else 0) := by
  change (∑ j : Fin (n+1), (finTwoEquiv.symm ((Fin.cons d i : Bits (n+1)) j)).val * 2 ^ j.val) =
    2 * (∑ j : Fin n, (finTwoEquiv.symm (i j)).val * 2 ^ j.val) + _
  rw [Fin.sum_univ_succ, Finset.mul_sum, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [Fin.cons_succ, Fin.val_succ, pow_succ]
    ring
  · rw [Fin.cons_zero]; cases d <;> rfl

def flat (i : Bits n) (j : Bits m) :=
  (Coding.index m j).val * 2^n + (Coding.index n i).val

theorem pair (b : Bool) (i : Bits n) (j : Bits m) :
    flat (Fin.cons b i) j = 2 * flat i j + (if b then 1 else 0) := by
  rw [flat,flat,cons_index,pow_succ]
  ring

theorem append (i : Bits n) (j : Bits m) :
    flat Fin.elim0 (Fin.append i j) = flat i j := by
  have z : (Coding.index 0 Fin.elim0).val = 0 := by
    simp
  rw [flat,flat,z,pow_zero,mul_one,add_zero]
  change (∑ k : Fin (n+m), (finTwoEquiv.symm ((Fin.append i j : Bits (n+m)) k)).val * 2^k.val) =
    (∑ k : Fin m, (finTwoEquiv.symm (j k)).val * 2^k.val) * 2^n +
      ∑ k : Fin n, (finTwoEquiv.symm (i k)).val * 2^k.val
  rw [Fin.sum_univ_add,add_comm,Finset.sum_mul]
  simp [pow_add,mul_comm,mul_assoc]

end Drift.Address
