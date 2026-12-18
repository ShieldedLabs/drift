module

public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace Drift.Data

/-- Root-to-leaf binary path of depth `d` (`2^d` leaves; head = top split, last = bottom bit). -/
inductive BitPath : ℕ → Type where
  | nil : BitPath 0
  | cons {d : ℕ} (goRight : Bool) (rest : BitPath d) : BitPath (d + 1)
  deriving DecidableEq

namespace BitPath

def toFun : {d : ℕ} → BitPath d → (Fin d → Bool)
  | 0, .nil => Fin.elim0
  | _ + 1, .cons b rest => Fin.cons b rest.toFun

def ofFun : {d : ℕ} → (Fin d → Bool) → BitPath d
  | 0, _ => .nil
  | _ + 1, f => .cons (f 0) (ofFun (fun i => f i.succ))

def equivFinFun (d : ℕ) : BitPath d ≃ (Fin d → Bool) where
  toFun := toFun
  invFun := ofFun
  left_inv p := by
    induction p with
    | nil => rfl
    | cons b rest ih =>
        simp only [toFun, ofFun, Fin.cons_zero, Fin.cons_succ]
        exact congrArg (cons b) ih
  right_inv f := by
    induction d with
    | zero => funext i; exact Fin.elim0 i
    | succ _ ih =>
        funext i
        cases i using Fin.cases with
        | zero => simp [toFun, ofFun]
        | succ j =>
            simp only [toFun, ofFun, Fin.cons_succ]
            exact congrFun (ih (fun k => f k.succ)) j

/-- Leaf index in `0 .. 2^d - 1` (head of `BitPath` is MSB `2^(d-1)`, last bit is LSB `1`). -/
def toNat : {d : ℕ} → BitPath d → ℕ
  | 0, .nil => 0
  | d + 1, .cons goRight rest => (if goRight then 2 ^ d else 0) + rest.toNat

/-- Inverse conversion from `idx < 2^d` to `BitPath d`. -/
def ofNat : (d : ℕ) → ℕ → BitPath d
  | 0, _ => .nil
  | d + 1, idx => .cons (decide (2 ^ d ≤ idx % 2 ^ (d + 1))) (ofNat d (idx % 2 ^ d))

end BitPath

instance (d : ℕ) : Fintype (BitPath d) :=
  Fintype.ofEquiv (Fin d → Bool) (BitPath.equivFinFun d).symm

instance (d : ℕ) : Nonempty (BitPath d) :=
  ⟨BitPath.ofFun (fun _ => false)⟩

end Drift.Data
