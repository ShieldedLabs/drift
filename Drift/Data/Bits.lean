module

@[expose] public section
namespace Drift.Data

abbrev Bits (n : Nat) := Fin n → Bool

/-- The first occupied lane is the low bit of the packed operand. -/
def pack {n : Nat} (lanes : Bits n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn lanes)).cast (by simp)

end Drift.Data
