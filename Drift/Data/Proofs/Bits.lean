module

public import Drift.Data.Bits

@[expose] public section
namespace Drift.Data

theorem get_pack {n : Nat} (f : Fin n → Bool) (i : Fin n) : (pack f)[i.val] = f i := by
  simp [pack, ← BitVec.getLsbD_eq_getElem, List.getD_eq_getElem?_getD, i.isLt]

end Drift.Data
