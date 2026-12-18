module

public import Drift.Data.Bytes
public import Drift.Data.Proofs.Bits

@[expose] public section
namespace Drift.Data

theorem bytes_ext {x y : Vector UInt8 n} (e : ∀ i j, lane x i j = lane y i j) : x = y := by
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact e ⟨i,hi⟩ ⟨j,hj⟩

theorem lane_packBytes (v : Fin n → Bits 8) (i : Fin n) (j : Fin 8) :
    lane (packBytes v) i j = v i j := by
  change (Vector.ofFn (fun k : Fin n => UInt8.ofBitVec (pack (v k))))[i.val].toBitVec.getLsbD j.val = _
  simp only [Vector.getElem_ofFn]
  rw [BitVec.getLsbD_eq_getElem (h := j.isLt), get_pack _ j]

theorem packBytes_lane (v : Vector UInt8 n) : packBytes (lane v) = v :=
  bytes_ext (lane_packBytes _)

end Drift.Data
