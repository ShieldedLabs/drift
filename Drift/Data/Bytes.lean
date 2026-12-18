module

public import Drift.Data.Bits

@[expose] public section
namespace Drift.Data

def packBytes {n} (v : Fin n → Bits 8) := Vector.ofFn fun i => UInt8.ofBitVec (pack (v i))

def lane (v : Vector UInt8 n) (i : Fin n) (j : Fin 8) := (v.get i).toBitVec.getLsbD j.val

/-- Decode exactly the specified range, with the low byte first. -/
def readLE (bytes : ByteArray) (offset width : Nat) (fits : offset + width ≤ bytes.size) : Nat :=
  (List.finRange width).foldr (fun i high => bytes[offset+i.val].toNat + 256 * high) 0

end Drift.Data
