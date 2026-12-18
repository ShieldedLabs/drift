module

@[expose] public section
namespace DriftLab.FiatShamir.Blake3

/-! The oracle has the widths of BLAKE3 compression. Every combination of
state, block, counter, length and flags is available to the adversary. -/

abbrev Word := BitVec 128
abbrev Digest := Word × Word
abbrev Block := Digest × Digest

/-- Message block, counter, byte length and flags. All combinations are queryable. -/
abbrev Input := Block × BitVec 64 × BitVec 32 × BitVec 32
abbrev Answer (_ : Digest × Input) := Digest × Digest

end DriftLab.FiatShamir.Blake3
