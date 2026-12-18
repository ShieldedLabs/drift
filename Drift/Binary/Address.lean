module

public import Drift.Binary.Index

/-! The same little-endian address is used by the leaf verifier and
by the backwards proof of mask placement. -/
@[expose] public section
noncomputable section
namespace Drift.Address
open Drift.Binary
variable {m n : ℕ}

def flat (i : Bits n) (j : Bits m) :=
  (Coding.index m j).val * 2^n + (Coding.index n i).val

end Drift.Address
