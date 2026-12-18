module

public import Drift.FiatShamir.Compression
public import Mathlib.Data.FinEnum
public import Drift.FiatShamir.Proofs.Chain
import Mathlib.Data.BitVec

@[expose] public section
noncomputable section
namespace Drift.FiatShamir.Blake3
open scoped Classical

theorem stateSize : Fintype.card Digest = 2^256 := by
  have word : Fintype.card Word = 2^128 :=
    (Fintype.card_congr (BitVec.equivFin (m := 128)).toEquiv).trans (Fintype.card_fin _)
  rw [Fintype.card_prod, word, ← pow_add]

end Drift.FiatShamir.Blake3
