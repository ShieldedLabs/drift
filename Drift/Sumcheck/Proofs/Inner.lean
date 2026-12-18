module

public import Drift.Sumcheck.Inner
public import Drift.Sumcheck.Proofs.R1CS
public import Drift.Sumcheck.Proofs.Frobenius

@[expose] public section
noncomputable section
namespace Drift.Inner
open Binary R1CS
open scoped Classical

theorem verified : Security := by
  intro H F _ _ _ N p t I fixed B nodes D later _ _
  exact (R1CS.verified H F (N*128) p t I fixed nodes (Extra H F D N)
    (reply later)).composeRates
      (Frobenius.verified H F N B fixed (publicHolds I) _ _ (oracle nodes later))

theorem knowledge : Knowledge := by
  intro H F _ _ _ N p t I fixed B nodes D later _ _ Y V M accept tail cost tail_sound
  apply ((verified H F N p t I fixed B nodes D later).compose tail_sound).knowledge
  exact fun _ _ _ w ext valid => ⟨w,ext,valid⟩

variable {H F D : Type} [Field F] [Fintype F] [CharP F 2] {N p t : ℕ}
  (I : Instance H (N*128) p t) (fixed other : H → Bits (N*128))
  (B : Frobenius.Basis F) (nodes : LaneSkip.Nodes F) (later : D → Type)

/-- The full verifier algorithm up to the packed claim, including all
requests and the output target, is independent of the ideal opening map. -/
theorem public_reduction :
    (protocol I fixed B nodes later).reduce = (protocol I other B nodes later).reduce := by
  let o := oracle (H := H) (N := N) (b := p+t) nodes later
  have rounds (k : ℕ) :
      (Frobenius.rounds B fixed (publicHolds I) o k).reduce =
      (Frobenius.rounds B other (publicHolds I) o k).reduce := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Frobenius.rounds,Reduction.compose,ih]
      rfl
  have switch :
      (Frobenius.protocol B fixed (publicHolds I) o).reduce =
      (Frobenius.protocol B other (publicHolds I) o).reduce := by
    simp only [Frobenius.protocol,Reduction.repack,Reduction.compose,rounds]
    rfl
  dsimp only [o] at switch
  simp only [protocol,Reduction.compose,R1CS.public_reduction I fixed nodes
    (reply (H := H) (F := F) (N := N) later) other,switch]

omit [CharP F 2]
variable [∀ q, Fintype (later q)] {b : ℕ}

private theorem r1cs_free (e : Extra H F D N) :
    R1CS.rate (H := H) (b := b) nodes (reply later) (.prior (.later e)) = 0 := by
  simp [R1CS.rate,R1CS.packetRate,R1CS.skipRate,R1CS.mixRate,Sumcheck.rate]

theorem switch_rate (a : Frobenius.Request H F N) :
    rate nodes later (oracle (b := b) nodes later |>.key a) =
      if a.level < 7 then (1:ℝ) / Fintype.card F else 0 := by
  let o := oracle (H := H) (N := N) (b := b) nodes later
  change R1CS.rate nodes (reply later) (o.key a) + Frobenius.rate o 7 (o.key a) = _
  have free : R1CS.rate nodes (reply later) (o.key a) = 0 := r1cs_free nodes later (.inl a)
  rw [free]
  simp only [zero_add,Frobenius.rate,o.key.injective.extend_apply]

theorem later_rate (q : D) :
    rate (H := H) (N := N) (b := b) nodes later (.prior (.later (.inr q))) = 0 := by
  let o := oracle (H := H) (N := N) (b := b) nodes later
  have miss : ¬ ∃ a, o.key a = .prior (.later (.inr q)) := by
    rintro ⟨a,h⟩
    cases h
  rw [rate,r1cs_free]
  dsimp only [o] at miss
  simp [Frobenius.rate,Function.extend,miss]

end Drift.Inner
