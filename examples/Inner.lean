module

public import examples.Frobenius

@[expose] public section
/-! Composition from Boolean R1CS and copy constraints to one packed claim.
The two reductions share the oracle log and the same ideal binding. -/
noncomputable section
namespace DriftLab.Inner
open Binary R1CS
open scoped Classical

variable {H F D : Type} [Field F] [Fintype F] [CharP F 2] {N p t b : ℕ}
  (I : Instance H (N*128) p t) (fixed : H → Bits (N*128))
  (B : Frobenius.Basis F) (nodes : LaneSkip.Nodes F) (later : D → Type)

abbrev Extra (H F D : Type) (N : ℕ) := Frobenius.Request H F N ⊕ D

def reply : Extra H F D N → Type
  | .inl _ => F
  | .inr q => later q

instance [∀ q, Fintype (later q)] (e : Extra H F D N) : Fintype (reply later e) := by
  cases e with
  | inl => exact inferInstanceAs (Fintype F)
  | inr q => exact inferInstanceAs (Fintype (later q))

instance [∀ q, Nonempty (later q)] (e : Extra H F D N) : Nonempty (reply later e) := by
  cases e with
  | inl => exact ⟨(0 : F)⟩
  | inr q => exact inferInstanceAs (Nonempty (later q))

abbrev Query (H F D : Type) [Field F] (N b : ℕ) := R1CS.Query H F (Extra H F D N) b

abbrev Answer (q : Query H F D N b) := R1CS.Answer nodes (reply later) q

def oracle : Frobenius.Oracle H F N (Answer (H := H) (N := N) (b := b) nodes later) where
  key := ⟨fun a => .prior (.later (.inl a)),fun _ _ e => by cases e; rfl⟩
  draw _ := Equiv.refl F

def protocol :=
  (R1CS.protocol I fixed nodes (reply later)).compose
    (Frobenius.protocol B fixed (publicHolds I) (oracle nodes later))

variable [∀ q, Fintype (later q)] [∀ q, Nonempty (later q)]

def rate (q : Query H F D N b) :=
  R1CS.rate nodes (reply later) q + Frobenius.rate (oracle nodes later) 7 q

def Security : Prop :=
  ∀ (H F : Type) [Field F] [Fintype F] [CharP F 2] (N p t : ℕ)
    (I : Instance H (N*128) p t) (fixed : H → Bits (N*128))
    (B : Frobenius.Basis F) (nodes : LaneSkip.Nodes F)
    (D : Type) (later : D → Type) [∀ q, Fintype (later q)] [∀ q, Nonempty (later q)],
    Sound (protocol I fixed B nodes later) (Log.weightedCount (rate nodes later))

/-- A continuation extracts packed words for the public word functional.
The composed extractor returns the original Boolean witness. -/
def Knowledge : Prop :=
  ∀ (H F : Type) [Field F] [Fintype F] [CharP F 2] (N p t : ℕ)
    (I : Instance H (N*128) p t) (fixed : H → Bits (N*128))
    (B : Frobenius.Basis F) (nodes : LaneSkip.Nodes F)
    (D : Type) (later : D → Type) [∀ q, Fintype (later q)] [∀ q, Nonempty (later q)]
    (Y V M : Type) (accept : Y → Prop)
    (tail : Reduction (O := Answer (H := H) (N := N) (b := p+t) nodes later)
      (.input (Frobenius.output B fixed (publicHolds I)) (Frobenius.Words F N))
      (.output accept V) M)
    (cost : Log (Answer (H := H) (N := N) (b := p+t) nodes later) → ℝ),
    Sound tail cost →
    KnowledgeSound (statement I fixed) ((protocol I fixed B nodes later).compose tail).verify
      (fun l h m => ((protocol I fixed B nodes later).compose tail).extract l h m ())
      (fun l => Log.weightedCount (rate nodes later) l + cost l)

end DriftLab.Inner
