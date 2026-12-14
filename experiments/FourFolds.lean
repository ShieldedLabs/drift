module

public import examples.Proofs.FoldGain
public import examples.Proofs.Disclosure
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
/-! Four folds with typed ideal draws, for a fixed word. Keys identify public
    states directly. FourAdaptive and FourRecovery prove the shared-log bound. -/
noncomputable section
namespace DriftLab.Folding.Four
open Binary
open scoped Classical

abbrev F := GaloisField 2 128
local instance : Fintype F := Fintype.ofFinite _
abbrev Position := Fin 65536
abbrev Column := Cube 14 F
abbrev Input := Binary.Sum F 14 4
abbrev Sample := Fin 67 ↪ Position

inductive Query where
  | entry (s : Input)
  | probes {n : ℕ} (x : State F four (n+1)) (a : Packet F four)
  | close {n : ℕ} (x : State F four (n+1)) (a : Packet F four)
      (p : Points F four n) (e : Reply F four n) (i : Nonce four)
  | positions (x : State F four 0) (h : Table F 14 0)

abbrev Output : Query → Type
  | .entry _ => Fin 10 → Point F 14 4
  | .probes (n := n) .. => Points F four n
  | .close (n := n) .. => Coins F four n
  | .positions .. => Sample

instance (q : Query) : Fintype (Output q) := by
  cases q with
  | @close n => cases n <;> simp only [Output, Coins, Weights] <;> infer_instance
  | _ => infer_instance

instance (q : Query) : Nonempty (Output q) := by
  cases q with
  | @close n => cases n <;> simp only [Output, Coins, Weights] <;> infer_instance
  | positions => exact ⟨⟨Fin.castLE (by decide), Fin.castLE_injective _⟩⟩
  | _ => infer_instance

def draws : Draws F four Output where
  entry t := .query (.entry t) .done
  probes x a := .query (.probes x a) .done
  close x a p e i := .query (.close x a p e i) .done

variable (encode : Column →ₗ[F] (Position → F)) (word : Position → Option (Cube 4 F))

def view : View F Position 14 4 := ⟨encode,word,17407,95⟩

def reduction := stage (view encode word) draws

def withDisclosure (decode : (Position → Option F) → Option Column) :=
  protocol (view encode word) decode (j := 67)
    (fun x h => .query (.positions x h) .done) draws

/-- The received tuple at each position is fixed before the experiment.
The scalar list and determination bounds imply the joint list cap.
The decoder must correct arbitrary puncturings at the stated distance. -/
def Knowledge : Prop :=
  ∀ (encode : Column →ₗ[F] (Position → F)) (word : Position → Option (Cube 4 F))
    (decode : (Position → Option F) → Option Column) (d : ℕ),
    (∀ y : Position → F, (Finset.univ.filter (fun x : Column =>
      17407 < (Finset.univ.filter (fun i => encode x i = y i)).card)).card ≤ 2^413) →
    (∀ S : Finset Position, 17407 < S.card → ∀ x y,
      (∀ i ∈ S, encode x i = encode y i) → x = y) →
    Corrects (s := four) (view encode word) decode d → d ≤ 17408 →
    KnowledgeSound (view encode word).valid (withDisclosure encode word decode).verify
      (fun l x m => (withDisclosure encode word decode).extract l x m ())
      (fun l => (l.length : ℝ) / 2^128)

example : Nat.card F = 2 ^ 128 := GaloisField.card _ _ (by decide)

example : Rounds F four 4 =
    (Message F four 3 × Message F four 2 × Message F four 1 × Message F four 0 × Unit) := rfl

example : ([3,2,1,0].map four.fresh, four.anchors, 2 ^ (four.workBits+7)) =
    ([3,3,3,5], 10, 65536) := rfl

example (t : Table F 14 4) :
    Preserves (reduction encode word) (fun x h => (view encode word).valid x h ∧ h = t)
      (invariant (view encode word) t) :=
  stage_honest _ draws t

end DriftLab.Folding.Four
