module

public import examples.Sumcheck
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
/-! Reduce 64 zero claims to ordinary sumcheck. Each lane has three private
Boolean-cube tables. The prover sends 63 field elements, then receives one
uniform point outside the lanes. All lanes use the same public weights. -/
noncomputable section
namespace DriftLab.LaneSkip
open Binary Polynomial
open scoped Classical

abbrev Nodes (F : Type) := (Fin 64 ⊕ Fin 63) ↪ F
abbrev Message (F : Type) := Fin 63 → F
abbrev Input (H F : Type) (b : ℕ) := H × (Fin b → F)
abbrev Request (H F : Type) (b : ℕ) := Input H F b × Message F
abbrev Query (H F : Type) [Field F] (b : ℕ) := Sumcheck.Query (H × F) F b (Request H F b)

structure Source (H W F : Type) (b : ℕ) where
  fixed : H → W
  lanes : H → W → Fin 64 → Sumcheck.Tables F b

variable {H W F : Type} [Field F] {b : ℕ} (nodes : Nodes F) (src : Source H W F b)

def statement (x : Input H F b) (w : W) :=
  w = src.fixed x.1 ∧ ∀ i, (src.lanes x.1 w i).sum x.2 = 0

def lane : Fin 64 ↪ F := ⟨fun i => nodes (.inl i), fun _ _ h => Sum.inl.inj (nodes.injective h)⟩

def extend (v : Fin 64 → F) : F[X] := Lagrange.interpolate Finset.univ (lane nodes) v

/-- Interpolate zero on all lanes and the submitted values on the other nodes. -/
def proposed (m : Message F) : F[X] :=
  Lagrange.interpolate Finset.univ nodes (Sum.elim (fun _ => 0) m)

def polys (x : Input H F b) (w : W) : Sumcheck.Tables F[X] b :=
  let t := src.lanes x.1 w
  ⟨fun j => extend nodes (fun i => (t i).a j),
   fun j => extend nodes (fun i => (t i).b j),
   fun j => extend nodes (fun i => (t i).c j)⟩

def actual (x : Input H F b) (w : W) : F[X] :=
  let t := polys nodes src x w
  ∑ j, C (basis x.2 j) * (t.a j * t.b j + t.c j)

def comparison : BoundIdentity.Test (Request H F b) W F where
  fixed k := src.fixed k.1.1
  proposed k := proposed nodes k.2
  actual k := actual nodes src k.1

def evaluate (t : Fin 64 → Sumcheck.Tables F b) (z : F) : Sumcheck.Tables F b :=
  let evalLane := fun v => (extend nodes v).eval z
  ⟨fun j => evalLane (fun i => (t i).a j),
   fun j => evalLane (fun i => (t i).b j),
   fun j => evalLane (fun i => (t i).c j)⟩

/-- The new handle records the old handle and the public skip point.
All evaluations are on the original witness. -/
def atPoint : Sumcheck.Source (H × F) W F b where
  fixed h := src.fixed h.1
  tables h w := evaluate nodes (src.lanes h.1 w) h.2

def advance (k : Request H F b) (z : F) : Sumcheck.Statement (H × F) F b :=
  ⟨(k.1.1,z),k.1.2,(proposed nodes k.2).eval z⟩

def allowed (_ : Request H F b) : Set F := {z | ∀ i, z ≠ lane nodes i}

instance offLane (k : Request H F b) : Nonempty ↥(allowed nodes k) :=
  ⟨nodes (.inr 0),fun _ h => by cases nodes.injective h⟩

abbrev Replies (k : Request H F b) := ↥(allowed nodes k)
abbrev Answer := Sumcheck.Answer (H := H × F) (F := F) (b := b) (Replies (H := H) (b := b) nodes)

def point : (q : Query H F b) → Answer nodes q → F
  | .prior _, z => z.val
  | .step .., _ => 0

def key : Request H F b ↪ Query H F b := ⟨.prior, fun _ _ h => by cases h; rfl⟩

def send : Reduction (O := Answer (H := H) (b := b) nodes) (.input (statement src) W)
    (.input (comparison nodes src).before W) (Message F) where
  reduce x m := .done (x,m)
  prove x w := .done ((fun i => (actual nodes src x w).eval (nodes (.inr i))),w)
  extract _ _ _ := some

def skip : Reduction (O := Answer (H := H) (b := b) nodes) (.input (statement src) W)
    (.input (Sumcheck.statement (atPoint nodes src)) W) (Message F) :=
  ((send nodes src).compose (BoundIdentity.test (comparison nodes src) key
    (point nodes))).repack (Equiv.prodUnique _ _)
    fun ⟨k,z⟩ => advance nodes k z.val

def protocol := (skip nodes src).compose (Sumcheck.plain (atPoint nodes src) (Replies nodes))

variable [Fintype F]

def skipRate (q : Query H F b) : ℝ :=
  match q with
  | .prior _ => 126 / Fintype.card (Answer nodes q)
  | .step .. => 0

def rate (q : Query H F b) := skipRate nodes q + Sumcheck.rate (Replies nodes) b q

def Security : Prop :=
  ∀ (H W F : Type) [Field F] [Fintype F] (b : ℕ) (nodes : Nodes F) (src : Source H W F b),
    Sound (protocol nodes src) (Log.weightedCount (rate nodes))

/-- The skip and the rounds together preserve knowledge through any sound
consumer of the final three-table evaluation. -/
def Knowledge : Prop :=
  ∀ (H W F : Type) [Field F] [Fintype F] (b : ℕ) (nodes : Nodes F) (src : Source H W F b)
    (Y V M : Type) (accept : Y → Prop)
    (tail : Reduction (Sumcheck.boundary (atPoint nodes src) (Answer (H := H) (b := b) nodes) 0)
      (.output accept V) M) (cost : Log (Answer (H := H) (b := b) nodes) → ℝ),
    Sound tail cost →
    KnowledgeSound (statement src) ((protocol nodes src).compose tail).verify
      (fun l x m => ((protocol nodes src).compose tail).extract l x m ())
      (fun l => Log.weightedCount (rate nodes) l + cost l)

end DriftLab.LaneSkip
