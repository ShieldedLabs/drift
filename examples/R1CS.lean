module

public import examples.LaneSkip

@[expose] public section
/-! Binary R1CS with 64 lanes and a possibly smaller copy domain.
The public handle includes the public input. Only the relations interpret
the handle as fixing a particular unpacked bit witness. -/
noncomputable section
namespace DriftLab.R1CS
open Binary
open scoped Classical

/-- p copy coordinates and t further packet coordinates. A list is a parity
of witness bits. Repeated occurrences cancel. -/
structure Instance (H : Type) (n p t : ℕ) where
  lastPublic : Fin n
  publicBits : H → Bits n
  a : Fin 64 → Cube (p+t) (List (Fin n))
  b : Fin 64 → Cube (p+t) (List (Fin n))
  c : Fin 64 → Cube (p+t) (List (Fin n))
  copy : Fin 64 → Cube p (List (Fin n))

variable {H F : Type} [Field F] {n p t : ℕ} (I : Instance H n p t)
  (fixed : H → Bits n) (nodes : LaneSkip.Nodes F)

def parity (w : Bits n) (l : List (Fin n)) := l.foldr (fun j b => w j ^^ b) false

def bit (v : Bool) : F := if v then 1 else 0

def publicHolds (h : H) (w : Bits n) :=
  w ⟨0,lt_of_le_of_lt (Nat.zero_le _) I.lastPublic.isLt⟩ = true ∧
  ∀ j ≤ I.lastPublic, w j = I.publicBits h j

def bound (h : H) (w : Bits n) := w = fixed h ∧ publicHolds I h w

def statement (h : H) (w : Bits n) :=
  bound I fixed h w ∧
  (∀ i j, (parity w (I.a i j) && parity w (I.b i j)) = parity w (I.c i j)) ∧
  (∀ i j, parity w (I.copy i j) = false)

abbrev Input (H F : Type) (b : ℕ) := LaneSkip.Input H F b
abbrev Terminal (H F : Type) [Field F] (b : ℕ) :=
  Sumcheck.State (Input H F b × F) F b 0

def lanes (w : Bits n) (i : Fin 64) : Sumcheck.Tables F (p+t) :=
  ⟨fun j => bit (parity w (I.a i j)),
    fun j => bit (parity w (I.b i j)), fun j => bit (parity w (I.c i j))⟩

def gates : LaneSkip.Source H (Bits n) F (p+t) where
  fixed := fixed
  lanes _ := lanes I

/-- Copy constraints use the first p coordinates of the very same draw. -/
def copies (y : Fin (p+t) → F) (w : Bits n) (i : Fin 64) : F :=
  ∑ j, basis ((Fin.appendEquiv p t).symm y).1 j * bit (parity w (I.copy i j))

def weighted (x : Input H F (p+t)) (w : Bits n) :=
  bound I fixed x.1 w ∧
  (∀ i, ((gates I fixed).lanes x.1 w i).sum x.2 = 0) ∧
  (∀ i, copies I x.2 w i = 0)

def copyValue (x : Input H F (p+t)) (z : F) (w : Bits n) :=
  (LaneSkip.extend nodes (copies I x.2 w)).eval z

def source : Sumcheck.Source (Input H F (p+t) × F) (Bits n) F (p+t) where
  fixed h := fixed h.1.1
  tables h := (LaneSkip.atPoint nodes (gates I fixed)).tables (h.1.1,h.2)
  keep h w := publicHolds I h.1.1 w ∧ copyValue I nodes h.1 h.2 w = 0

def advance (k : LaneSkip.Request H F (p+t)) (z : F) :
    Sumcheck.Statement (Input H F (p+t) × F) F (p+t) :=
  ⟨(k.1,z),k.1.2,(LaneSkip.advance nodes k z).target⟩

structure Functional (H F : Type) (n : ℕ) where
  handle : H
  coeff : Fin n → F
  value : F

def linear (d : Functional H F n) (w : Bits n) :=
  bound I fixed d.handle w ∧ (∑ j, d.coeff j * bit (w j)) = d.value

abbrev Mix (F : Type) := Fin 3 → F

def values (x : Terminal H F (p+t)) (w : Bits n) :=
  (LaneSkip.evaluate nodes (lanes I w) x.handle.2).atPath x.path

def lhs (x : Terminal H F (p+t)) (r : Mix F) (w : Bits n) :=
  let v := values I nodes x w
  v.a default + r 0 * v.b default + r 1 * (x.scale * v.c default) +
    r 2 * copyValue I nodes x.handle.1 x.handle.2 w

def rhs {b : ℕ} (x : Terminal H F b) (m : F × F) (r : Mix F) :=
  m.1 + r 0 * m.2 + r 1 * (x.target + x.scale * (m.1 * m.2))

def unitBit (j : Fin n) : Bits n := fun k => decide (k = j)

/-- Transpose the public forms by evaluating on each unit vector. -/
def transpose (x : Terminal H F (p+t)) (m : F × F) (r : Mix F) : Functional H F n :=
  ⟨x.handle.1.1, fun j => lhs I nodes x r (unitBit j), rhs x m r⟩

/-- Reserve a separate family of keys for a continuation sharing this log. -/
inductive Extra (H F D : Type) [Field F] (b : ℕ) where
  | later (q : D)
  | packet (h : H)
  | skip (k : LaneSkip.Request H F b)
  | mix (x : Terminal H F b) (m : F × F)

abbrev Query (H F D : Type) [Field F] (b : ℕ) := Sumcheck.Query (Input H F b × F) F b (Extra H F D b)

variable {b : ℕ} {D : Type} (later : D → Type)

def Replies : Extra H F D b → Type
  | .later q => later q
  | .packet _ => Fin b → F
  | .skip k => LaneSkip.Replies nodes k
  | .mix .. => Mix F

instance [∀ q, Nonempty (later q)] (e : Extra H F D b) : Nonempty (Replies nodes later e) := by
  cases e with
  | later q => exact inferInstanceAs (Nonempty (later q))
  | packet => exact ⟨fun _ => 0⟩
  | skip k => exact LaneSkip.offLane nodes k
  | mix => exact ⟨fun _ => 0⟩

instance [Fintype F] [∀ q, Fintype (later q)] (e : Extra H F D b) : Fintype (Replies nodes later e) := by
  cases e with
  | later q => exact inferInstanceAs (Fintype (later q))
  | packet => exact inferInstanceAs (Fintype (Fin b → F))
  | skip k => exact inferInstanceAs (Fintype (LaneSkip.Replies nodes k))
  | mix => exact inferInstanceAs (Fintype (Mix F))

abbrev Answer (q : Query H F D b) := Sumcheck.Answer (Replies nodes later) q

def packet : Reduction (O := Answer (H := H) (b := p+t) nodes later)
    (.input (statement I fixed) (Bits n)) (.input (weighted (F := F) I fixed) (Bits n)) Unit where
  reduce h _ := .query (.prior (.packet h)) fun y => .done (h,y)
  prove _ w := .done ((),w)
  extract _ _ _ := some

def skip : Reduction (O := Answer (H := H) (b := p+t) nodes later)
    (.input (weighted (F := F) I fixed) (Bits n)) (.input (Sumcheck.statement (source I fixed nodes))
      (Bits n)) (LaneSkip.Message F) where
  reduce x m := .query (.prior (.skip (x,m))) fun z => .done (advance nodes (x,m) z.val)
  prove x w := .done ((fun i => (LaneSkip.actual nodes (gates I fixed) x w).eval
    (nodes (.inr i))),w)
  extract _ _ _ := some

def batch : Reduction (Sumcheck.boundary (source I fixed nodes)
    (Answer (H := H) (b := p+t) nodes later) 0) (.input (linear (F := F) I fixed) (Bits n)) (F × F) where
  reduce x m := .query (.prior (.mix x m)) fun r => .done (transpose I nodes x m r)
  prove x w := let v := values I nodes x w
               .done ((v.a default,v.b default),w)
  extract _ _ _ := some

def protocol := ((packet I fixed nodes later).compose (skip I fixed nodes later)).compose
  ((Sumcheck.plain (source I fixed nodes) (Replies nodes later)).compose (batch I fixed nodes later))

variable [Fintype F] [∀ q, Fintype (later q)]

def packetRate : Query H F D b → ℝ
  | .prior (.packet _) => (b : ℝ) / Fintype.card F
  | _ => 0

def skipRate : Query H F D b → ℝ
  | .prior (.skip k) => 126 / Fintype.card (LaneSkip.Replies nodes k)
  | _ => 0

def mixRate : Query H F D b → ℝ
  | .prior (.mix ..) => 1 / Fintype.card F
  | _ => 0

def rate (q : Query H F D b) :=
  (packetRate q + skipRate nodes q) + (Sumcheck.rate (Replies nodes later) b q + mixRate q)

def Security : Prop :=
  ∀ (H F : Type) [Field F] [Fintype F] [CharP F 2] (n p t : ℕ)
    (I : Instance H n p t) (fixed : H → Bits n) (nodes : LaneSkip.Nodes F)
    (D : Type) (later : D → Type) [∀ q, Fintype (later q)] [∀ q, Nonempty (later q)],
    Sound (protocol I fixed nodes later) (Log.weightedCount (rate nodes later))

def Knowledge : Prop :=
  ∀ (H F : Type) [Field F] [Fintype F] [CharP F 2] (n p t : ℕ)
    (I : Instance H n p t) (fixed : H → Bits n) (nodes : LaneSkip.Nodes F)
    (D : Type) (later : D → Type) [∀ q, Fintype (later q)] [∀ q, Nonempty (later q)]
    (Y V M : Type) (accept : Y → Prop)
    (tail : Reduction (O := Answer (H := H) (b := p+t) nodes later)
      (.input (linear (F := F) I fixed) (Bits n)) (.output accept V) M)
    (cost : Log (Answer (H := H) (b := p+t) nodes later) → ℝ),
    Sound tail cost →
    KnowledgeSound (statement I fixed) ((protocol I fixed nodes later).compose tail).verify
      (fun l h m => ((protocol I fixed nodes later).compose tail).extract l h m ())
      (fun l => Log.weightedCount (rate nodes later) l + cost l)

end DriftLab.R1CS
