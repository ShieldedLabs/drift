module

public import examples.BoundIdentity
public import library.Agreement
public import library.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
/-! Equality-weighted quadratic sumcheck. The public input is a handle, a point
and a claimed sum. The handle fixes the private tables before any challenges.
The last boundary is a claim about those same tables at the challenge point. -/
noncomputable section
namespace DriftLab.Sumcheck
open Binary Polynomial
open scoped Classical

structure Tables (F : Type) (n : ℕ) where
  a : Cube n F
  b : Cube n F
  c : Cube n F

/-- A fixed interpretation for the experiment. A caller can derive all three
tables from a single original witness, including at a public skip point. -/
structure Source (H W F : Type) (b : ℕ) where
  fixed : H → W
  tables : H → W → Tables F b
  /-- An unchanged condition, e.g. the copy check at the skip point. -/
  keep : H → W → Prop := fun _ _ => True

variable {H W F E : Type} [Field F] {b n : ℕ}

def Tables.atPath (t : Tables F b) (p : Path F b n) : Tables F n :=
  ⟨p.apply t.a,p.apply t.b,p.apply t.c⟩

def Tables.sum (t : Tables F n) (y : Fin n → F) :=
  ∑ i, basis y i * (t.a i * t.b i + t.c i)

def eqWeight (y r : F) := (1-y)*(1-r) + y*r

structure State (H F : Type) [Field F] (b n : ℕ) where
  handle : H
  path : Path F b n
  y : Fin n → F
  scale : F
  target : F
  nonzero : scale ≠ 0

def start (h : H) (y : Fin b → F) (s : F) : State H F b b := ⟨h,.start,y,1,s,one_ne_zero⟩

variable (src : Source H W F b)

def holds (x : State H F b n) (w : W) :=
  (w = src.fixed x.handle ∧ src.keep x.handle w) ∧
  x.target = x.scale * ((src.tables x.handle w).atPath x.path).sum x.y

abbrev boundary (O : E → Type) (n : ℕ) : Boundary O :=
  .input (holds (n := n) src) W

/-- Send only the linear and quadratic coefficients. Recover the constant
from (1-y)g(0) + yg(1) = target. In characteristic two subtraction is addition. -/
abbrev Message (F : Type) := F × F
abbrev Request (H F : Type) [Field F] (b n : ℕ) := State H F b (n+1) × Message F

def proposed (x : State H F b (n+1)) (m : Message F) : F[X] :=
  C (x.target - x.y 0 * (m.1 + m.2)) + C m.1 * X + C m.2 * X^2

def line (t : Cube (n+1) F) (i : Bits n) : F[X] :=
  C (side false t i) + C (side true t i - side false t i) * X

def actual (x : State H F b (n+1)) (w : W) : F[X] :=
  let t := (src.tables x.handle w).atPath x.path
  C x.scale * ∑ i, C (basis (Fin.tail x.y) i) *
    (line t.a i * line t.b i + line t.c i)

def comparison (n : ℕ) : BoundIdentity.Test (Request H F b n) W F where
  fixed k := src.fixed k.1.handle
  proposed k := proposed k.1 k.2
  actual k := actual src k.1
  keep k := src.keep k.1.handle

def advance (k : Request H F b n) (r : {r : F // eqWeight (k.1.y 0) r ≠ 0}) :
    State H F b n :=
  let x := k.1
  let e := eqWeight (x.y 0) r.val
  ⟨x.handle,x.path.push r.val,Fin.tail x.y,x.scale * e,e * (proposed x k.2).eval r.val,
    mul_ne_zero x.nonzero r.property⟩

/-- Distinct round numbers have disjoint keys. E reserves a separate family
of queries for a preceding reduction. Use Empty for ordinary sumcheck. -/
inductive Query (H F : Type) [Field F] (b : ℕ) (E : Type) where
  | prior (e : E)
  | step (n : ℕ) (k : Request H F b n)

def key (E : Type) (n : ℕ) : Request H F b n ↪ Query H F b E :=
  ⟨.step n, fun _ _ h => by cases h; rfl⟩

variable (replies : E → Type)

def Answer : Query H F b E → Type
  | .prior e => replies e
  | .step _ k => {r : F // eqWeight (k.1.y 0) r ≠ 0}

def point : (q : Query H F b E) → Answer replies q → F
  | .prior _, _ => 0
  | .step _ _, r => r.val

def send (n : ℕ) : Reduction (boundary src (Answer (H := H) (F := F) (b := b) replies) (n+1))
    (.input (comparison src n).before W) (Message F) where
  reduce x m := .done (x,m)
  prove x w :=
    let g := actual src x w
    .done ((g.coeff 1,g.coeff 2),w)
  extract _ _ _ := some

def round (n : ℕ) : Reduction (boundary src (Answer (H := H) (F := F) (b := b) replies) (n+1))
    (boundary src _ n) (Message F) :=
  ((send src replies n).compose (BoundIdentity.test (comparison src n) (key E n) (point replies))).repack
    (Equiv.prodUnique _ _) fun ⟨k,r⟩ => advance k r

def rounds : (n : ℕ) → Reduction (boundary src (Answer (H := H) (F := F) (b := b) replies) n)
    (boundary src _ 0) (Messages (Message F) n)
  | 0 => .id _
  | n+1 => (round src replies n).compose (rounds n)

variable [Fintype F] [∀ e, Fintype (replies e)]

instance answerFinite (q : Query H F b E) : Fintype (Answer replies q) := by
  cases q with
  | prior e => exact inferInstanceAs (Fintype (replies e))
  | step n k => exact inferInstanceAs (Fintype {r : F // eqWeight (k.1.y 0) r ≠ 0})

/-- Charge each distinct step key once. The denominator counts exactly the
allowed replies. A prior query is paid for by its own reduction. -/
def rate (n : ℕ) (q : Query H F b E) : ℝ :=
  match q with
  | .prior _ => 0
  | .step j _ => if j < n then 2 / Fintype.card (Answer replies q) else 0

instance answerNonempty [∀ e, Nonempty (replies e)] (q : Query H F b E) :
    Nonempty (Answer replies q) := by
  cases q with
  | prior e => exact inferInstanceAs (Nonempty (replies e))
  | step n k =>
    by_cases h : k.1.y 0 = 0
    · exact ⟨0, by simp [eqWeight,h]⟩
    · exact ⟨1, by simp [eqWeight,h]⟩

/-- Plain sumcheck starts with the whole cube. No initial challenges. -/
structure Statement (H F : Type) (b : ℕ) where
  handle : H
  y : Fin b → F
  target : F

def statement (x : Statement H F b) (w : W) :=
  (w = src.fixed x.handle ∧ src.keep x.handle w) ∧ x.target = (src.tables x.handle w).sum x.y

def init : Reduction (O := Answer (H := H) (F := F) (b := b) replies) (.input (statement src) W)
    (boundary src _ b) Unit where
  reduce x _ := .done (start x.handle x.y x.target)
  prove _ w := .done ((),w)
  extract _ _ _ := some

def plain := (init src replies).compose (rounds src replies b)

def noPrior : Empty → Type := Empty.elim

instance noPriorFinite (e : Empty) : Fintype (noPrior e) := e.elim

instance noPriorNonempty (e : Empty) : Nonempty (noPrior e) := e.elim

def Security : Prop :=
  ∀ (H W F : Type) [Field F] [Fintype F] (b : ℕ) (src : Source H W F b),
    Sound (plain src noPrior) (Log.weightedCount (rate (F := F) noPrior b))

/-- Any sound continuation consuming the terminal evaluation gives a proof
of knowledge for the original statement. Its cost is added on the same log. -/
def Knowledge : Prop :=
  ∀ (H W F : Type) [Field F] [Fintype F] (b : ℕ) (src : Source H W F b)
    (Y V M : Type) (accept : Y → Prop)
    (tail : Reduction (boundary src (Answer (H := H) (b := b) (F := F) noPrior) 0)
      (.output accept V) M) (cost : Log (Answer (H := H) (b := b) (F := F) noPrior) → ℝ),
    Sound tail cost →
    KnowledgeSound (statement src) ((plain src noPrior).compose tail).verify
      (fun l x m => ((plain src noPrior).compose tail).extract l x m ())
      (fun l => Log.weightedCount (rate (F := F) noPrior b) l + cost l)

end DriftLab.Sumcheck
