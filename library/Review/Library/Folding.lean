module

public import library.Review.Library.Binary

@[expose] public section
/-! A public folding state keeps the original anchors, the current sum
and a fresh set of evaluations. Only the fresh set enters the next batch. -/
noncomputable section
namespace DriftLab.Folding
open Binary
open scoped Classical

structure Shape where
  m : ℕ
  depth : ℕ
  anchors : ℕ
  fresh : ℕ → ℕ  -- indexed by folds remaining AFTER this fold
  workBits : ℕ

abbrev Nonce (s : Shape) := Fin (2 ^ (s.workBits + 7))

/-- At exit there are no mixing coefficients. -/
def Weights (F : Type) : ℕ → ℕ → Type
  | 0, _ => Unit
  | _+1, k => Fin k → F

/-- Entry data stay available to the analysis and the exit extractor. -/
structure State (F : Type) (s : Shape) (n : ℕ) where
  input : Binary.Sum F s.m s.depth
  pins : Fin s.anchors → Evaluation F s.m s.depth
  path : Path F s.depth n
  ordinary : Binary.Sum F s.m n
  anchorValues : Fin s.anchors → F
  count : ℕ
  fresh : Fin count → Evaluation F s.m n
  weights : Weights F n count
  ok : Prop

variable {F : Type} [Field F] {s : Shape} {n : ℕ}

/-- Only the values evolve. Every point is the suffix of its entry point. -/
def State.anchors (x : State F s n) (i : Fin s.anchors) : Evaluation F s.m n :=
  ⟨x.path.project (x.pins i).point, x.anchorValues i⟩

/-- This is the only batch. It can be formed only when another fold remains. -/
def State.ready (x : State F s (n+1)) := x.ordinary.batch x.fresh x.weights

def State.exact (x : State F s n) (h : Table F s.m n) :=
  x.ok ∧ x.ordinary.holds h ∧ (∀ i, (x.anchors i).holds h) ∧ ∀ i, (x.fresh i).holds h

/-- Bind the cubic and all slopes, then the fresh endpoints, then try a nonce. -/
abbrev Packet (F : Type) (s : Shape) := Binary.Sum.Cubic F × (Fin s.anchors → F)
abbrev Points (F : Type) (s : Shape) (n : ℕ) := Fin (s.fresh n) → Point F s.m n
abbrev Reply (F : Type) (s : Shape) (n : ℕ) := Fin (s.fresh n) → F × F
abbrev Coins (F : Type) (s : Shape) (n : ℕ) :=
  Fin (2 ^ s.workBits) × F × Weights F n (s.fresh n)

def Weights.empty (F : Type) : (n : ℕ) → Weights F n 0
  | 0 => ()
  | _+1 => Fin.elim0

def start (input : Binary.Sum F s.m s.depth) (p : Fin s.anchors → Point F s.m s.depth)
    (y : Fin s.anchors → F) : State F s s.depth :=
  let a := fun i => Evaluation.mk (p i) (y i)
  ⟨input, a, .start, input, y, 0, Fin.elim0, .empty F _, True⟩

/-- One r, three separate updates. The weights travel with the fresh vector. -/
def advance (x : State F s (n+1)) (a : Packet F s) (p : Points F s n)
    (e : Reply F s n) (coins : Coins F s n) : State F s n :=
  let (tag,r,w) := coins
  { input := x.input, pins := x.pins, path := x.path.push r, ok := x.ok ∧ tag.val = 0
    ordinary := x.ready.advance a.1 r
    anchorValues := fun i => ((x.anchors i).advance (a.2 i) r).value
    count := s.fresh n, weights := w
    fresh := fun j => ⟨p j, (1-r) * (e j).1 + r * (e j).2⟩ }

end DriftLab.Folding
