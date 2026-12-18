module

public import library.Review.Library.Folding
public import library.Core
public import library.Agreement
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
/-! One stage of binary folding. Start at `stage`, then read `round` and `advance`.
    n counts remaining folds. Each column keeps its m Boolean coordinates. -/
noncomputable section
namespace DriftLab.Folding
open Binary
open scoped Classical

def four : Shape where
  m := 14
  depth := 4
  anchors := 10
  fresh n := if n = 0 then 5 else 3
  workBits := 9

variable {F I Q : Type} [Field F] {s : Shape} {n : ℕ} {O : Q → Type}

/-- Score the equations consumed next. Disclosure checks each one individually. -/
def State.eligible : {n : ℕ} → State F s n → Table F s.m n → Prop
  | 0, x, h => x.exact h
  | _+1, x, h => x.ok ∧ x.ready.holds h ∧ ∀ i, (x.anchors i).holds h

variable [Fintype I] (v : View F I s.m s.depth)

def State.pinned (x : State F s n) (t : Table F s.m s.depth) :=
  v.valid x.input t ∧ ∀ i, (x.pins i).holds t

def State.best [Fintype F] (x : State F s n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun h =>
    if x.eligible h then v.score x.path (x.pinned v) h else 0

/-- At a boundary, successful extraction already has value one. Otherwise use
    the best eligible candidate, including when the downstream witness is absent. -/
def boundary [Fintype F] (n : ℕ) : Boundary O where
  Public := State F s n
  Private := Table F s.m n
  Witness := Table F s.m s.depth
  potential _ x w :=
    if ∃ t, w = some t ∧ v.valid x.input t then 1 else x.best v

/-- The caller supplies the ideal queries. For the probability bounds, a fresh close
    must give a uniform tag, scalar and independent weights, jointly. -/
structure Draws (F : Type) (s : Shape) (O : Q → Type) where
  entry : Binary.Sum F s.m s.depth → Algo O (Fin s.anchors → Point F s.m s.depth)
  probes : {n : ℕ} → State F s (n+1) → Packet F s → Algo O (Points F s n)
  close : {n : ℕ} → State F s (n+1) → Packet F s → Points F s n →
    Reply F s n → Nonce s → Algo O (Coins F s n)

def packet (x : State F s (n+1)) (t : Table F s.m (n+1)) : Packet F s :=
  (x.ready.message t, fun i => slope (x.anchors i) t)

def answer (p : Points F s n) (t : Table F s.m (n+1)) : Reply F s n :=
  fun i => (eval (p i) (side false t), eval (p i) (side true t))

/-- Try in order. Exhaustion returns a failing nonce whose tag the verifier checks. -/
def search (ask : Nonce s → Algo O (Coins F s n)) :
    List (Nonce s) → Algo O (Nonce s × F)
  | [] => (ask 0).bind fun c => .done (0,c.2.1)
  | i :: rest => (ask i).bind fun c =>
    if c.1.val = 0 then .done (i,c.2.1) else search ask rest

variable [Fintype F] (draw : Draws F s O)

def entry : Reduction (O := O) (.input v.valid (Table F s.m s.depth))
    (boundary (s := s) v s.depth) (Fin s.anchors → F) where
  reduce x y := (draw.entry x).bind fun p => .done (start x p y)
  prove x t := (draw.entry x).bind fun p => .done ((fun i => eval (p i) t),t)
  extract _ _ _ := some

abbrev Message (F : Type) (s : Shape) (n : ℕ) := Packet F s × Reply F s n × Nonce s

/-- One step from n+1 remaining variables to n. The current table is private.
    Extraction passes back the original table recovered by the exit consumer. -/
def round (n : ℕ) : Reduction (O := O) (boundary (s := s) v (n+1))
    (boundary (s := s) v n) (Message F s n) where
  reduce x := fun (a,e,i) =>
    (draw.probes x a).bind fun p =>
    (draw.close x a p e i).bind fun c => .done (advance x a p e c)
  prove x t :=
    let a := packet x t
    (draw.probes x a).bind fun p =>
    let e := answer p t
    (search (draw.close x a p e) (List.finRange _)).bind fun (i,r) =>
    .done ((a,e,i),fold r t)
  extract _ _ _ := some

def Rounds (F : Type) (s : Shape) : ℕ → Type
  | 0 => Unit
  | n+1 => Message F s n × Rounds F s n

variable [DecidableEq Q]

def folds : (n : ℕ) → Reduction (O := O) (boundary (s := s) v n)
    (boundary (s := s) v 0) (Rounds F s n)
  | 0 => .id _
  | n+1 => (round v draw n).compose (folds n)

/-- Entry fixes all anchor identities. Each round consumes exactly one coordinate. -/
def stage := (entry v draw).compose (folds v draw s.depth)

end DriftLab.Folding
