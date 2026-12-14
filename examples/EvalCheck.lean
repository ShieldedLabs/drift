module

public import examples.Identity
public import library.Interpolation
public import library.Transcript
public import Mathlib.Logic.Equiv.Prod

@[expose] public section
noncomputable section
namespace DriftLab.EvalCheck
open Interpolation
open scoped Classical

/-- The claim is t = value p cs axes, subject to all earlier checks. -/
structure State (F : Type) [Field F] (d : ℕ) where
  p : Poly F d
  axes : List (Axis F d)
  t : F
  cs : List F := []
  ok : Prop := True

variable {F : Type} [Field F] {d : ℕ} {Q D : Type} {O : Q → Type}

def valid (s : State F d) := s.ok ∧ s.t = value s.p s.cs s.axes

abbrev boundary (D : Type) (F : Type) [Field F] (d : ℕ) : Boundary O :=
  .output fun x : D × State F d => valid x.2

/-- The prover claims that r + (X^|μ| − 1) q is the current slice. -/
def claim (s : State F d) (m : DivRem F) : Identity.Claim F d :=
  match s.axes with
  | a :: rest =>
    { p := m.poly a
      q := (slice s.p s.cs rest).val
      checks := s.ok ∧ m.fits a ∧ s.t = m.r.eval a.B
      degree := fun h => ⟨m.degree a h.2.1, Polynomial.mem_degreeLT.mp (slice _ _ _).property⟩ }
  | [] => ⟨0,0,False,False.elim⟩

def send : Reduction (O := O) (boundary D F d)
    (Identity.boundary fun ((_,s,m) : D × State F d × DivRem F) => claim s m) (DivRem F) where
  reduce := fun (u,s) m => .done (u,s,m)
  prove := fun (_,s) _ =>
    match s.axes with
    | a :: rest => .done (divide a (slice s.p s.cs rest).val, ())
    | [] => .done (⟨0,0⟩, ())
  extract _ _ _ _ := some ()

/-- The equality at c is the next EvalCheck claim, with one fewer axis. -/
def State.next (s : State F d) (m : DivRem F) (c : F) : State F d :=
  match s.axes with
  | a :: rest => ⟨s.p, rest, (m.poly a).eval c, s.cs ++ [c], (claim s m).checks⟩
  | [] => { s with ok := False }

variable [DecidableEq Q] (point : D → DivRem F → Algo O (D × F))

/-- Compose with Identity. Its message is Unit, so only the division pair is sent. -/
def round : Reduction (O := O) (boundary D F d) (boundary D F d) (DivRem F) :=
  (send.compose (Identity.test _ fun (u,_,m) => point u m)).repack
    (Equiv.prodUnique _ _) fun (v,(_,s,m),c) => (v,s.next m c)

def evalCheck (n : ℕ) := (round (d := d) point).iterate n

/-- Start from the public statement and run one round per axis. -/
def protocol {I : Type} (axes : List (Axis F d)) (statement : I → Poly F d × F)
    (start : I → Algo O D) :=
  (evalCheck (d := d) point axes.length).initialize
    (fun i => { p := (statement i).1, axes, t := (statement i).2 }) start

def Security : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (d : ℕ) (axes : List (Axis F d)),
    KnowledgeSound (fun ((p,t) : Poly F d × F) _ => t = value p [] axes)
      (protocol Transcript.point axes id (fun (p,t) => .done (.start (p,axes,t)))).verify
      (fun _ _ _ => some ())
      (fun l => l.length * (((d - 1 : ℕ) : ℝ) / Fintype.card F))

end DriftLab.EvalCheck
