module

public import Drift.Core.Knowledge
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Field.Defs

@[expose] public section
/-! Identity testing. A single oracle point reduces p = q to p(c) = q(c). -/
noncomputable section
namespace Drift.Identity
open Polynomial
open scoped Classical

/-- The prover may have pending checks. Both degrees must be below d whenever they hold. -/
structure Claim (F : Type) [Field F] (d : ℕ) where
  p : F[X]
  q : F[X]
  checks : Prop := True
  degree : checks → p.degree < (d : WithBot ℕ) ∧ q.degree < (d : WithBot ℕ)

variable {F : Type} [Field F] {d : ℕ} {Q K D : Type} {O : Q → Type}

def Claim.valid (x : Claim F d) := x.checks ∧ x.p = x.q
def Claim.agrees (x : Claim F d) (c : F) := x.checks ∧ x.p.eval c = x.q.eval c

/-- The parent keeps its state and identifies the two polynomials to compare. -/
abbrev boundary (claim : K → Claim F d) : Boundary O :=
  .output fun x => (claim x).valid

def test (claim : K → Claim F d) (point : K → Algo O (D × F)) :
    Reduction (O := O) (boundary claim)
      (.output fun ((_,x,c) : D × K × F) => (claim x).agrees c) Unit where
  reduce x _ := (point x).bind fun (u,c) => .done (u,x,c)
  prove _ _ := .done ((),())
  extract _ _ _ _ := some ()

abbrev Points (F : Type) [Field F] (d : ℕ) (_ : Claim F d) := F

/-- In standalone use, the key is the entire claim. -/
def standalone (F : Type) [Field F] (d : ℕ) :=
  test (O := Points F d) id (fun x => .query x fun c => .done ((),c))

/-- An adversary may choose the identity after making arbitrary queries. -/
def Security : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (d : ℕ),
    KnowledgeSound (fun (x : Claim F d) _ => x.p = x.q) (standalone F d).verify
      (fun _ _ _ => some ())
      (fun l => l.length * (((d - 1 : ℕ) : ℝ) / Fintype.card F))

end Drift.Identity
