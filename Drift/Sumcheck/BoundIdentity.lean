module

public import Drift.Sumcheck.Identity

@[expose] public section
/-! A polynomial test on a fixed private input. Only the public state and the
message identify a challenge. The interpretation of a handle is fixed before
the oracle experiment. It appears in the relations, never in a query. -/
noncomputable section
namespace Drift.BoundIdentity
open Polynomial
open scoped Classical

variable {F K W Q : Type} [Field F] {O : Q → Type}

/-- At each public key k, compare a proposed polynomial with the one on the
original private witness. Both endpoints pass the same witness backwards. -/
structure Test (K W F : Type) [Field F] where
  fixed : K → W
  proposed : K → F[X]
  actual : K → W → F[X]
  keep : K → W → Prop := fun _ _ => True

variable (t : Test K W F)

def Test.before (k : K) (w : W) := (w = t.fixed k ∧ t.keep k w) ∧ t.proposed k = t.actual k w
def Test.after (p : K × F) (w : W) :=
  (w = t.fixed p.1 ∧ t.keep p.1 w) ∧ (t.proposed p.1).eval p.2 = (t.actual p.1 w).eval p.2

/-- The oracle can restrict its answers to an admissible subset of the field. -/
def test (key : K ↪ Q) (point : ∀ q, O q → F) :
    Reduction (O := O) (.input t.before W) (.input (fun (p : (k : K) × O (key k)) => t.after (p.1,point _ p.2)) W) Unit where
  reduce k _ := .query (key k) fun a => .done ⟨k,a⟩
  prove _ w := .done ((),w)
  extract _ _ _ := some

end Drift.BoundIdentity
