module

public import Drift.Core.Reduction

@[expose] public section
namespace Drift

variable {Q : Type} {O : Q → Type} [DecidableEq Q] {M N : Type}
  {A B C : Boundary O}

/-- The honest message and its public replay preserve an invariant on both states. -/
def Preserves (r : Reduction A B M) (P : A.Public → A.Private → Prop)
    (S : B.Public → B.Private → Prop) :=
  ∀ (l : Log O) x t m u, P x t → (r.prove x t).replay l = some (m,u) →
    ∃ y, (r.reduce x m).replay l = some y ∧ S y u

end Drift
