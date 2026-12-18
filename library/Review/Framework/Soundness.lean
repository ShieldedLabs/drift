module

public import library.Review.Framework.Reduction

@[expose] public section
namespace DriftLab
open scoped BigOperators Classical

variable {Q : Type} {O : Q → Type}
variable {M : Type} {A B : Boundary O}
variable [DecidableEq Q]
variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]

/-- The adversary chooses the input and proof. Public replay uses the same oracle table. -/
def Reduction.run (R : Reduction A B M) (adv : Algo O (A.Public × M)) :
    Algo O (A.Public × M × B.Public) :=
  adv.bind fun (x,m) => (R.reduce x m).bind fun y => .done (x,m,y)

/-- Expected change in potential. Both boundaries see the same final log.
    The downstream witness can be chosen after seeing the result. -/
noncomputable def Reduction.drift (R : Reduction A B M)
    (adv : Algo O (A.Public × M))
    (choose : Log O → A.Public → M → B.Public → Option B.Witness) : ℝ :=
  (R.run adv).expect [] fun l (x,m,y) =>
    let b := choose l x m y
    let a := b.bind (R.extract l x m)
    B.potential l y b - A.potential l x a

/-- Bound the drift for every adversary and every downstream witness rule.
    The right side can use any real expression on the final log. -/
def Sound (R : Reduction A B M) (f : Log O → ℝ) : Prop :=
  ∀ adv choose, R.drift adv choose ≤ (R.run adv).expect [] (fun l _ => f l)

end DriftLab
