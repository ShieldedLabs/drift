module

public import library.Review.Framework.Soundness

@[expose] public section
namespace DriftLab
open scoped BigOperators Classical

variable {Q : Type} {O : Q → Type} {X : Type}
variable [DecidableEq Q] [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]

/-- The adversary and verifier share one log. A fixed extractor sees that log,
    the statement and the submitted proof. Failure means acceptance without a valid extracted witness. -/
def KnowledgeSound {M W : Type} (rel : X → W → Prop) (verify : X → M → Algo O Prop)
    (extract : Log O → X → M → Option W) (bound : Log O → ℝ) : Prop :=
  ∀ adv : Algo O (X × M),
    let run := adv.bind fun (x,m) => (verify x m).bind fun ok => .done (x,m,ok)
    run.prob (fun l (x,m,ok) => ok ∧ ¬ ∃ w, extract l x m = some w ∧ rel x w) ≤
      run.expect [] (fun l _ => bound l)

end DriftLab
