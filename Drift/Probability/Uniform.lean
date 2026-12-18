module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Drift
variable {C : Type}

open scoped BigOperators

/-- The challenge alone has this law. It may share bits with other outputs. -/
def Uniform {A : Type} [Fintype A] [Fintype C] (decode : A → C) : Prop :=
  ∀ f : C → ℝ, (𝔼 a, f (decode a)) = 𝔼 c, f c

namespace Uniform
variable {A B : Type} [Fintype A] [Fintype B]

theorem equiv (e : A ≃ B) : Uniform e := by
  intro f
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Finset.card_univ, Finset.card_univ, Fintype.card_congr e]
  exact congrArg (· / (Fintype.card B : ℝ)) (Fintype.sum_equiv e _ _ fun _ => rfl)

theorem fst [Nonempty B] : Uniform (Prod.fst : A × B → A) := by
  intro f
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.sum_prod_type]
  change (∑ x : A, ∑ _ : B, f x) / _ = _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Fintype.card_prod, Nat.cast_mul]
  rw [mul_comm, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem comp [Fintype C] {f : A → B} {g : B → C} (v : Uniform g) (u : Uniform f) :
    Uniform (g ∘ f) := fun w => (u (w ∘ g)).trans (v w)

theorem snd [Nonempty A] : Uniform (Prod.snd : A × B → B) :=
  fst.comp (equiv (Equiv.prodComm A B))

end Uniform
end Drift
