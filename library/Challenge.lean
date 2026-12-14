module

public import library.Theorems
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace DriftLab

variable {Q D X M C : Type} {O : Q → Type}

variable [DecidableEq Q]

/-- A single relation follows every branch from (seed, start). On those
    branches an invalid claim can never become valid. -/
def Safe (ask : D → M → Algo O (D × C)) (valid : X → Prop) (step : X → M → C → X)
    (l : Log O) (seed : D) (start : X) : Prop :=
  ∃ R : D → X → Prop, R seed start ∧
    ∀ d x, R d x → ∀ m d' c, (ask d m).replay l = some (d',c) →
      R d' (step x m c) ∧ (valid (step x m c) → valid x)

variable {ask : D → M → Algo O (D × C)} {valid : X → Prop} {step : X → M → C → X}
    {l : Log O} {seed : D} {start : X}

theorem Safe.advance (h : Safe ask valid step l seed start) {m : M} {d : D} {c : C}
    (call : (ask seed m).replay l = some (d,c)) :
    Safe ask valid step l d (step start m c) ∧ (valid (step start m c) → valid start) := by
  obtain ⟨R,init,all⟩ := h
  have next := all _ _ init _ _ _ call
  exact ⟨⟨R,next.1,all⟩,next.2⟩

section
variable
    (r : Reduction (O := O) (.output fun z : D × X => valid z.2)
      (.output fun z : D × X => valid z.2) M)
    (query : ∀ u x m, r.reduce (u,x) m =
      (ask u m).bind fun a => .done (a.1,step x m a.2))
    (extract : ∀ l x m, r.extract l x m () = some ())
include query extract

/-- Induction over the actual sequential composition, including extraction. -/
theorem Safe.iterate
    {v : D} {t : X} {n : ℕ} {ms : Messages M n} (h : Safe ask valid step l seed start)
    (run : ((r.iterate n).reduce (seed,start) ms).replay l = some (v,t)) :
    valid t → valid start ∧ (r.iterate n).extract l (seed,start) ms () = some () := by
  induction n generalizing seed start with
  | zero =>
    simp [Reduction.iterate, Reduction.id, Algo.replay] at run
    exact fun ht => ⟨run.2.symm ▸ ht,rfl⟩
  | succ n ih =>
    obtain ⟨m,ms⟩ := ms
    simp only [Reduction.iterate, Reduction.compose, query, Algo.bind, Algo.bind_assoc,
      Algo.replay_bind, Option.bind_eq_some_iff, Prod.exists] at run
    obtain ⟨u,c,call,rest⟩ := run
    have next := h.advance call
    intro ht
    obtain ⟨hs,ext⟩ := ih (ms := ms) next.1 rest ht
    refine ⟨next.2 hs, ?_⟩
    simp only [Reduction.iterate, Reduction.compose, query, Algo.replay_bind,
      call, Option.bind_some, Algo.replay, bind, ext, extract]

/-- One exceptional event suffices for all the rounds and for initialization. -/
theorem Safe.sound [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)] {I : Type}
    {init : I → X} {beginAt : I → Algo O D} {n : ℕ} {f : Log O → ℝ}
    (ok : Log O → Prop)
    (bound : ∀ {Y} (p : Algo O Y), p.prob (fun l _ => ¬ok l) ≤ p.expect [] (fun l _ => f l))
    (guarded : ∀ l, ok l → ∀ i u, (beginAt i).replay l = some u →
      Safe ask valid step l u (init i)) :
    Sound ((r.iterate n).initialize init beginAt) f := by
  apply Sound.ofGuard ok bound
  rintro l h i ms ⟨v,t⟩ run ht
  simp only [Reduction.initialize, Algo.replay_bind, Option.bind_eq_some_iff] at run
  obtain ⟨u,hu,rest⟩ := run
  obtain ⟨hs,ext⟩ := (guarded l h i u hu).iterate r query extract rest ht
  exact ⟨hs,by simp [Reduction.initialize, hu, ext]⟩

end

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
end DriftLab
