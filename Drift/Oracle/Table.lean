module
public import Drift.Core.Proofs.Lemmas
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Replace lazy sampling by an independent table for proofs about changes
of oracle coordinates. The algorithm observes only the answers it requests. -/
@[expose] public section
noncomputable section
namespace Drift.Table
open Finset
open scoped BigOperators
variable {Q X : Type} {O : Q → Type} [DecidableEq Q]

def play (t : ∀ i, O i) (g : Algo O X) (l : Log O) : Log O × X :=
  match g with
  | .done x => (l,x)
  | .query i next =>
    match l.lookup i with
    | some a => play t (next a) l
    | none => play t (next (t i)) (l ++ [⟨i,t i⟩])

private theorem fixed (t : ∀ i, O i) (g : Algo O X) (l : Log O)
    (i : Q) (a : O i) (seen : l.lookup i ≠ none) :
    play (Function.update t i a) g l = play t g l := by
  induction g generalizing l with
  | done => rfl
  | query j next ih =>
    rw [play,play]
    cases h : l.lookup j with
    | some b => exact ih b l seen
    | none =>
      have ne : j ≠ i := by rintro rfl; contradiction
      simp only [Function.update_of_ne ne]
      apply ih
      rw [Log.lookup_append]
      cases he : l.lookup i <;> simp_all

variable [Fintype Q] [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]

private theorem resample (i : Q) (f : (∀ i, O i) → ℝ) :
    (𝔼 t, f t) = 𝔼 a, 𝔼 t, f (Function.update t i a) := by
  let swap := fun p : (∀ i, O i) × O i => (Function.update p.1 i p.2,p.1 i)
  have inv : Function.Involutive swap := by intro p; simp [swap]
  have eq := Fintype.expect_equiv (⟨swap,swap,inv,inv⟩ : Equiv.Perm ((∀ i, O i) × O i))
    (fun p => f (swap p).1) (fun p => f p.1) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product] at eq
  simp only [Fintype.expect_const] at eq
  rw [expect_comm univ univ]
  exact eq.symm

theorem law (g : Algo O X) (l : Log O) (pay : Log O → X → ℝ) :
    g.expect l pay = 𝔼 t, Function.uncurry pay (play t g l) := by
  induction g generalizing l with
  | done => simp [Algo.expect,play]
  | query i next ih =>
    rw [Algo.expect]
    simp only [play]
    cases h : l.lookup i with
    | some a => exact ih a l
    | none =>
      rw [resample i]
      apply expect_congr rfl
      intro a _
      rw [ih]
      apply expect_congr rfl
      intro t _
      rw [Function.update_self,fixed]
      rw [Log.lookup_append,h]
      simp [Log.lookup]

section Search
variable {B A : Type} [DecidableEq B] [Fintype B] [Fintype A] [Nonempty A]

/-- Whether a block is ever touched must be independent of that block's
own contents. The choice of later blocks may depend on all previous answers. -/
theorem search (visited : (B → A) → Finset B)
    (stable : ∀ t b a, b ∈ visited (Function.update t b a) ↔ b ∈ visited t)
    (bad : A → Prop) [DecidablePred bad] :
    (𝔼 t, if ∃ b ∈ visited t, bad (t b) then (1:ℝ) else 0) ≤
    (𝔼 t, ((visited t).card : ℝ)) * (𝔼 a, if bad a then (1:ℝ) else 0) := by
  let hit := fun (t : B → A) b => if b ∈ visited t then (1:ℝ) else 0
  let fail := fun a => if bad a then (1:ℝ) else 0
  have count (t) : ((visited t).card : ℝ) = ∑ b, hit t b := by simp [hit]
  refine le_trans (b := 𝔼 t, ∑ b, hit t b * fail (t b)) ?_ ?_
  · apply expect_le_expect
    intro t _
    have pos (b) (_ : b ∈ univ) : 0 ≤ hit t b * fail (t b) := by
      unfold hit fail; split_ifs <;> simp
    split
    · rename_i h
      obtain ⟨b,hb,yes⟩ := h
      simpa [hit,fail,hb,yes] using single_le_sum pos (mem_univ b)
    · exact sum_nonneg pos
  simp only [count,expect_sum_comm,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro b _
  rw [resample b,mul_expect]
  apply expect_congr rfl
  intro a _
  rw [expect_mul]
  simp only [hit,stable,Function.update_self,fail]

end Search
end Drift.Table
