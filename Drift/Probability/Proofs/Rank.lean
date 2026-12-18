module

public import Drift.Coding.Proofs.Sampling
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace fixed coordinates by independent random linear measurements.
While the old system is invertible, a new measurement only has to see
the direction dual to the coordinate being replaced. -/
@[expose] public section
noncomputable section
namespace Drift.Rank
open Finset Drift.Coding
open scoped Classical BigOperators

variable {F V I P : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [Fintype V] [Fintype I] [DecidableEq I] [Fintype P] [Nonempty P]
  (base : I → V →ₗ[F] F) (read : P → V →ₗ[F] F)

private def system (s : Finset I) (p : I → P) (v : V) (i : I) :=
  if i ∈ s then read (p i) v else base i v

omit [Fintype P] [Nonempty P] in
private theorem replaceOne (s : Finset I) (p : I → P) (i : I)
    (ok : Function.Bijective (system base read s p))
    (v : V) (dual : system base read s p v = Pi.single i 1)
    (z : P) (nz : read z v ≠ 0) :
    Function.Bijective (system base read (insert i s) (Function.update p i z)) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨?_,Fintype.card_congr (Equiv.ofBijective _ ok)⟩
  intro b
  obtain ⟨u,hu⟩ := ok.surjective b
  let k := (b i - read z u) / read z v
  refine ⟨u + k • v,?_⟩
  funext j
  by_cases h : j = i
  · subst j
    simp only [system,mem_insert_self,ite_true,Function.update_self,map_add,map_smul,smul_eq_mul,k,
      div_mul_cancel₀ _ nz,add_sub_cancel]
  · have hv := congrFun dual j
    have hb := congrFun hu j
    by_cases mem : j ∈ s <;>
      simp [system,h,mem] at hv hb ⊢ <;> simp [hv,hb]

private def swap (i : I) : (P × (I → P)) ≃ (P × (I → P)) :=
  let f := fun q : P × (I → P) => (q.2 i,Function.update q.2 i q.1)
  have inv : Function.Involutive f := fun _ => by simp [f]
  ⟨f,f,inv,inv⟩

/-- Rerandomize one input, leaving all other coordinates fixed. -/
private theorem resample (i : I) (f : (I → P) → ℝ) :
    (𝔼 p, f p) = 𝔼 p, 𝔼 z, f (Function.update p i z) := by
  have eq := Fintype.expect_equiv (swap (P := P) i)
    (fun q => f (Function.update q.2 i q.1)) (fun q => f q.2) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product,expect_comm] at eq
  simpa only [Fintype.expect_const] using eq.symm

theorem singular (start : Function.Bijective fun v i => base i v)
    {ε : ℝ} (pos : 0 ≤ ε) (bound : ∀ v : V, v ≠ 0 → chance (fun z => read z v = 0) ≤ ε) :
    chance (fun p : I → P => ¬Function.Bijective fun v i => read (p i) v) ≤
      Fintype.card I * ε := by
  let bad := fun s p => ¬Function.Bijective (system base read s p)
  have estimate (s : Finset I) : chance (bad s) ≤ s.card * ε := by
    induction s using Finset.induction_on with
    | empty =>
      have ok (p) : ¬bad ∅ p := by
        unfold bad system
        simpa only [notMem_empty,ite_false,not_not] using start
      simp [chance,ok]
    | @insert i s new ih =>
      rw [card_insert_of_notMem new,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      refine le_trans ?_ (add_le_add_left ih ε)
      unfold chance
      rw [resample i,← Fintype.expect_const (ι := I → P) ε,← expect_add_distrib]
      apply expect_le_expect
      intro p _
      by_cases fail : bad s p
      · rw [ite_eq_left fail]
        apply expect_le univ_nonempty
        intro _ _
        split <;> linarith
      rw [ite_eq_right fail,zero_add]
      have ok := not_not.mp fail
      obtain ⟨v,dual⟩ := ok.surjective (Pi.single i 1)
      have nz : v ≠ 0 := by
        rintro rfl
        have h := congrFun dual i
        simp [system] at h
      refine le_trans ?_ (bound v nz)
      apply expect_le_expect
      intro z _
      by_cases zero : read z v = 0
      · rw [ite_eq_left zero]
        split <;> simp
      have good := replaceOne base read s p i ok v dual z zero
      simp only [bad,good,not_true_eq_false,ite_false,zero,le_refl]
  have h := estimate univ
  unfold bad system at h
  simpa only [mem_univ,ite_true,card_univ] using h

end Drift.Rank
