module

public import Drift.Sumcheck.BoundIdentity
public import Drift.Sumcheck.Proofs.Identity
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Drift.BoundIdentity
open scoped Classical BigOperators
open Finset Polynomial
variable {F K W Q : Type} [Field F] [Fintype F] {O : Q → Type}
  [DecidableEq Q] [∀ q, Fintype (O q)] [∀ q, Nonempty (O q)]

/-- Restrict the existing identity test to an injective set of possible replies.
The number of bad points is unchanged as an upper bound. -/
theorem restrictPoints {A : Type} [Fintype A] (p : A ↪ F) {d : ℕ}
    (u : Identity.Claim F (d+1)) :
    (𝔼 a, if ¬ u.valid ∧ u.agrees (p a) then (1:ℝ) else 0) ≤
      (d:ℝ) / Fintype.card A := by
  let f := fun c => if ¬ u.valid ∧ u.agrees c then (1:ℝ) else 0
  have h := Identity.sound u
  rw [expect_eq_sum_div_card, card_univ, Nat.add_sub_cancel,
    div_le_div_iff_of_pos_right (by positivity)] at h
  rw [expect_eq_sum_div_card, card_univ]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change (∑ a, f (p a)) ≤ _
  rw [← sum_map univ p f]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by
    unfold f; split <;> simp).trans h

theorem sound (t : Test K W F) (key : K ↪ Q) (point : ∀ q, O q → F)
    (inj : ∀ k, Function.Injective (point (key k)))
    (d : ℕ) (deg : ∀ k, (t.proposed k).natDegree ≤ d ∧
      (t.actual k (t.fixed k)).natDegree ≤ d)
    (rate : Q → ℝ) (pos : ∀ q, 0 ≤ rate q)
    (price : ∀ k, (d:ℝ) / Fintype.card (O (key k)) ≤ rate (key k)) :
    Sound (test t key point) (Log.weightedCount rate) := by
  have lt {p : F[X]} (h : p.natDegree ≤ d) : p.degree < ((d+1:ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h)
  let claim := fun k => (⟨t.proposed k,t.actual k (t.fixed k),True,
    fun _ => ⟨lt (deg k).1,lt (deg k).2⟩⟩ : Identity.Claim F (d+1))
  let bad := fun k c => if ¬ (claim k).valid ∧ (claim k).agrees c then (1:ℝ) else 0
  let loss := Function.extend key bad (fun _ _ => 0)
  have atKey (k) : loss (key k) = bad k := key.injective.extend_apply ..
  apply Sound.ofQuery (fun e => loss e.input (point _ e.output))
  · rintro ⟨q,a⟩
    by_cases h : ∃ k, key k = q
    · obtain ⟨k,rfl⟩ := h
      simp only [atKey,bad]; split <;> simp
    · simp [loss, h]
  · intro q
    by_cases h : ∃ k, key k = q
    · obtain ⟨k,rfl⟩ := h
      simp only [atKey]
      exact (restrictPoints ⟨point _,inj k⟩ (claim k)).trans (price k)
    · simpa [loss, Function.extend, h] using pos q
  · rintro l k ⟨⟩ y run w
    simp [test, Algo.replay, Option.bind_eq_some_iff] at run
    obtain ⟨a,hit,rfl⟩ := run
    refine ⟨_,Log.mem_of_lookup hit,?_⟩
    simp only [atKey,bad,claim,Identity.Claim.valid,Identity.Claim.agrees]
    cases w <;> simp [test, Boundary.input, Test.before, Test.after] <;> grind

end Drift.BoundIdentity
