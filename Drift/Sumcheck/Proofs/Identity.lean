module

public import Drift.Sumcheck.Identity
public import Drift.Core.Proofs.Theorems
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Drift
open scoped Classical BigOperators
variable {F : Type} [Field F] [Fintype F] {d : ℕ}

/-- A false identity, possibly subject to further checks, costs at most (d−1)/|F|. -/
theorem Identity.roots (bad : F → Prop) [DecidablePred bad] {p q : Polynomial F}
    (hit : ∀ c, bad c → p ≠ q ∧ p.eval c = q.eval c ∧
      p.degree < (d : WithBot ℕ) ∧ q.degree < (d : WithBot ℕ)) :
    (𝔼 c, if bad c then (1 : ℝ) else 0) ≤
      ((d - 1 : ℕ) : ℝ) / Fintype.card F := by
  let S := Finset.univ.filter bad
  have card : S.card ≤ d - 1 := by
    by_cases h : S.Nonempty
    · obtain ⟨c,hc⟩ := h
      obtain ⟨ne,_,hp,hq⟩ := hit c (Finset.mem_filter.mp hc).2
      have deg := (Polynomial.natDegree_lt_iff_degree_lt (sub_ne_zero.mpr ne)).mpr
        ((Polynomial.degree_sub_le p q).trans_lt (max_lt hp hq))
      apply le_trans _ (Nat.le_sub_one_of_lt deg)
      apply Polynomial.card_le_degree_of_subset_roots
      intro a ha
      rw [Polynomial.mem_roots (sub_ne_zero.mpr ne), Polynomial.IsRoot, Polynomial.eval_sub]
      exact sub_eq_zero.mpr (hit a (Finset.mem_filter.mp ha).2).2.1
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card) (Nat.cast_nonneg _)

namespace Identity

/-- This is the only estimate required by a caller such as EvalCheck. -/
theorem sound (u : Claim F d) :
    (𝔼 c, if ¬ u.valid ∧ u.agrees c then (1 : ℝ) else 0) ≤
      ((d - 1 : ℕ) : ℝ) / Fintype.card F := by
  apply roots _ (p := u.p) (q := u.q)
  rintro c ⟨no,checks,eq⟩
  exact ⟨fun same => no ⟨checks,same⟩, eq, u.degree checks⟩

theorem standalone_sound :
    Sound (standalone F d) (fun l => l.length * (((d - 1 : ℕ) : ℝ) / Fintype.card F)) := by
  let price := fun _ : Claim F d => ((d - 1 : ℕ) : ℝ) / Fintype.card F
  suffices Sound (standalone F d) (Log.weightedCount price) by
    simpa [Sound, price, Log.weightedCount, List.map_const', nsmul_eq_mul] using this
  apply Sound.ofQuery (fun e => if ¬ e.input.valid ∧ e.input.agrees e.output then 1 else 0)
  · intro e; split <;> simp
  · exact sound
  · intro l x m y hy b
    simp [standalone, test, Algo.bind, Algo.replay, Option.bind_eq_some_iff] at hy
    obtain ⟨c,hc,rfl⟩ := hy
    refine ⟨_, Log.mem_of_lookup hc, ?_⟩
    cases b <;> simp [standalone, test, Boundary.output, Boundary.input] <;> grind

theorem verified : Security := by
  intro F _ _ d
  apply (standalone_sound (F := F) (d := d)).knowledge
  exact fun _ _ _ _ _ h => ⟨(),rfl,h.2⟩

end Identity
end Drift
