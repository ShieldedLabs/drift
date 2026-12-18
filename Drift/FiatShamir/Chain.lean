module

public import Drift.Probability.Uniform
public import Drift.Core.Proofs.Theorems
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
One compressed Fiat–Shamir chain. The adversary can call the raw oracle on
any state and block. Only the proof reconstructs the state of the protocol.
-/
@[expose] public section
noncomputable section
namespace Drift.Chain
open scoped Classical BigOperators

abbrev Raw (D B E : Type) (_ : D × B) := D × E

variable {D B E X Y : Type} [DecidableEq D] (seed : D)

/-- A fresh answer cannot be allowed to join a previously queried subtree. -/
def avoid (l : Log (Raw D B E)) (d : D) : Finset D :=
  (seed :: d :: (l.map fun e => e.input.1) ++ (l.map fun e => e.output.1)).toFinset

/-- Record the first violation anywhere in the log. A fixed predicate allows
    the same argument to protect every subcomputation in the chain. -/
def failed (loss : Log (Raw D B E) → Entry (Raw D B E) → Prop)
    (l : Log (Raw D B E)) : Prop :=
  List.reverseRec (motive := fun _ => Prop) False
    (fun h e earlier => earlier ∨ e.output.1 ∈ avoid seed h e.input.1 ∨ loss h e) l

variable (loss : Log (Raw D B E) → Entry (Raw D B E) → Prop)

theorem failed_append (h : Log (Raw D B E)) (e : Entry (Raw D B E)) :
    failed seed loss (h ++ [e]) ↔
      failed seed loss h ∨ e.output.1 ∈ avoid seed h e.input.1 ∨ loss h e := by
  simp [failed]

variable [Fintype D] [Fintype E] [Nonempty E]

/-- State uniformity is sufficient even when challenges use state bits. -/
theorem firstHalf (s : Finset D) :
    (𝔼 a : D × E, if a.1 ∈ s then (1 : ℝ) else 0) = (s.card : ℝ) / Fintype.card D := by
  refine (Uniform.fst (B := E) (fun d => if d ∈ s then (1 : ℝ) else 0)).trans ?_
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.card_univ]

def bound {D : Type} [Fintype D] (n : ℕ) : ℝ := ((n : ℝ) * (n + 1)) / Fintype.card D

/-- The forbidden set has at most 2t + 2 states after t prior queries. -/
theorem newHit (l : Log (Raw D B E)) (u : D) :
    (𝔼 a : D × E, if a.1 ∈ avoid seed l u then (1 : ℝ) else 0) ≤
    bound (D := D) (l.length + 1) - bound (D := D) l.length := by
  rw [firstHalf, bound, bound, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have size : (avoid seed l u).card ≤ l.length + l.length + 2 := by
    unfold avoid
    refine List.toFinset_card_le _ |>.trans ?_
    simp
  have h : ((avoid seed l u).card : ℝ) ≤ ((l.length : ℝ) + l.length + 2) := by exact_mod_cast size
  push_cast
  linarith

variable [Nonempty D] [DecidableEq B]

/-- Stop the analysis at the first collision or local violation. On other
    prefixes the potential may increase or decrease. The cost f must not
    decrease in expectation after stopping. No independence between the
    state bits and the challenge is required. -/
theorem guarded {φ f : Log (Raw D B E) → ℝ} (pos : ∀ h, 0 ≤ φ h)
    (cost : ∀ h, Log.Clean h → failed seed loss h → ∀ k, h.lookup k = none →
      f h ≤ 𝔼 a : D × E, f (h ++ [⟨k,a⟩]))
    (step : ∀ h, Log.Clean h → ¬ failed seed loss h → ∀ k, h.lookup k = none →
      (𝔼 a : D × E,
        let t := h ++ [⟨k,a⟩]
        (if loss h ⟨k,a⟩ then 1 else φ t) - f t) ≤ φ h - f h) :
    HasDrift (fun l => if failed seed loss l then 1 else φ l)
      (fun l => f l + bound (D := D) l.length) := by
  intro h clean k fresh
  simp only [List.length_append, List.length_singleton, ← sub_sub, Finset.expect_sub_distrib,
    Fintype.expect_const]
  by_cases bad : failed seed loss h
  · have mono := cost h clean bad k fresh
    have inc : 0 ≤ bound (D := D) (h.length + 1) - bound (D := D) h.length :=
      le_trans (by apply Finset.expect_nonneg; intros; split <;> simp) (newHit seed h k.1)
    simp only [failed_append, bad, true_or, ite_true, Fintype.expect_const]
    linarith
  · have up :
        (𝔼 a : D × E, if failed seed loss (h ++ [⟨k,a⟩]) then (1 : ℝ) else φ (h ++ [⟨k,a⟩])) ≤
        (𝔼 a : D × E, if loss h ⟨k,a⟩ then (1 : ℝ) else φ (h ++ [⟨k,a⟩])) +
        (𝔼 a : D × E, if a.1 ∈ avoid seed h k.1 then (1 : ℝ) else 0) := by
      rw [← Finset.expect_add_distrib]
      apply Finset.expect_le_expect
      intro a _
      have nn := pos (h ++ [⟨k,a⟩])
      simp only [failed_append, bad, false_or]
      split_ifs <;> grind
    have localStep := step h clean bad k fresh
    simp only [Finset.expect_sub_distrib] at localStep
    rw [ite_eq_right bad]
    linarith [newHit seed h k.1]


end Drift.Chain
