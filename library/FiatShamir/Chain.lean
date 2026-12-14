module

public import library.Challenge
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
namespace DriftLab.Chain
open scoped Classical BigOperators

abbrev Raw (D B E : Type) (_ : D × B) := D × E

variable {D B E X Y : Type} [DecidableEq D] (seed : D)
variable (start : X) (step : X → B → D × E → X)

/-- Append to a list to recover history, or just compute the current claim.
    Unreachable states have no label. -/
def label (l : Log (Raw D B E)) : D → Option X :=
  List.reverseRec (motive := fun _ => D → Option X)
    (fun d => if d = seed then some start else none)
    (fun _ e prev d => if d = e.output.1 then
      (prev e.input.1).map (fun x => step x e.input.2 e.output) else prev d) l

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

/-- On success every edge links the correct labels, and the predicate held at
    insertion. In particular an unreachable query stays unreachable. -/
theorem links (l : Log (Raw D B E)) (good : ¬ failed seed loss l) :
    label seed start step l seed = some start ∧ ∀ e ∈ l,
      label seed start step l e.output.1 =
        (label seed start step l e.input.1).map (fun x => step x e.input.2 e.output) ∧
      ∃ h t, l = h ++ [e] ++ t ∧
        label seed start step l e.input.1 = label seed start step h e.input.1 ∧ ¬ loss h e := by
  induction l using List.reverseRecOn with
  | nil => simp [label]
  | append_singleton h e ih =>
    have ok : ¬ failed seed loss h ∧ e.output.1 ∉ avoid seed h e.input.1 ∧ ¬ loss h e := by
      simpa only [failed_append, not_or] using good
    obtain ⟨root,old⟩ := ih ok.1
    have keep (s : D) (seen : s ∈ avoid seed h e.input.1) :
        label seed start step (h ++ [e]) s = label seed start step h s := by
      have ne : s ≠ e.output.1 := fun eq => ok.2.1 (eq ▸ seen)
      simp [label, ne]
    refine ⟨(keep seed (by simp [avoid])).trans root, ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with prior | now
    · rw [keep _ (by simp [avoid]; grind), keep _ (by simp [avoid]; grind)]
      obtain ⟨link,p,t,rfl,eq,ok⟩ := old a prior
      exact ⟨link, p, t ++ [e], by simp, eq, ok⟩
    · obtain rfl := List.mem_singleton.mp now
      rw [keep a.input.1 (by simp [avoid])]
      exact ⟨by simp [label], h, [], by simp, rfl, ok.2.2⟩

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

/-- Charge each raw query once, with a single collision term for the entire
    adaptive experiment. Average over *all* fresh answers, including bad ones. -/
theorem failure (price : D × B → ℝ)
    (avg : ∀ h k, (𝔼 a : D × E, if loss h ⟨k,a⟩ then (1 : ℝ) else 0) ≤ price k)
    (p : Algo (Raw D B E) Y) :
    p.prob (fun l _ => failed seed loss l) ≤
    p.expect [] (fun l _ => Log.weightedCount price l + bound (D := D) l.length) := by
  let φ (l : Log (Raw D B E)) : ℝ := if failed seed loss l then 1 else 0
  let f (l : Log (Raw D B E)) := Log.weightedCount price l + bound (D := D) l.length
  have drift : HasDrift φ f := by
    apply guarded seed loss (φ := fun _ => 0) (f := Log.weightedCount price) (fun _ => le_rfl)
    · intro h _ _ k _
      have nn : 0 ≤ price k :=
        le_trans (by apply Finset.expect_nonneg; intros; split <;> simp) (avg h k)
      simp [Log.weightedCount, nn]
    · intro h _ _ k _
      simp [Log.weightedCount, Finset.expect_sub_distrib]
      linarith [avg h k]
  simpa [φ, f, failed, bound, Log.weightedCount, Algo.prob] using driftBound drift p

end DriftLab.Chain
