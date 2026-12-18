module

public import Drift.Binary.Proofs.Agreement
public import Drift.Folding.Proofs.FoldTests
public import Drift.Core.Proofs.Theorems
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
/-! One sharp line bound covers both a false parent and an honest line that
    gains accidental matches. The statement refers to the actual fold update. -/
noncomputable section
namespace Drift.Folding
open Binary Finset
open scoped Classical
variable {F I : Type} [Field F] [Fintype I] {s : Shape} {n : ℕ}

omit [Field F] in
private theorem sum_gaps (S : Finset F) (x : F → ℕ) (d : ℕ) :
    ∑ i ∈ S, (x i - d) ≤ (∑ i ∈ S, x i) - d := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    omega

variable (v : View F I s.m s.depth) (x : State F s (n+1))

/-- The reference keeps its higher baseline through the fold. Another
    line may meet it, which can only reduce that line's gain. -/
private theorem base_step (t : Table F s.m (n+1)) (r : F)
    (pin : ∀ a b, x.pinned v a → x.pinned v b → a = b) :
    v.cutoff ≤ v.baseline x.path (x.pinned v) t ∧
    v.baseline x.path (x.pinned v) t ≤
      v.baseline (x.path.push r) (x.pinned v) (fold r t) := by
  unfold View.baseline
  split
  · rename_i h
    have child : ∃ a, x.pinned v a ∧ (x.path.push r).apply a = fold r t :=
      ⟨h.choose,h.choose_spec.1, congrArg (Binary.fold r) h.choose_spec.2⟩
    rw [dite_eq_left child, pin _ _ h.choose_spec.1 child.choose_spec.1]
    exact ⟨child.choose_spec.1.1.2.le,le_rfl⟩
  · refine ⟨le_rfl,?_⟩
    split
    · rename_i h
      exact h.choose_spec.1.1.2.le
    · exact le_rfl

omit [Fintype I] in
private theorem ramp_gain {a c y d : ℕ} (base : c ≤ d) :
    max 0 (v.ramp d y - v.ramp c a) * v.width.val ≤ (((y-a)-(c-a) : ℕ) : ℝ) := by
  have w : (0:ℝ) < v.width.val := by exact_mod_cast v.width.pos
  have le : ((y-d : ℕ) : ℝ) ≤ ((a-c : ℕ) : ℝ) + (((y-a)-(c-a) : ℕ) : ℝ) := by
    exact_mod_cast (show y-d ≤ (a-c) + (y-a-(c-a)) by omega)
  rw [max_mul_of_nonneg _ _ w.le, zero_mul, sub_mul, max_le_iff]
  refine ⟨by positivity,?_⟩
  simp only [View.ramp, min_mul_of_nonneg _ _ w.le, one_mul, div_mul_cancel₀ _ w.ne']
  have pos : 0 ≤ (((y-a)-(c-a) : ℕ) : ℝ) := by positivity
  rcases le_total (v.width.val : ℝ) ((a-c : ℕ) : ℝ) with h|h
  · rw [min_eq_left h]
    linarith [min_le_left (v.width.val : ℝ) ((y-d : ℕ) : ℝ)]
  · rw [min_eq_right h]
    linarith [min_le_right (v.width.val : ℝ) ((y-d : ℕ) : ℝ)]

variable [Fintype F]

theorem best_nonneg (y : State F s n) : 0 ≤ y.best v := by
  unfold State.best
  refine le_trans ?_ (le_sup' _ (mem_univ (0 : Table F s.m n)))
  split
  · exact le_min zero_le_one (by positivity)
  · exact le_rfl

omit [Fintype F] in
private theorem entry_exact (s₀ : Binary.Sum F s.m s.depth) (p : Fin s.anchors → Point F s.m s.depth)
    (y : Fin s.anchors → F) (h : Table F s.m s.depth) (ok : (start (s := s) s₀ p y).eligible h) :
    (start (s := s) s₀ p y).exact h := by
  cases s with
  | mk m b u f w =>
    cases b with
    | zero => exact ok
    | succ b =>
      have empty (a : Fin 0 → Evaluation F m (b+1)) (z : Fin 0 → F) :
          s₀.batch a z = s₀ := by simp [Binary.Sum.batch]
      simp only [State.eligible, start, State.ready, Weights.empty, empty] at ok
      exact ⟨ok.1,ok.2.1,ok.2.2,fun i => Fin.elim0 i⟩

theorem entry_zero (s₀ : Binary.Sum F s.m s.depth) (p : Fin s.anchors → Point F s.m s.depth)
    (y : Fin s.anchors → F) : (start (s := s) s₀ p y).best v = 0 := by
  refine le_antisymm ?_ (best_nonneg _ _)
  unfold State.best
  apply (sup'_le_iff _ _).mpr
  intro t _
  split
  · rename_i eligible
    have pass := entry_exact s₀ p y t eligible
    let a := start (s := s) s₀ p y
    have le : (v.support .start t).card ≤ v.baseline .start (a.pinned v) t := by
      unfold View.baseline
      split
      · rename_i h
        have e : h.choose = t := h.choose_spec.2
        rw [e]
      · rename_i no
        exact le_of_not_gt fun gt => no ⟨t,⟨⟨pass.2.1,gt⟩,pass.2.2.1⟩,rfl⟩
    change v.ramp (v.baseline .start (a.pinned v) t) (v.support .start t).card ≤ 0
    simp [View.ramp, Nat.sub_eq_zero_of_le le]
  · exact le_rfl

theorem entry_sound {Q : Type} [DecidableEq Q] {O : Q → Type}
    [∀ q, Fintype (O q)] [∀ q, Nonempty (O q)] (draw : Draws F s O) :
    Sound (entry v draw) (fun _ => 0) := by
  apply Sound.ofNonincrease
  intro l input y z run w
  simp only [entry, Algo.replay_bind, Option.bind_eq_some_iff, Algo.replay] at run
  obtain ⟨p,_,h⟩ := run
  cases h
  simp only [entry, boundary, Boundary.input, entry_zero]
  cases w <;> apply sub_nonpos.mpr <;> apply le_of_eq <;> congr 1

/-- Weight on a scalar–child pair before mixing. -/
def gain (a : Packet F s) (p : Points F s n) (e : Reply F s n)
    (w : Weights F n (s.fresh n)) (r : F) (h : Table F s.m n) :=
  if (advance x a p e (0,r,w)).exact h then
    max 0 (v.score (x.path.push r) (x.pinned v) h - x.best v)
  else 0

theorem line_bound (a : Packet F s) (p : Points F s n) (e : Reply F s n)
    (w : Weights F n (s.fresh n)) (t : Table F s.m (n+1))
    (pin : ∀ a b, x.pinned v a → x.pinned v b → a = b) :
    ∑ r, gain v x a p e w r (fold r t) ≤
      max 3 (((Fintype.card I - v.cutoff : ℕ) : ℝ) / v.width.val) := by
  by_cases ok : x.eligible t
  · apply le_max_of_le_right
    have pos : (0:ℝ) < v.width.val := by exact_mod_cast v.width.pos
    rw [le_div_iff₀ pos, sum_mul]
    have parent : v.score x.path (x.pinned v) t ≤ x.best v := by
      unfold State.best
      simpa only [ite_eq_left ok] using
        (le_sup' (fun h => if x.eligible h then v.score x.path (x.pinned v) h else 0) (mem_univ t))
    let m := (v.support x.path t).card
    let c := v.baseline x.path (x.pinned v) t
    let extra := fun r => (v.support (x.path.push r) (fold r t)).card - m
    calc
      _ ≤ ∑ r, ((extra r - (c-m) : ℕ) : ℝ) := by
        refine sum_le_sum fun r _ => ?_
        unfold gain
        split
        · refine le_trans (mul_le_mul_of_nonneg_right
            (max_le_max le_rfl (sub_le_sub_left parent _)) pos.le) ?_
          exact ramp_gain v (base_step v x t r pin).2
        · rw [zero_mul]; positivity
      _ ≤ _ := by
        rw [← Nat.cast_sum, Nat.cast_le]
        apply (sum_gaps univ extra (c-m)).trans
        have h : ∑ r, extra r ≤ Fintype.card I - m := v.extra_matches x.path t
        have hc : v.cutoff ≤ c := (base_step v x t 0 pin).1
        omega
  · apply le_max_of_le_left
    unfold gain
    rw [← sum_filter]
    calc
      _ ≤ ∑ _r ∈ {r : F | (advance x a p e (0,r,w)).exact (fold r t)}, (1 : ℝ) := by
        apply sum_le_sum
        intro r _
        exact max_le zero_le_one ((sub_le_self _ (best_nonneg v x)).trans (min_le_left _ _))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast false_parent x t ok a p e w

end Drift.Folding
