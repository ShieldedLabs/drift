module

public import Drift.Coding.Proofs.Pairs
public import Drift.Coding.Proofs.Paths
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity

@[expose] public section
/-! Candidate lists depend on the fixed word and scalar path alone.
    The anchor values may be chosen after all entry points are known. -/
noncomputable section
namespace Drift.Binary.View
open Coding Finset
open scoped Classical BigOperators
variable {F I : Type} [Field F] [Fintype F] [Fintype I] {b m n k L : ℕ}
    (v : View F I m b)

def candidates (p : Path F b n) : Finset (Table F m n) :=
  {t | v.cutoff < (v.support p t).card}

def ambiguity (n : ℕ) (z : Fin k → Point F m b) :=
  ∑ p : Path F b n, collisions (v.candidates p) (probe (p.project ∘ z))

theorem ambiguity_bound (k : ℕ) (lists : ∀ p : Path F b n, (v.candidates p).card ≤ L) :
    (𝔼 z : Fin k → Point F m b, (v.ambiguity n z : ℝ)) ≤
      (Fintype.card F : ℝ)^(b-n) * L.choose 2 * (((n : ℝ) + m) / Fintype.card F)^k := by
  let ε := (((n : ℝ) + m) / Fintype.card F)^k
  have step (p : Path F b n) :
      (𝔼 z : Fin k → Point F m b,
        (collisions (v.candidates p) (probe (p.project ∘ z)) : ℝ)) ≤ L.choose 2 * ε :=
    (collision_bound _ (fun z => ⇑(probe (p.project ∘ z))) (p.probe_collision k)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose 2 (lists p))
        (by positivity))
  simp only [ambiguity, Nat.cast_sum, expect_sum_comm]
  apply (sum_le_sum (s := univ) (fun p _ => step p)).trans
  rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Path.card_paths)
    (by positivity)

variable (z : Fin k → Point F m b)

theorem ambiguity_cap (lists : ∀ p : Path F b n, (v.candidates p).card ≤ L) :
    v.ambiguity n z ≤ Fintype.card F ^ (b-n) * L.choose 2 := by
  have step (p : Path F b n) :
      collisions (v.candidates p) (probe (p.project ∘ z)) ≤ L.choose 2 := by
    exact (collisions_le _ _).trans (Nat.choose_le_choose _ (lists p))
  refine (sum_le_sum (s := univ) (fun p _ => step p)).trans ?_
  rw [sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ Path.card_paths

/-- Price all depths at entry, including the initial list at n = b.
    C b = 0 gives unique pins. D is the reciprocal of the price per depth.
    The second branch lets the caller round down once, after counting all paths. -/
theorem simultaneous (k : ℕ) (C L : ℕ → ℕ) {D : ℝ} (pos : 0 < D)
    (lists : ∀ n ≤ b, ∀ p : Path F b n, (v.candidates p).card ≤ L n)
    (budget : ∀ n ≤ b, Fintype.card F ^ (b-n) * (L n).choose 2 ≤ C n ∨
      (Fintype.card F : ℝ)^(b-n) * (L n).choose 2 * (((n : ℝ) + m) / Fintype.card F)^k
        ≤ (C n + 1 : ℝ) / D) :
    chance (fun z : Fin k → Point F m b => ∃ n : Fin (b+1), C n < v.ambiguity n z) ≤
      (b + 1 : ℝ) / D := by
  apply (union_bound (fun n : Fin (b+1) => fun z : Fin k → Point F m b =>
    C n < v.ambiguity n z)).trans
  have step (n : Fin (b+1)) :
      chance (fun z : Fin k → Point F m b => C n < v.ambiguity n z) ≤ 1 / D := by
    have le := Nat.le_of_lt_succ n.isLt
    rcases budget n le with h|h
    · have all (z : Fin k → Point F m b) : ¬ C n < v.ambiguity n z :=
        not_lt.mpr ((v.ambiguity_cap z (lists n le)).trans h)
      simp only [chance, ite_eq_right (all _), expect_const_zero]
      positivity
    · apply le_of_mul_le_mul_right _ (show 0 < (C n + 1 : ℝ) by positivity)
      rw [one_div, inv_mul_eq_div]
      exact (tail_bound _ _).trans ((v.ambiguity_bound k (lists n le)).trans h)
  refine (sum_le_sum (s := univ) (fun n _ => step n)).trans ?_
  simp [div_eq_mul_inv]

theorem unique_pin (good : v.ambiguity b z = 0) {x y : Table F m b}
    (hx : x ∈ v.candidates .start) (hy : y ∈ v.candidates .start)
    (eq : probe z x = probe z y) : x = y := by
  by_contra ne
  have sub : {x,y} ⊆ v.candidates .start := insert_subset hx (singleton_subset_iff.mpr hy)
  have bound := fiber_bound (probe z) sub (by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl) _ (rfl|rfl) <;> first | rfl | exact eq | exact eq.symm)
  have step : collisions (v.candidates .start) (probe z) ≤ v.ambiguity b z :=
    single_le_sum (f := fun p : Path F b b =>
      collisions (v.candidates p) (probe (p.project ∘ z)))
      (fun _ _ => Nat.zero_le _) (mem_univ (Path.start (F := F) (b := b)))
  simpa [ne, good] using bound.trans step

/-- Simultaneous for every parent and every choice of child targets. -/
theorem inherited_pairs (p : Path F b (n+1)) (T : F → Finset (Table F m n))
    (sub : ∀ r, T r ⊆ v.candidates (p.push r))
    (same : ∀ r, ∀ x ∈ T r, ∀ y ∈ T r,
      probe ((p.push r).project ∘ z) x = probe ((p.push r).project ∘ z) y) :
    ∑ r, (T r).card.choose 2 ≤ v.ambiguity n z := by
  let c := fun q : Path F b n => collisions (v.candidates q) (probe (q.project ∘ z))
  have step (r : F) : (T r).card.choose 2 ≤ c (p.push r) :=
    fiber_bound _ (sub r) (same r)
  refine (sum_le_sum (s := univ) (fun r _ => step r)).trans ?_
  have inj : Function.Injective p.push := by intro r u eq; cases eq; rfl
  rw [← sum_image inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

end Drift.Binary.View
