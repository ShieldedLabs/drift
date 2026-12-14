module

public import library.Coding.Triples
public import library.Coding.Sampling
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity

@[expose] public section
/-! A shared probe bounds the total excess over every possible reply.
    A different maximizing candidate may be chosen at every scalar and reply. -/
noncomputable section
namespace DriftLab.Coding
open Finset
open scoped BigOperators Classical

variable {F M Y Z E : Type} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup Y] [Module F Y] [Fintype F] [Fintype M] [Fintype Y] [Fintype Z] [Fintype E]

def excess (B : ℝ) (g : F → M → ℝ) :=
  max 0 ((∑ r, univ.sup' univ_nonempty (g r)) - B)

/-- The bound retains the actual masses of candidates before the probe.
    Reply encodings can use either endpoints or intercept and slope. -/
theorem excess_bound (φ : Z → M →ₗ[F] Y) (reply : E ≃ Y × Y)
    (ω : F → M → ℝ) (g : Z → E → F → M → ℝ) {B ε : ℝ} (hb : 1 < B)
    (he : 0 ≤ ε) (zero : ∀ t ≠ 0, chance (fun z => φ z t = 0) ≤ ε)
    (pos : ∀ r h, 0 ≤ ω r h)
    (bounds : ∀ z e r h, 0 ≤ g z e r h ∧ g z e r h ≤ 1 ∧ g z e r h ≤ ω r h)
    (fit : ∀ z e r h, g z e r h ≠ 0 → (reply e).1 + r • (reply e).2 = φ z h)
    (line : ∀ z e u v, ∑ r, g z e r (u + r • v) ≤ B) :
    tripleFactor B * (𝔼 z, ∑ e, excess B (g z e)) ≤ ε * (∑ r, ∑ h, ω r h) ^ 3 := by
  let term (z : Z) (r : Three F) (h : Three M) :=
    if distinctScalars r ∧ discrepancy r h ≠ 0 ∧ φ z (discrepancy r h) = 0
    then pointWeight ω r h else 0
  have atProbe (z : Z) : tripleFactor B * (∑ e, excess B (g z e)) ≤ ∑ r, ∑ h, term z r h := by
    let f (p : Y × Y) := g z (reply.symm p)
    choose pick _ hp using fun p r => exists_mem_eq_sup' univ_nonempty (f p r)
    rw [← Fintype.sum_equiv reply.symm (fun p => excess B (f p)) _ (fun _ => rfl)]
    refine weighted_probe_at (φ z) pick (fun p r => univ.sup' univ_nonempty (f p r)) ω B hb
      (fun p r => (hp p r).symm ▸ (bounds z (reply.symm p) r (pick p r)).1)
      (fun p r => sup'_le _ _ fun h _ => (bounds _ _ _ _).2.1) pos
      (fun p r => (hp p r).le.trans (bounds _ _ _ _).2.2) ?_ ?_
    · intro p r nz
      rw [hp] at nz
      simpa using fit z (reply.symm p) r _ nz
    · intro p l
      apply le_trans _ (line z (reply.symm p) l.1 l.2)
      rw [sum_filter]
      apply sum_le_sum
      intro r _
      split
      · rename_i eq
        rw [hp, show l.1 + r • l.2 = pick p r from eq]
      · exact (bounds _ _ _ _).1
  rw [mul_expect]
  apply (expect_le_expect (s := univ) (fun z _ => atProbe z)).trans
  have each (r : Three F) (h : Three M) : (𝔼 z, term z r h) ≤ ε * pointWeight ω r h := by
    have nonneg : 0 ≤ pointWeight ω r h :=
      mul_nonneg (mul_nonneg (pos _ _) (pos _ _)) (pos _ _)
    by_cases geom : distinctScalars r ∧ discrepancy r h ≠ 0
    · apply le_trans _ (mul_le_mul_of_nonneg_right (zero _ geom.2) nonneg)
      rw [chance, expect_mul]
      refine expect_le_expect fun z _ => ?_
      unfold term
      split_ifs <;> simp <;> grind
    · have miss (z : Z) : term z r h = 0 := by
        unfold term
        split
        · exact (geom ⟨‹_ ∧ _ ∧ _›.1,‹_ ∧ _ ∧ _›.2.1⟩).elim
        · rfl
      simp only [miss, expect_const_zero]
      exact mul_nonneg he nonneg
  simp only [expect_sum_comm]
  apply (sum_le_sum (s := univ) fun r _ => sum_le_sum (s := univ) fun h _ => each r h).trans
  apply le_of_eq
  simp only [Fintype.sum_prod_type, pointWeight, ← mul_sum, ← sum_mul, pow_succ, pow_zero,
    one_mul, mul_assoc]

end DriftLab.Coding
