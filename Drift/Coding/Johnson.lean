import Drift.Coding.RS
import Drift.Coding.ListBounds
import Mathlib.Analysis.Real.Sqrt

/-!
# Johnson List Size and Continuous Agreement-Mass Bounds

Imports the exact Johnson list bound from `Drift.Coding.ListBounds` and proves the continuous
agreement-mass bound `∑ h, agreementValue f A (I h).card ≤ n (A - d) / (A² - n d)`
for any code with pairwise intersection `≤ d` (in particular, interleaved Reed–Solomon
codes on partial received words with `d = k - 1`), plus the exact level-wise identity
`average_list_mass` for finite beyond-Johnson list certificates.
-/

namespace Drift.Coding

open Finset
open scoped BigOperators Classical

noncomputable section

variable {D H : Type*} [Fintype D]

/-- Pure real-algebra core of the continuous Johnson agreement-mass bound:
even when the list at floor `F ≥ √(nd)` is larger than the endpoint list at `A`,
total excess agreement `z - m F` is bounded by `(n (A - d) / (A² - n d)) (A - F)`. -/
theorem johnson_agreement_gain
    {n d s F A m z : ℝ} (hd : 0 ≤ d) (hdn : d ≤ n) (hs : 0 ≤ s)
    (hsq : s ^ 2 = n * d) (hF : s ≤ F) (hA : F < A) (hAn : A ≤ n)
    (hden : 0 < A ^ 2 - n * d)
    (cap : z ≤ m * A) (moment : z ^ 2 ≤ n * z + n * d * m * (m - 1)) :
    z - m * F ≤ (n * (A - d) / (A ^ 2 - n * d)) * (A - F) := by
  let x := n * (A - d) / (A ^ 2 - n * d)
  change z - m * F ≤ x * (A - F)
  have hpos : 0 ≤ A := by linarith
  have hn : 0 ≤ n := by linarith
  have hx : 1 ≤ x := by
    apply (le_div_iff₀ hden).2
    nlinarith [mul_nonneg hpos (sub_nonneg.mpr hAn)]
  have hxDen : x * (A ^ 2 - n * d) = n * (A - d) := div_mul_cancel₀ _ hden.ne'
  have upperRoot : n ≤ 2 * (A * x) := by
    apply le_of_mul_le_mul_right _ hden
    calc
      n * (A ^ 2 - n * d) ≤ 2 * A * (n * (A - d)) := by
        nlinarith [mul_nonneg hn (add_nonneg (sq_nonneg (A - d))
          (mul_nonneg hd (sub_nonneg.mpr hdn)))]
      _ = 2 * (A * x) * (A ^ 2 - n * d) := by rw [← hxDen]; ring
  by_cases small : m ≤ x
  · nlinarith [mul_le_mul_of_nonneg_right small (sub_nonneg.mpr hA.le)]
  have hxm : 0 ≤ m - x := by linarith
  have cross : (A * x) ^ 2 - n * (A * x) - s ^ 2 * x * (x - 1) = 0 := by
    rw [hsq]
    nlinarith [congrArg (fun u : ℝ => x * u) hxDen]
  have slope : s * (2 * x - 1) ≤ 2 * (A * x) - n := by
    have sqLe : (s * (2 * x - 1)) ^ 2 ≤ (2 * (A * x) - n) ^ 2 := by
      nlinarith [mul_nonneg hn (sub_nonneg.mpr hdn)]
    exact le_of_sq_le_sq sqLe (sub_nonneg.mpr upperRoot)
  let t := A * x + s * (m - x)
  have grow := mul_nonneg hs hxm
  have tLarge : n ≤ 2 * t := by dsimp [t]; linarith
  have above : 0 ≤ t ^ 2 - n * t - s ^ 2 * m * (m - 1) := by
    calc
      0 ≤ s * (m - x) * (2 * (A * x) - n - s * (2 * x - 1)) :=
        mul_nonneg grow (sub_nonneg.mpr slope)
      _ = t ^ 2 - n * t - s ^ 2 * m * (m - 1) := by dsimp [t]; nlinarith [cross]
  have hz : z ≤ t := by
    by_contra! large
    have diff := mul_pos (sub_pos.mpr large) (by linarith : 0 < z + t - n)
    rw [hsq] at above
    nlinarith
  dsimp [t] at hz
  nlinarith [mul_le_mul_of_nonneg_right hF hxm]

/-- **Continuous Johnson Agreement-Mass Bound:**
when `√(n d) ≤ f < A ≤ n`, the sum of `agreementValue f A (I h).card` over all codewords `h`
is at most the Johnson bound at the *upper* endpoint `A`: `n (A - d) / (A² - n d)`. -/
theorem johnson_mass [Fintype H] (I : H → Finset D) (f A d : ℕ) (hf : f < A)
    (ha : A ≤ Fintype.card D) (hd : d ≤ Fintype.card D)
    (floor : Real.sqrt ((Fintype.card D : ℝ) * d) ≤ f)
    (apart : ∀ h k, h ≠ k → (I h ∩ I k).card ≤ d) :
    (∑ h : H, agreementValue f A (I h).card) ≤
      (Fintype.card D : ℝ) * (A - d : ℝ) / ((A : ℝ) ^ 2 - (Fintype.card D : ℝ) * d) := by
  let L := univ.filter fun h => f < (I h).card
  let a := fun h => min A (I h).card
  let n : ℝ := Fintype.card D
  let m : ℝ := L.card
  let z := ∑ h ∈ L, (a h : ℝ)
  have moment := truncated_moment L I a d (fun h => min_le_right ..)
    (fun h _ k _ ne => apart h k ne)
  have cap : z ≤ m * A := by
    have le : z ≤ ∑ _ ∈ L, (A : ℝ) := sum_le_sum fun h _ => by exact_mod_cast min_le_left A (I h).card
    simpa [m] using le
  have hf' : (f : ℝ) < A := by exact_mod_cast hf
  have sq := Real.sq_sqrt (show 0 ≤ n * d by dsimp [n]; positivity)
  have root := Real.sqrt_nonneg (n * d)
  have den : 0 < (A : ℝ) ^ 2 - n * d := by nlinarith [sq, mul_self_lt_mul_self root (floor.trans_lt hf')]
  have endpoint := johnson_agreement_gain (n := n) (d := (d : ℝ)) (m := m)
    (by positivity) (by dsimp [n]; exact_mod_cast hd) root sq floor hf'
    (by dsimp [n]; exact_mod_cast ha) den cap moment
  have zeros (h : H) (hh : h ∉ L) : agreementValue f A (I h).card = 0 := by
    have le : (I h).card ≤ f := by simpa [L] using hh
    exact agreementValue_eq_zero_of_le le
  rw [← sum_subset (s₁ := L) (s₂ := univ) (subset_univ _) (fun h _ hh => zeros h hh)]
  have rew (h : H) (hh : h ∈ L) : agreementValue f A (I h).card = ((a h : ℝ) - f) / (A - f : ℝ) := by
    have le : f ≤ a h := le_min hf.le (mem_filter.mp hh).2.le
    simp [agreementValue, a, Nat.cast_sub le, Nat.cast_sub hf.le]
  rw [sum_congr rfl rew, ← sum_div, sum_sub_distrib]
  apply (div_le_iff₀ (sub_pos.mpr hf')).2
  simpa [n, m, z] using endpoint

/-- Exact level-wise decomposition of total agreement mass:
equals the average of list sizes over levels `j ∈ (f, A]` (also works below Johnson). -/
theorem average_list_mass [Fintype H] (f A : ℕ) (agree : H → ℕ) :
    (∑ h : H, agreementValue f A (agree h)) =
      (∑ j ∈ Ioc f A, ((univ.filter fun h : H => j ≤ agree h).card : ℝ)) / ((A - f : ℕ) : ℝ) := by
  have levels (h : H) : (Ioc f A).filter (fun j => j ≤ agree h) = Ioc f (min A (agree h)) := by
    ext j; simp [and_assoc]
  have each (h : H) : agreementValue f A (agree h) =
      (∑ j ∈ Ioc f A, if j ≤ agree h then (1 : ℝ) else 0) / ((A - f : ℕ) : ℝ) := by
    simp [agreementValue, levels]
  simp_rw [each]
  rw [← sum_div, sum_comm]
  congr 1; apply sum_congr rfl; intro j _; simp

/-- **Interleaved RS Continuous Johnson Mass Bound** directly on partial received words:
if `(k - 1) * |D| ≤ f²`, then `∑ h, agreementValue f A (agreeSet W (columns (rsEncoder pos k) m h)).card`
is at most `n (A - (k - 1)) / (A² - n (k - 1))`. -/
theorem rs_johnson_mass {F : Type*} [Field F] [Fintype F]
    (pos : D ↪ F) {k m f A : ℕ}
    (hf : f < A) (ha : A ≤ Fintype.card D) (hk : k - 1 ≤ Fintype.card D)
    (hfloor : Fintype.card D * (k - 1) ≤ f * f)
    (W : D → Option (Fin m → F)) :
    (∑ h : Fin m → Fin k → F,
        agreementValue f A (agreeSet W (columns (rsEncoder pos k) m h)).card) ≤
      (Fintype.card D : ℝ) * (A - (k - 1 : ℕ) : ℝ) /
        ((A : ℝ) ^ 2 - (Fintype.card D : ℝ) * (k - 1 : ℕ)) := by
  apply johnson_mass (fun h => agreeSet W (columns (rsEncoder pos k) m h)) f A (k - 1) hf ha hk
  · rw [Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg f, by
      have : ((Fintype.card D * (k - 1) : ℕ) : ℝ) ≤ ((f * f : ℕ) : ℝ) := by exact_mod_cast hfloor
      simpa [pow_two, Nat.cast_mul] using this⟩
  · intro h₁ h₂ hne
    exact rs_intersection pos W h₁ h₂ hne

end
end Drift.Coding
