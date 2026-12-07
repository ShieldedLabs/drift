import Drift.Core.Draw
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Fintype.BigOperators

/-!
# Running-Kernel Affine Cosets (`Drift.LinearZK.AffineCoset`)

Algebraic zero-knowledge engine over a finite field `F`, operating on uniform distributions
over affine cosets `c + V` of a vector space `R`:

1. **`uniformCoset c V`**: uniform `Draw R` on the affine coset `c + V` (`V : Submodule F R`).
2. **`linear_surjection_step`**: if `L : R →ₗ[F] Y` restricts to a surjection `V ↠ Y`, then
   sampling `r ← uniformCoset c V` and emitting `y = b + L r` is **identically distributed**
   to sampling `y ← Draw.uniform Y` first and then `r ← uniformCoset (c + s (y - (b + L c))) (V ⊓ ker L)`.
   Works inside ANY adaptive continuation `g : Y → R → ℝ`.
3. **`residual_nonvanishing_prob_le`**: if `E : R →ₗ[F] W` does not vanish identically on `V`
   (`∃ v ∈ V, E v ≠ 0`), then for EVERY fixed `base, guess : W`:
   `Pr_{r ← c + V}[base + E r = guess] ≤ 1 / |F|`
   (exact, independent of `dim V` — supports `+1` extra mask randomness with zero loss).
4. **`blockTriangular_surjective` & `linear_disintegrate_range`**: composes per-round surjective
   linear maps into upper block-triangular surjections and range disintegrations.
-/

namespace Drift.LinearZK

open Drift.Core Finset
open scoped BigOperators Classical

noncomputable section

variable {F : Type*} [Field F]

/-! ## 1. Uniform distribution on an affine coset `c + V` -/

/-- Uniform distribution on the affine coset `c + V` of a finite subspace `V ≤ R`. -/
def uniformCoset {R : Type*} [AddCommGroup R] [Module F R]
    (c : R) (V : Submodule F R) [Fintype V] : Draw R :=
  (Draw.uniform V).map (fun v => c + v.1)

@[simp] theorem mean_uniformCoset {R : Type*} [AddCommGroup R] [Module F R]
    (c : R) (V : Submodule F R) [Fintype V] (f : R → ℝ) :
    (uniformCoset c V).mean f = (Draw.uniform V).mean (fun v => f (c + v.1)) :=
  Draw.mean_map _ _ _

@[simp] theorem prob_uniformCoset {R : Type*} [AddCommGroup R] [Module F R]
    (c : R) (V : Submodule F R) [Fintype V] (P : R → Prop) :
    (uniformCoset c V).prob P = (Draw.uniform V).prob (fun v => P (c + v.1)) :=
  Draw.prob_map _ _ _

/-- Every element in the support of `uniformCoset c V` lies in `c + V`. -/
theorem mem_uniformCoset_support {R : Type*} [AddCommGroup R] [Module F R]
    {c : R} {V : Submodule F R} [Fintype V] {r : R}
    (hr : r ∈ (uniformCoset c V).support) : ∃ v ∈ V, r = c + v := by
  simp only [uniformCoset, Draw.map, Draw.bind, Draw.pure, Finset.mem_biUnion,
    Finset.mem_singleton] at hr
  rcases hr with ⟨v, _, rfl⟩
  exact ⟨v.1, v.2, rfl⟩

/-- `uniformCoset 0 ⊤` has the exact same expectation as `Draw.uniform R`. -/
theorem mean_uniformCoset_top {R : Type*} [AddCommGroup R] [Module F R]
    [Fintype R] [Fintype (⊤ : Submodule F R)] (f : R → ℝ) :
    (uniformCoset (0 : R) (⊤ : Submodule F R)).mean f = (Draw.uniform R).mean f := by
  let e : (⊤ : Submodule F R) ≃ R :=
    { toFun := fun v => v.1
      invFun := fun r => ⟨r, trivial⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [mean_uniformCoset, Draw.mean_uniform, Draw.mean_uniform, Fintype.card_congr e]
  congr 1
  refine Fintype.sum_equiv e _ _ fun v => ?_
  simp [e]

/-- Translating a coset representative by any vector `u ∈ V` preserves `uniformCoset c V`. -/
theorem mean_uniformCoset_shift {R : Type*} [AddCommGroup R] [Module F R]
    {c u : R} {V : Submodule F R} [Fintype V] (hu : u ∈ V) (f : R → ℝ) :
    (uniformCoset (c + u) V).mean f = (uniformCoset c V).mean f := by
  let e : V ≃ V :=
    { toFun := fun v => ⟨u + v.1, V.add_mem hu v.2⟩
      invFun := fun v => ⟨v.1 - u, V.sub_mem v.2 hu⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (add_sub_cancel_left u v)
      right_inv := fun ⟨v, _⟩ => Subtype.ext (add_sub_cancel u v) }
  rw [mean_uniformCoset, mean_uniformCoset, Draw.mean_uniform, Draw.mean_uniform]
  congr 1
  refine Fintype.sum_equiv e _ _ fun v => ?_
  simp [e, add_assoc]

/-! ## 2. Running-kernel linear surjection disintegration -/

/-- **Running-Kernel Step (`linear_surjection_step`):**
If `L : R →ₗ[F] Y` is surjective on `V` and `s : Y → R` is any right inverse into `V`,
then drawing `r ← uniformCoset c V` and publishing `y = b + L r` is **identically distributed** to:
1. drawing `y ← Draw.uniform Y` uniformly, and
2. drawing `r ← uniformCoset (c + s (y - (b + L c))) (V ⊓ LinearMap.ker L)`. -/
theorem linear_surjection_step {R Y : Type*}
    [AddCommGroup R] [Module F R] [AddCommGroup Y] [Module F Y]
    [Fintype Y] [Nonempty Y]
    (c : R) (V : Submodule F R) [Fintype V]
    (L : R →ₗ[F] Y) (b : Y)
    [Fintype (V ⊓ LinearMap.ker L : Submodule F R)]
    (s : Y → R) (hsV : ∀ y, s y ∈ V) (hsL : ∀ y, L (s y) = y)
    (g : Y → R → ℝ) :
    (uniformCoset c V).mean (fun r => g (b + L r) r) =
      (Draw.uniform Y).mean (fun y =>
        (uniformCoset (c + s (y - (b + L c))) (V ⊓ LinearMap.ker L)).mean (fun r => g y r)) := by
  let K : Submodule F R := V ⊓ LinearMap.ker L
  let e : Y × K ≃ V :=
    { toFun := fun p => ⟨s (p.1 - (b + L c)) + p.2.1, V.add_mem (hsV _) p.2.2.1⟩
      invFun := fun v =>
        (b + L c + L v.1,
          ⟨v.1 - s (L v.1),
            ⟨V.sub_mem v.2 (hsV _), by simp [LinearMap.mem_ker, map_sub, hsL]⟩⟩)
      left_inv := fun ⟨y, ⟨k, hkV, hkKer⟩⟩ => by
        have hk0 : L k = 0 := LinearMap.mem_ker.mp hkKer
        have hLval : L (s (y - (b + L c)) + k) = y - (b + L c) := by
          rw [map_add, hsL, hk0, add_zero]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · simp [hLval]
        · simp [hLval]
      right_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        simp [add_sub_cancel_left] }
  rw [mean_uniformCoset, Draw.mean_uniform]
  have hrhs : (Draw.uniform Y).mean (fun y =>
        (uniformCoset (c + s (y - (b + L c))) K).mean (fun r => g y r)) =
      (∑ p : Y × K, g p.1 (c + (s (p.1 - (b + L c)) + p.2.1))) /
        ((Fintype.card (Y × K) : ℕ) : ℝ) := by
    simp only [mean_uniformCoset, Draw.mean_uniform]
    rw [← Finset.sum_div, div_div, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
        mul_comm ((Fintype.card K : ℕ) : ℝ)]
    congr 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    rw [add_assoc]
  rw [hrhs, ← Fintype.card_congr e]
  congr 1
  refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
  have hk0 : L p.2.1 = 0 := LinearMap.mem_ker.mp p.2.2.2
  have hy : b + L (c + (s (p.1 - (b + L c)) + p.2.1)) = p.1 := by
    rw [map_add, map_add, hsL, hk0, add_zero, ← add_assoc, add_sub_cancel]
  simp only [e, Equiv.coe_fn_mk, hy]

/-- Existence form of `linear_surjection_step`: takes only `Function.Surjective (L.domRestrict V)`
and constructs the canonical right inverse `s` automatically. -/
theorem linear_surjection_step_exists {R Y : Type*}
    [AddCommGroup R] [Module F R] [AddCommGroup Y] [Module F Y]
    [Fintype Y] [Nonempty Y]
    (c : R) (V : Submodule F R) [Fintype V]
    (L : R →ₗ[F] Y) (b : Y)
    [Fintype (V ⊓ LinearMap.ker L : Submodule F R)]
    (hsurj : Function.Surjective (L.domRestrict V)) :
    ∃ nextCenter : Y → R,
      (∀ y, nextCenter y - c ∈ V ∧ b + L (nextCenter y) = y) ∧
      ∀ g : Y → R → ℝ,
        (uniformCoset c V).mean (fun r => g (b + L r) r) =
          (Draw.uniform Y).mean (fun y =>
            (uniformCoset (nextCenter y) (V ⊓ LinearMap.ker L)).mean (fun r => g y r)) := by
  let s : Y → R := fun y => (Classical.choose (hsurj y)).1
  have hsV : ∀ y, s y ∈ V := fun y => (Classical.choose (hsurj y)).2
  have hsL : ∀ y, L (s y) = y := fun y => Classical.choose_spec (hsurj y)
  refine ⟨fun y => c + s (y - (b + L c)), fun y => ⟨by simpa using hsV _, ?_⟩, fun g =>
    linear_surjection_step c V L b s hsV hsL g⟩
  rw [map_add, hsL, ← add_assoc, add_sub_cancel]

/-- **Top-level Surjective Disintegration (`linear_surjection_top`):**
From fresh uniform randomness `r ← Draw.uniform R`, any surjective linear map `L : R →ₗ[F] Y`
with offset `b : Y` splits identically into `y ← Draw.uniform Y` followed by
`r ← uniformCoset (s (y - b)) (LinearMap.ker L)`. -/
theorem linear_surjection_top {R Y : Type*}
    [AddCommGroup R] [Module F R] [AddCommGroup Y] [Module F Y]
    [Fintype R] [Fintype Y] [Nonempty Y]
    (L : R →ₗ[F] Y) (b : Y)
    [Fintype (LinearMap.ker L : Submodule F R)]
    (s : Y → R) (hsL : ∀ y, L (s y) = y)
    (g : Y → R → ℝ) :
    (Draw.uniform R).mean (fun r => g (b + L r) r) =
      (Draw.uniform Y).mean (fun y =>
        (uniformCoset (s (y - b)) (LinearMap.ker L)).mean (fun r => g y r)) := by
  let _ : Fintype (⊤ : Submodule F R) := inferInstance
  let _ : Fintype ((⊤ : Submodule F R) ⊓ LinearMap.ker L : Submodule F R) := inferInstance
  rw [← mean_uniformCoset_top (F := F) (R := R)]
  rw [linear_surjection_step (0 : R) (⊤ : Submodule F R) L b s (fun _ => trivial) hsL g]
  refine (Draw.uniform Y).mean_congr fun y _ => ?_
  have hker : (⊤ : Submodule F R) ⊓ LinearMap.ker L = LinearMap.ker L := top_inf_eq _
  simp only [map_zero, add_zero, zero_add]
  have hsub : ∀ (K₁ K₂ : Submodule F R) (i₁ : Fintype K₁) (i₂ : Fintype K₂) (hK : K₁ = K₂) (c₀ : R),
      @Draw.mean R (@uniformCoset F _ R _ _ c₀ K₁ i₁) (fun r => g y r) =
      @Draw.mean R (@uniformCoset F _ R _ _ c₀ K₂ i₂) (fun r => g y r) := by
    intro K₁ K₂ i₁ i₂ hK c₀
    subst hK
    cases Subsingleton.elim i₁ i₂
    rfl
  exact hsub _ _ _ _ hker (s (y - b))

/-- **Marginal Uniformity Corollary:** if `L|_V : V ↠ Y`, then `b + L r` is identically
uniform on `Y` under `r ← uniformCoset c V`. -/
theorem linear_surjection_marginal {R Y : Type*}
    [AddCommGroup R] [Module F R] [AddCommGroup Y] [Module F Y]
    [Fintype Y] [Nonempty Y]
    (c : R) (V : Submodule F R) [Fintype V]
    (L : R →ₗ[F] Y) (b : Y)
    (hsurj : Function.Surjective (L.domRestrict V))
    (f : Y → ℝ) :
    (uniformCoset c V).mean (fun r => f (b + L r)) = (Draw.uniform Y).mean f := by
  let _ : Fintype (V ⊓ LinearMap.ker L : Submodule F R) :=
    Fintype.ofInjective (fun k : (V ⊓ LinearMap.ker L : Submodule F R) => (⟨k.1, k.2.1⟩ : V))
      (fun _ _ h => Subtype.ext (congrArg (Subtype.val : V → R) h))
  obtain ⟨next, _, hstep⟩ := linear_surjection_step_exists c V L b hsurj
  simpa [Draw.mean_const] using hstep (fun y _ => f y)

/-! ## 3. Residual non-vanishing guessing bound (`≤ 1 / |F|`) -/

/-- **Residual Non-Vanishing Lemma (`residual_nonvanishing_prob_le`):**
Let `E : R →ₗ[F] W` be ANY `F`-linear map that does not vanish identically on `V`
(`∃ v ∈ V, E v ≠ 0`). Then for EVERY fixed offset `base : W` and EVERY fixed target
`guess : W`:
`Pr_{r ← uniformCoset c V} [base + E r = guess] ≤ 1 / |F|`. -/
theorem residual_nonvanishing_prob_le {R W : Type*} [Fintype F]
    [AddCommGroup R] [Module F R] [AddCommGroup W] [Module F W]
    (c : R) (V : Submodule F R) [Fintype V]
    (E : R →ₗ[F] W) (hne : ∃ v ∈ V, E v ≠ 0)
    (base guess : W) :
    (uniformCoset c V).prob (fun r => base + E r = guess) ≤ 1 / (Fintype.card F : ℝ) := by
  rcases hne with ⟨v₀, hv₀, hEv₀⟩
  have hshift : ∀ a : F,
      (uniformCoset c V).prob (fun r => base + E r = guess) =
        (uniformCoset c V).prob (fun r => base + E (r + a • v₀) = guess) := fun a => by
    unfold Draw.prob
    rw [← mean_uniformCoset_shift (c := c) (V := V) (V.smul_mem a hv₀)]
    simp only [mean_uniformCoset]
    refine (Draw.uniform V).mean_congr fun v _ => ?_
    have hadd : c + a • v₀ + v.1 = c + v.1 + a • v₀ := add_right_comm c (a • v₀) v.1
    rw [hadd]
  have havg : (uniformCoset c V).prob (fun r => base + E r = guess) =
      (uniformCoset c V).mean (fun r =>
        (Draw.uniform F).prob (fun a : F => base + E (r + a • v₀) = guess)) := by
    calc
      (uniformCoset c V).prob (fun r => base + E r = guess)
        = (Draw.uniform F).mean (fun _ => (uniformCoset c V).prob (fun r => base + E r = guess)) :=
          ((Draw.uniform F).mean_const _).symm
      _ = (Draw.uniform F).mean (fun a => (uniformCoset c V).prob (fun r => base + E (r + a • v₀) = guess)) :=
          (Draw.uniform F).mean_congr fun a _ => hshift a
      _ = (uniformCoset c V).mean (fun r =>
            (Draw.uniform F).prob (fun a : F => base + E (r + a • v₀) = guess)) := by
          unfold Draw.prob; exact Draw.mean_comm _ _ _
  rw [havg]
  refine ((uniformCoset c V).mean_mono fun r _ => ?_).trans ((uniformCoset c V).mean_const _).le
  unfold Draw.prob
  rw [Draw.mean_uniform]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hcard : (Finset.univ.filter (fun a : F => base + E (r + a • v₀) = guess)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ => ?_
    have e₁ : base + E r + a₁ • E v₀ = guess := by
      simpa [map_add, map_smul, add_assoc] using (Finset.mem_filter.mp ha₁).2
    have e₂ : base + E r + a₂ • E v₀ = guess := by
      simpa [map_add, map_smul, add_assoc] using (Finset.mem_filter.mp ha₂).2
    have hsmul : (a₁ - a₂) • E v₀ = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel (e₁.trans e₂.symm)
    by_contra hne
    have hinv : (a₁ - a₂)⁻¹ • ((a₁ - a₂) • E v₀) = 0 := by rw [hsmul, smul_zero]
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
    exact hEv₀ hinv
  calc
    ∑ a : F, (if base + E (r + a • v₀) = guess then (1 : ℝ) else 0)
      = ((Finset.univ.filter (fun a : F => base + E (r + a • v₀) = guess)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 1 := by exact_mod_cast hcard

/-! ## 4. Block-triangular surjectivity & linear range disintegration -/

theorem blockTriangular_surjective {V W U T : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U] [AddCommGroup T] [Module F T]
    (Φ : V →ₗ[F] W) (ψ : U →ₗ[F] W) (Θ : U →ₗ[F] T)
    (hΦ : Function.Surjective Φ) (hΘ : Function.Surjective Θ) :
    Function.Surjective (fun p : V × U => (Φ p.1 + ψ p.2, Θ p.2)) := by
  intro ⟨w, t⟩
  obtain ⟨u, hu⟩ := hΘ t
  obtain ⟨v, hv⟩ := hΦ (w - ψ u)
  exact ⟨(v, u), by simp [hv, hu]⟩

theorem linear_disintegrate_range {R Z : Type*}
    [AddCommGroup R] [Module F R] [AddCommGroup Z] [Module F Z]
    (c : R) (V : Submodule F R) [Fintype V]
    (M : R →ₗ[F] Z)
    [Fintype ↥(Submodule.map M V)]
    [Fintype ↥(V ⊓ LinearMap.ker M)] :
    ∃ nextCenter : ↥(Submodule.map M V) → R,
      (∀ u, nextCenter u - c ∈ V ∧ M (nextCenter u) = M c + u.1) ∧
      ∀ g : Z → R → ℝ,
        (uniformCoset c V).mean (fun r => g (M r) r) =
          (Draw.uniform ↥(Submodule.map M V)).mean (fun u =>
            (uniformCoset (nextCenter u) (V ⊓ LinearMap.ker M)).mean (fun r => g (M c + u.1) r)) := by
  let U : Submodule F Z := Submodule.map M V
  let K : Submodule F R := V ⊓ LinearMap.ker M
  have hsurj : ∀ u : U, ∃ v ∈ V, M v = u.1 := fun u => u.2
  let s : U → R := fun u => Classical.choose (hsurj u)
  have hsV : ∀ u : U, s u ∈ V := fun u => (Classical.choose_spec (hsurj u)).1
  have hsM : ∀ u : U, M (s u) = u.1 := fun u => (Classical.choose_spec (hsurj u)).2
  let e : U × K ≃ V :=
    { toFun := fun p => ⟨s p.1 + p.2.1, V.add_mem (hsV p.1) p.2.2.1⟩
      invFun := fun v =>
        (⟨M v.1, ⟨v.1, v.2, rfl⟩⟩,
          ⟨v.1 - s ⟨M v.1, ⟨v.1, v.2, rfl⟩⟩,
            ⟨V.sub_mem v.2 (hsV _), by simp [LinearMap.mem_ker, map_sub, hsM]⟩⟩)
      left_inv := fun ⟨u, ⟨k, hkV, hkKer⟩⟩ => by
        have hk0 : M k = 0 := LinearMap.mem_ker.mp hkKer
        have hMval : M (s u + k) = u.1 := by rw [map_add, hsM, hk0, add_zero]
        have hu : (⟨M (s u + k), ⟨s u + k, V.add_mem (hsV u) hkV, rfl⟩⟩ : U) = u :=
          Subtype.ext hMval
        refine Prod.ext hu (Subtype.ext ?_)
        simp only [hu, add_sub_cancel_left]
      right_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        simp }
  refine ⟨fun u => c + s u, fun u => ⟨by rw [add_sub_cancel_left]; exact hsV u, by rw [map_add, hsM]⟩, fun g => ?_⟩
  rw [mean_uniformCoset, Draw.mean_uniform]
  have hrhs : (Draw.uniform U).mean (fun u =>
        (uniformCoset (c + s u) K).mean (fun r => g (M c + u.1) r)) =
      (∑ p : U × K, g (M c + p.1.1) (c + (s p.1 + p.2.1))) /
        ((Fintype.card (U × K) : ℕ) : ℝ) := by
    simp only [mean_uniformCoset, Draw.mean_uniform]
    rw [← Finset.sum_div, div_div, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
        mul_comm ((Fintype.card K : ℕ) : ℝ)]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
    rw [add_assoc]
  rw [hrhs, ← Fintype.card_congr e]
  congr 1
  refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
  have hk0 : M p.2.1 = 0 := LinearMap.mem_ker.mp p.2.2.2
  have hMr : M (c + (s p.1 + p.2.1)) = M c + p.1.1 := by
    rw [map_add, map_add, hsM, hk0, add_zero]
  simp only [e, Equiv.coe_fn_mk, hMr]

theorem map_eq_of_mem_uniformCoset_ker {R Z : Type*}
    [AddCommGroup R] [Module F R] [AddCommGroup Z] [Module F Z]
    {c : R} {V : Submodule F R} {M : R →ₗ[F] Z}
    [Fintype (V ⊓ LinearMap.ker M : Submodule F R)]
    {r : R} (hr : r ∈ (uniformCoset c (V ⊓ LinearMap.ker M)).support) :
    M r = M c := by
  rcases mem_uniformCoset_support hr with ⟨v, hv, rfl⟩
  rw [map_add, LinearMap.mem_ker.mp hv.2, add_zero]

/-! ## 5. Block-Triangular OTP + Surjective Linear Disintegration (`triangular_surjection_top`) -/

/-- Product expectation identity for `Draw.uniform (A × B)`. -/
theorem uniform_prod_mean {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (h : A × B → ℝ) :
    (Draw.uniform (A × B)).mean h =
      (Draw.uniform A).mean (fun a => (Draw.uniform B).mean (fun b => h (a, b))) := by
  simp only [Draw.mean_uniform]
  rw [← Finset.sum_div, div_div, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
      mul_comm ((Fintype.card B : ℕ) : ℝ)]

/-- Product probability identity for `Draw.uniform (A × B)`. -/
theorem uniform_prod_prob {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (P : A × B → Prop) :
    (Draw.uniform (A × B)).prob P =
      (Draw.uniform A).mean (fun a => (Draw.uniform B).prob (fun b => P (a, b))) :=
  uniform_prod_mean _

/-- Fiber submodule `{0} × ker L ≤ Pads × R` for a block-triangular OTP + linear map. -/
def kerTri {Pads R Tr : Type*}
    [AddCommGroup Pads] [Module F Pads]
    [AddCommGroup R] [Module F R]
    [AddCommGroup Tr] [Module F Tr]
    (L : R →ₗ[F] Tr) : Submodule F (Pads × R) where
  carrier := {pr | pr.1 = 0 ∧ pr.2 ∈ LinearMap.ker L}
  add_mem' := by
    intro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    exact ⟨by simp [hu1, hv1], Submodule.add_mem _ hu2 hv2⟩
  zero_mem' := ⟨rfl, Submodule.zero_mem _⟩
  smul_mem' := by
    intro c u ⟨hu1, hu2⟩
    exact ⟨by simp [hu1], Submodule.smul_mem _ c hu2⟩

@[simp] theorem mem_kerTri {Pads R Tr : Type*}
    [AddCommGroup Pads] [Module F Pads]
    [AddCommGroup R] [Module F R]
    [AddCommGroup Tr] [Module F Tr]
    {L : R →ₗ[F] Tr} {pr : Pads × R} :
    pr ∈ kerTri L ↔ pr.1 = 0 ∧ pr.2 ∈ LinearMap.ker L :=
  Iff.rfl

/-- Canonical bijection `ker L ≃ {0} × ker L`. -/
def kerTriEquiv (Pads : Type*) {R Tr : Type*}
    [AddCommGroup Pads] [Module F Pads]
    [AddCommGroup R] [Module F R]
    [AddCommGroup Tr] [Module F Tr]
    (L : R →ₗ[F] Tr) :
    (LinearMap.ker L : Submodule F R) ≃ kerTri (Pads := Pads) L where
  toFun := fun v => ⟨(0, v.1), ⟨rfl, v.2⟩⟩
  invFun := fun w => ⟨w.1.2, w.2.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, hp, _⟩ => Subtype.ext (Prod.ext hp.symm rfl)

/-- Expectation over `uniformCoset (p₀, c₀) (kerTri L)` fixes the `Pads` coordinate at `p₀`
and averages the `R` coordinate over `uniformCoset c₀ (ker L)`. -/
theorem mean_uniformCoset_kerTri {Pads R Tr : Type*}
    [AddCommGroup Pads] [Module F Pads]
    [AddCommGroup R] [Module F R]
    [AddCommGroup Tr] [Module F Tr]
    (L : R →ₗ[F] Tr)
    [Fintype (LinearMap.ker L : Submodule F R)]
    [Fintype (kerTri (Pads := Pads) L)]
    (p₀ : Pads) (c₀ : R) (f : Pads × R → ℝ) :
    (uniformCoset (p₀, c₀) (kerTri (Pads := Pads) L)).mean f =
      (uniformCoset c₀ (LinearMap.ker L)).mean (fun r => f (p₀, r)) := by
  rw [mean_uniformCoset, mean_uniformCoset, Draw.mean_uniform, Draw.mean_uniform,
      ← Fintype.card_congr (kerTriEquiv Pads L)]
  congr 1
  refine (Fintype.sum_equiv (kerTriEquiv Pads L) _ _ fun v => ?_).symm
  simp [kerTriEquiv, Prod.mk_add_mk]

/-- Probability specialization of `mean_uniformCoset_kerTri`. -/
theorem prob_uniformCoset_kerTri {Pads R Tr : Type*}
    [AddCommGroup Pads] [Module F Pads]
    [AddCommGroup R] [Module F R]
    [AddCommGroup Tr] [Module F Tr]
    (L : R →ₗ[F] Tr)
    [Fintype (LinearMap.ker L : Submodule F R)]
    [Fintype (kerTri (Pads := Pads) L)]
    (p₀ : Pads) (c₀ : R) (P : Pads × R → Prop) :
    (uniformCoset (p₀, c₀) (kerTri (Pads := Pads) L)).prob P =
      (uniformCoset c₀ (LinearMap.ker L)).prob (fun r => P (p₀, r)) :=
  mean_uniformCoset_kerTri L p₀ c₀ _

/-- Every vector in `(ct - m₀, s ct (y - t₀ (ct - m₀))) + kerTri (L ct)` maps under
`pr ↦ (m₀ + pr.1, t₀ pr.1 + L (m₀ + pr.1) pr.2)` to `(ct, y)`. -/
theorem triangular_coset_eval {Pads R Tr : Type*}
    [AddCommGroup Pads] [Module F Pads]
    [AddCommGroup R] [Module F R]
    [AddCommGroup Tr] [Module F Tr]
    (m₀ : Pads) (t₀ : Pads → Tr)
    (L : Pads → R →ₗ[F] Tr)
    (s : Pads → Tr → R) (hsL : ∀ ct y, L ct (s ct y) = y)
    (cty : Pads × Tr) {v : Pads × R} (hv : v ∈ kerTri (Pads := Pads) (L cty.1)) :
    let c : Pads × R := (cty.1 - m₀, s cty.1 (cty.2 - t₀ (cty.1 - m₀)))
    (m₀ + (c + v).1, t₀ (c + v).1 + L (m₀ + (c + v).1) (c + v).2) = cty := by
  rcases hv with ⟨hv1, hv2⟩
  have h1 : (cty.1 - m₀, s cty.1 (cty.2 - t₀ (cty.1 - m₀))) + v =
      (cty.1 - m₀, s cty.1 (cty.2 - t₀ (cty.1 - m₀)) + v.2) := by
    ext <;> simp [hv1]
  dsimp only
  rw [h1]
  dsimp only
  have hm : m₀ + (cty.1 - m₀) = cty.1 := add_sub_cancel m₀ cty.1
  rw [hm, map_add, hsL, LinearMap.mem_ker.mp hv2, add_zero, add_sub_cancel]

/-- **Block-Triangular OTP + Surjective Linear Disintegration (`triangular_surjection_top`):**
Even when `t₀ : Pads → Tr` is **arbitrarily nonlinear** in the inner OTP pads `p : Pads`
(e.g., Beaver products `p_A · p_B` and Frobenius squares `p_{F,i}²`) and `L ct : R →ₗ[F] Tr`
depends on the public ciphertext `ct = m₀ + p`, drawing `(p, r) ← Draw.uniform (Pads × R)`
and publishing `(m₀ + p, t₀ p + L (m₀ + p) r)` is **identically distributed** to:
1. drawing `(ct, y) ← Draw.uniform (Pads × Tr)` uniformly, and
2. drawing `(p, r)` uniformly on the `F`-affine coset
   `(ct - m₀, s ct (y - t₀ (ct - m₀))) + ({0} × ker (L ct))`. -/
theorem triangular_surjection_top {Pads R Tr : Type*}
    [AddCommGroup Pads] [Module F Pads] [Fintype Pads]
    [AddCommGroup R] [Module F R] [Fintype R]
    [AddCommGroup Tr] [Module F Tr] [Fintype Tr]
    (m₀ : Pads) (t₀ : Pads → Tr)
    (L : Pads → R →ₗ[F] Tr)
    (s : Pads → Tr → R) (hsL : ∀ ct y, L ct (s ct y) = y)
    (g : Pads × Tr → Pads × R → ℝ) :
    (Draw.uniform (Pads × R)).mean (fun pr => g (m₀ + pr.1, t₀ pr.1 + L (m₀ + pr.1) pr.2) pr) =
      (Draw.uniform (Pads × Tr)).mean (fun cty =>
        (uniformCoset (cty.1 - m₀, s cty.1 (cty.2 - t₀ (cty.1 - m₀)))
          (kerTri (Pads := Pads) (L cty.1))).mean (fun pr => g cty pr)) := by
  rw [uniform_prod_mean, uniform_prod_mean]
  have hshift :
      (Draw.uniform Pads).mean (fun p =>
        (Draw.uniform R).mean (fun r => g (m₀ + p, t₀ p + L (m₀ + p) r) (p, r))) =
      (Draw.uniform Pads).mean (fun ct =>
        (Draw.uniform R).mean (fun r => g (ct, t₀ (ct - m₀) + L ct r) (ct - m₀, r))) := by
    let e : Pads ≃ Pads :=
      { toFun := fun p => m₀ + p
        invFun := fun ct => ct - m₀
        left_inv := fun p => add_sub_cancel_left m₀ p
        right_inv := fun ct => add_sub_cancel m₀ ct }
    rw [Draw.mean_uniform, Draw.mean_uniform]
    congr 1
    refine Fintype.sum_equiv e _ _ fun p => ?_
    simp [e, add_sub_cancel_left]
  rw [hshift]
  refine (Draw.uniform Pads).mean_congr fun ct _ => ?_
  rw [linear_surjection_top (L ct) (t₀ (ct - m₀)) (s ct) (hsL ct)
    (fun y r => g (ct, y) (ct - m₀, r))]
  refine (Draw.uniform Tr).mean_congr fun y _ => ?_
  exact (mean_uniformCoset_kerTri (L ct) (ct - m₀) (s ct (y - t₀ (ct - m₀)))
    (fun pr => g (ct, y) pr)).symm

/-- Standard additive one-time pad bijection `p ↦ m₀ + p`. -/
def otpEquiv {Pads : Type*} [AddCommGroup Pads] (m₀ : Pads) : Pads ≃ Pads where
  toFun p := m₀ + p
  invFun ct := ct - m₀
  left_inv p := add_sub_cancel_left m₀ p
  right_inv ct := add_sub_cancel m₀ ct

/-- Lower-triangular two-stage one-time pad bijection `(p₁, p₂) ↦ (m₁ + p₁, m₂ p₁ + p₂)`
(e.g., inner pads `p₁` followed by outer terminal-tail masks `p₂` whose wire shift `m₂ p₁`
depends on `p₁`). -/
def triangularOtpEquiv {P₁ P₂ : Type*} [AddCommGroup P₁] [AddCommGroup P₂]
    (m₁ : P₁) (m₂ : P₁ → P₂) : (P₁ × P₂) ≃ (P₁ × P₂) where
  toFun p := (m₁ + p.1, m₂ p.1 + p.2)
  invFun ct :=
    let p₁ := ct.1 - m₁
    (p₁, ct.2 - m₂ p₁)
  left_inv := fun ⟨p₁, p₂⟩ => by
    dsimp only
    have h1 : m₁ + p₁ - m₁ = p₁ := add_sub_cancel_left m₁ p₁
    rw [h1]
    exact Prod.ext rfl (add_sub_cancel_left (m₂ p₁) p₂)
  right_inv := fun ⟨ct₁, ct₂⟩ => by
    dsimp only
    exact Prod.ext (add_sub_cancel m₁ ct₁) (add_sub_cancel (m₂ (ct₁ - m₁)) ct₂)

theorem triangular_coset_eval_good {Pads R Tr : Type*}
    [AddCommGroup Pads] [Module F Pads]
    [AddCommGroup R] [Module F R]
    [AddCommGroup Tr] [Module F Tr]
    {GoodCt : Pads → Prop}
    (encPad : Pads ≃ Pads) (t₀ : Pads → Tr)
    (L : Pads → R →ₗ[F] Tr)
    (s : Pads → Tr → R) (hsL : ∀ ct, GoodCt ct → ∀ y, L ct (s ct y) = y)
    (cty : Pads × Tr) (hGood : GoodCt cty.1)
    {v : Pads × R} (hv : v ∈ kerTri (Pads := Pads) (L cty.1)) :
    let c : Pads × R := (encPad.symm cty.1, s cty.1 (cty.2 - t₀ (encPad.symm cty.1)))
    (encPad (c + v).1, t₀ (c + v).1 + L (encPad (c + v).1) (c + v).2) = cty := by
  rcases hv with ⟨hv1, hv2⟩
  have h1 : (encPad.symm cty.1, s cty.1 (cty.2 - t₀ (encPad.symm cty.1))) + v =
      (encPad.symm cty.1, s cty.1 (cty.2 - t₀ (encPad.symm cty.1)) + v.2) := by
    ext <;> simp [hv1]
  dsimp only
  rw [h1]
  dsimp only
  have hm : encPad (encPad.symm cty.1) = cty.1 := encPad.apply_symm_apply cty.1
  rw [hm, map_add, hsL cty.1 hGood, LinearMap.mem_ker.mp hv2, add_zero, add_sub_cancel]

/-- Ciphertext-conditioned generalization of `triangular_surjection_top`:
disintegrates `(p, r) ← Draw.uniform (Pads × R)` on fibers where `GoodCt (encPad p)` holds while
preserving the exact marginal on `¬ GoodCt ct`. -/
theorem triangular_surjection_good {Pads R Tr : Type*}
    [AddCommGroup Pads] [Module F Pads] [Fintype Pads]
    [AddCommGroup R] [Module F R] [Fintype R]
    [AddCommGroup Tr] [Module F Tr] [Fintype Tr]
    (GoodCt : Pads → Prop)
    (encPad : Pads ≃ Pads) (t₀ : Pads → Tr)
    (L : Pads → R →ₗ[F] Tr)
    (s : Pads → Tr → R) (hsL : ∀ ct, GoodCt ct → ∀ y, L ct (s ct y) = y)
    (g : Pads × Tr → Pads × R → ℝ)
    (f_bad : Pads × Tr → ℝ) :
    (Draw.uniform (Pads × R)).mean (fun pr =>
      let ct := encPad pr.1
      if GoodCt ct then g (ct, t₀ pr.1 + L ct pr.2) pr
      else (Draw.uniform Tr).mean (fun y => f_bad (ct, y))) =
    (Draw.uniform (Pads × Tr)).mean (fun cty =>
      if GoodCt cty.1 then
        (uniformCoset (encPad.symm cty.1, s cty.1 (cty.2 - t₀ (encPad.symm cty.1)))
          (kerTri (Pads := Pads) (L cty.1))).mean (fun pr => g cty pr)
      else f_bad cty) := by
  rw [uniform_prod_mean, uniform_prod_mean]
  have hshift :
      (Draw.uniform Pads).mean (fun p =>
        (Draw.uniform R).mean (fun r =>
          if GoodCt (encPad p) then g (encPad p, t₀ p + L (encPad p) r) (p, r)
          else (Draw.uniform Tr).mean (fun y => f_bad (encPad p, y)))) =
      (Draw.uniform Pads).mean (fun ct =>
        (Draw.uniform R).mean (fun r =>
          if GoodCt ct then g (ct, t₀ (encPad.symm ct) + L ct r) (encPad.symm ct, r)
          else (Draw.uniform Tr).mean (fun y => f_bad (ct, y)))) := by
    rw [Draw.mean_uniform, Draw.mean_uniform]
    congr 1
    refine Fintype.sum_equiv encPad _ _ fun p => ?_
    simp
  rw [hshift]
  refine (Draw.uniform Pads).mean_congr fun ct _ => ?_
  by_cases hG : GoodCt ct
  · simp only [hG, ↓reduceIte]
    rw [linear_surjection_top (L ct) (t₀ (encPad.symm ct)) (s ct) (hsL ct hG)
      (fun y r => g (ct, y) (encPad.symm ct, r))]
    refine (Draw.uniform Tr).mean_congr fun y _ => ?_
    exact (mean_uniformCoset_kerTri (L ct) (encPad.symm ct) (s ct (y - t₀ (encPad.symm ct)))
      (fun pr => g (ct, y) pr)).symm
  · simp only [hG, ↓reduceIte, Draw.mean_const]

theorem triangular_bad_prob_eq {Pads R : Type*}
    [Fintype Pads] [Nonempty Pads]
    [Fintype R] [Nonempty R]
    (P : Pads → Prop) (encPad : Pads ≃ Pads) :
    (Draw.uniform (Pads × R)).prob (fun pr => P (encPad pr.1)) =
      (Draw.uniform Pads).prob (fun ct => P ct) := by
  rw [uniform_prod_prob]
  have hconst : ∀ p : Pads,
      (Draw.uniform R).prob (fun _ : R => P (encPad p)) = if P (encPad p) then 1 else 0 :=
    fun p => (Draw.uniform R).mean_const _
  simp_rw [hconst]
  unfold Draw.prob
  rw [Draw.mean_uniform, Draw.mean_uniform]
  congr 1
  exact Fintype.sum_equiv encPad _ _ fun _ => rfl

end
end Drift.LinearZK
