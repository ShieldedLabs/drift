import Drift.Coding.Triples
import Mathlib.Data.Finset.Powerset

/-!
# Claim Batching, PoW Grinding Tags, and Hypergeometric Query Openings

Proves the tight single-move coding bounds on partial received words:

1. **PoW grinding tags (`PoWTag`, `mean_passing_tag`):**
   an independent uniform grinding tag divides expected gain by `2^bits` (or `|Tag|`).
2. **Random claim batching (`batch_mass`, `batch_charge`):**
   combining two linear equations via uniform `λ : F` increases score in expectation by at
   most `childMass / |F| ≤ n (A - d) / ((A² - n d) |F|)`.
3. **Hypergeometric distinct-position queries (`OpeningSet D t`, `openPos`, `uniform_hit`):**
   sampling `t` distinct positions without replacement hits an agreement set `S` with exact
   probability `choose(|S|, t) / choose(|D|, t)`.
4. **Exact closed-form terminal opening bound (`remainingQueryError_bound`):**
   proves the unimodal maximizer `a* = min (A - 1) (max f (t * (A + 1) / (t + 1)))`
   gives the exact tight upper bound on `(1 - agreementValue f A a) * choose(a, t) / choose(n, t)`
   for every `a : ℕ`.
-/

namespace Drift.Coding

open Finset Drift.Core
open scoped BigOperators Classical

noncomputable section

/-! ## 1. PoW grinding tags -/

/-- A `bits`-bit proof-of-work grinding tag (`Fin (2 ^ bits)`). -/
abbrev PoWTag (bits : ℕ) := Fin (2 ^ bits)

theorem card_powTag (bits : ℕ) : Fintype.card (PoWTag bits) = 2 ^ bits :=
  Fintype.card_fin (2 ^ bits)

instance instNonemptyPoWTag (bits : ℕ) : Nonempty (PoWTag bits) :=
  ⟨⟨0, Nat.two_pow_pos bits⟩⟩

/-- An independent uniform grinding tag divides expected gain by `|Tag|`. -/
theorem mean_passing_tag {Tag X : Type} [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    [Fintype X] [Nonempty X] (pass : Tag) (gain : X → ℝ) :
    (Draw.uniform (Tag × X)).mean (fun o => if o.1 = pass then gain o.2 else 0) =
      (Draw.uniform X).mean gain / (Fintype.card Tag : ℝ) := by
  have byTag (t : Tag) :
      (∑ x : X, if t = pass then gain x else 0) = if t = pass then ∑ x, gain x else 0 := by
    by_cases h : t = pass <;> simp [h]
  simp only [Draw.mean_uniform, Fintype.sum_prod_type, byTag, Fintype.card_prod, Nat.cast_mul]
  simp [div_div, mul_comm]

theorem mean_passing_powTag {X : Type} [Fintype X] [Nonempty X]
    (bits : ℕ) (gain : X → ℝ) :
    (Draw.uniform (PoWTag bits × X)).mean (fun o => if o.1.val = 0 then gain o.2 else 0) =
      (Draw.uniform X).mean gain / ((2 ^ bits : ℕ) : ℝ) := by
  trans (Draw.uniform (PoWTag bits × X)).mean
      (fun o => if o.1 = (0 : PoWTag bits) then gain o.2 else 0)
  · refine (Draw.uniform (PoWTag bits × X)).mean_congr fun o _ => ?_
    by_cases h : o.1 = (0 : PoWTag bits)
    · rw [h]; simp
    · have hv : o.1.val ≠ 0 := fun hv0 => h (Fin.ext hv0)
      simp [h, hv]
  · rw [mean_passing_tag (0 : PoWTag bits) gain, card_powTag]

/-! ## 2. Random linear claim batching -/

theorem selection_gain {H : Type*} [Fintype H] (f A : ℕ) (after : Finset H)
    (agree : H → ℕ) (before : ℝ) (hb : 0 ≤ before) :
    max (agreementValue f A (after.sup agree) - before) 0 ≤
      ∑ h ∈ after, max (agreementValue f A (agree h) - before) 0 := by
  by_cases ne : after.Nonempty
  · obtain ⟨h, hh, heq⟩ := after.exists_mem_eq_sup ne agree
    rw [heq]
    exact single_le_sum (f := fun i => max (agreementValue f A (agree i) - before) 0)
      (fun i _ => le_max_right _ 0) hh
  · simp [not_nonempty_iff_eq_empty.mp ne, agreementValue, hb]

theorem one_batch_weight {F : Type*} [Field F] [Fintype F] (x y : F)
    (falseClaim : ¬ (x = 0 ∧ y = 0)) :
    (univ.filter fun a : F => x + a * y = 0).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have first := (mem_filter.mp ha).2
  have second := (mem_filter.mp hb).2
  by_cases hy : y = 0
  · exact (falseClaim ⟨by simpa [hy] using first, hy⟩).elim
  exact mul_right_cancel₀ hy (add_left_cancel (first.trans second.symm))

/-- Expected positive score gain from randomly batching two linear checks `X h = 0` and
`Y h = 0` via uniform `a : F` is bounded by the failing candidates' agreement mass over `|F|`. -/
theorem batch_mass {F H : Type} [Field F] [Fintype F] [Fintype H]
    (f A : ℕ) (agree : H → ℕ) (X Y : H → F) :
    let allGood := univ.filter fun h => X h = 0 ∧ Y h = 0
    let combined := fun a : F => univ.filter fun h => X h + a * Y h = 0
    (Draw.uniform F).mean (fun a =>
      max (agreementValue f A ((combined a).sup agree) -
        agreementValue f A (allGood.sup agree)) 0) ≤
      (∑ h ∈ univ.filter (fun h => ¬ (X h = 0 ∧ Y h = 0)), agreementValue f A (agree h)) /
        (Fintype.card F : ℝ) := by
  intro allGood combined
  let v := agreementValue f A
  let b := v (allGood.sup agree)
  have nonneg := agreementValue_nonneg f A
  have fixed (h : H) :
      (∑ a : F, if h ∈ combined a then max (v (agree h) - b) 0 else 0) ≤
        if ¬ (X h = 0 ∧ Y h = 0) then v (agree h) else 0 := by
    by_cases ok : X h = 0 ∧ Y h = 0
    · have mem : h ∈ allGood := mem_filter.mpr ⟨mem_univ _, ok⟩
      have le : v (agree h) ≤ b := agreementValue_mono f A (le_sup mem)
      simp [ok, max_eq_right (sub_nonpos.mpr le)]
    · have one := one_batch_weight (X h) (Y h) ok
      have gain : max (v (agree h) - b) 0 ≤ v (agree h) :=
        max_le (sub_le_self _ (nonneg _)) (nonneg _)
      simp only [ok, not_false_eq_true, ↓reduceIte]
      simp only [combined, mem_filter, mem_univ, true_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      calc
        ((univ.filter fun a : F => X h + a * Y h = 0).card : ℝ) * max (v (agree h) - b) 0
            ≤ (1 : ℝ) * max (v (agree h) - b) 0 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast one) (le_max_right _ _)
        _ ≤ v (agree h) := by simpa using gain
  rw [Draw.mean_uniform]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    ∑ a : F, max (v ((combined a).sup agree) - b) 0
        ≤ ∑ a : F, ∑ h ∈ combined a, max (v (agree h) - b) 0 :=
          sum_le_sum fun a _ => selection_gain f A _ agree _ (nonneg _)
    _ = ∑ h : H, ∑ a : F, if h ∈ combined a then max (v (agree h) - b) 0 else 0 := by
          rw [sum_comm]
          apply sum_congr rfl; intro a _
          simp
    _ ≤ _ := by simpa only [sum_filter] using sum_le_sum fun h (_ : h ∈ (univ : Finset H)) => fixed h

/-- Batched linear claim combining `X h = 0` and `Y h = c` with weight `a : F`. -/
def batchClaims {F M : Type*} [Field F] (X Y : M → F) (c a : F) : Finset (Claim F M) :=
  {(a * c, fun h => X h + a * Y h)}

namespace FoldSetup

variable {F D α M Z Msg : Type} [Field F] [Fintype F] [Fintype D] [Fintype M]
  [AddCommGroup α] [Module F α] [AddCommGroup M] [Module F M]
variable (S : FoldSetup F D α M Z Msg)

/-- Child score after randomly batching the sumcheck residual and OOD check with weight `a`. -/
def batchScore (g : Msg) (z : Z) (p : F × F) (r a : F) : ℝ :=
  score S.f S.A S.enc (foldPartial r S.W)
    (batchClaims (S.residual g r) (fun h => S.probe z h) (p.1 + r * p.2) a)

/-- Total agreement mass in the folded child word `foldPartial r S.W`. -/
def childMass (r : F) : ℝ :=
  ∑ h : M, agreementValue S.f S.A (agreeSet (foldPartial r S.W) (S.enc h)).card

/-- **Exact Batching Charge:**
`𝔼_{a ~ F}[max(batchScore - foldScore, 0)] ≤ childMass r / |F|`. -/
theorem batch_charge (g : Msg) (z : Z) (p : F × F) (r : F) :
    (Draw.uniform F).mean (fun a => max (S.batchScore g z p r a - S.foldScore g z p r) 0) ≤
      S.childMass r / (Fintype.card F : ℝ) := by
  let agree := fun h : M => (agreeSet (foldPartial r S.W) (S.enc h)).card
  let X := S.residual g r
  let Y := fun h : M => S.probe z h - (p.1 + r * p.2)
  have charge := batch_mass S.f S.A agree X Y
  have target (a : F) : (univ.filter fun h : M => X h + a * Y h = 0) =
      univ.filter (Satisfies (batchClaims (S.residual g r) (fun h => S.probe z h) (p.1 + r * p.2) a)) := by
    ext h
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [X, Y, Satisfies, batchClaims, mul_sub, ← add_sub_assoc, sub_eq_zero]
  have source : (univ.filter fun h : M => X h = 0 ∧ Y h = 0) =
      univ.filter (Satisfies (S.foldClaims g z p r)) := by
    ext h
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [X, Y, Satisfies, FoldSetup.foldClaims, sub_eq_zero]
  dsimp only at charge
  simp_rw [target, source] at charge
  apply charge.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun h _ _ => agreementValue_nonneg _ _ _

end FoldSetup

/-! ## 3. Hypergeometric distinct-position openings -/

/-- A `t`-element subset of evaluation domain `D` (distinct query positions without replacement). -/
abbrev OpeningSet (D : Type*) (t : ℕ) := {S : Finset D // S.card = t}

theorem card_openingSet (D : Type*) [Fintype D] (t : ℕ) :
    Fintype.card (OpeningSet D t) = (Fintype.card D).choose t := by
  have h : (univ : Finset (OpeningSet D t)).card = (powersetCard t (univ : Finset D)).card := by
    apply card_bij (fun S _ => S.val)
    · intro S _; exact mem_powersetCard.mpr ⟨subset_univ _, S.property⟩
    · intro S₁ _ S₂ _ h; exact Subtype.ext h
    · intro T hT
      have ⟨_, hcard⟩ := mem_powersetCard.mp hT
      exact ⟨⟨T, hcard⟩, mem_univ _, rfl⟩
  rw [← card_univ, h, card_powersetCard, card_univ]

theorem nonempty_openingSet {D : Type*} [Fintype D] {t : ℕ} (ht : t ≤ Fintype.card D) :
    Nonempty (OpeningSet D t) := by
  obtain ⟨S, _, hcard⟩ := exists_subset_card_eq (s := (univ : Finset D)) (by simpa using ht)
  exact ⟨⟨S, hcard⟩⟩

/-- Canonical enumeration of the `t` distinct elements of an `OpeningSet D t`. -/
def openPos {D : Type*} {t : ℕ} (I : OpeningSet D t) : Fin t → D :=
  fun j => ((I.val.equivFinOfCardEq I.property).symm j).val

theorem openPos_mem {D : Type*} {t : ℕ} (I : OpeningSet D t) (j : Fin t) :
    openPos I j ∈ I.val :=
  ((I.val.equivFinOfCardEq I.property).symm j).property

theorem openPos_injective {D : Type*} {t : ℕ} (I : OpeningSet D t) :
    Function.Injective (openPos I) := by
  intro j₁ j₂ heq
  exact (I.val.equivFinOfCardEq I.property).symm.injective (Subtype.ext heq)

theorem mem_iff_exists_openPos {D : Type*} {t : ℕ} (I : OpeningSet D t) (x : D) :
    x ∈ I.val ↔ ∃ j : Fin t, openPos I j = x := by
  constructor
  · intro hx
    refine ⟨I.val.equivFinOfCardEq I.property ⟨x, hx⟩, ?_⟩
    simp [openPos]
  · rintro ⟨j, rfl⟩
    exact openPos_mem I j

/-- Probability that query outcome `o ~ d` lands entirely inside agreement set `S`. -/
def hit {D Ω : Type*} (d : Draw Ω) (positions : Ω → Finset D) (S : Finset D) : ℝ :=
  d.prob (fun o => positions o ⊆ S)

/-- Exact positive score gain for a terminal check on a fixed witness with score `v ∈ [0, 1]`. -/
theorem fixed_opening {D Ω : Type*} (d : Draw Ω) (positions : Ω → Finset D)
    (S : Finset D) (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    d.mean (fun o => max ((if positions o ⊆ S then 1 else 0) - v) 0) =
      (1 - v) * hit d positions S := by
  unfold hit Draw.prob
  rw [← d.mean_scale]
  apply d.mean_congr; intro o _
  by_cases pass : positions o ⊆ S <;> simp [pass, max_eq_left (sub_nonneg.mpr h1), h0]

/-- **Exact Hypergeometric Hit Probability** for uniform `t`-subsets without replacement. -/
theorem uniform_hit {D : Type} [Fintype D] (t : ℕ) [Nonempty (OpeningSet D t)] (S : Finset D) :
    hit (Draw.uniform (OpeningSet D t)) Subtype.val S =
      (S.card.choose t : ℝ) / ((Fintype.card D).choose t : ℝ) := by
  unfold hit Draw.prob
  rw [Draw.mean_uniform, card_openingSet]
  have hcnt : (univ.filter fun o : OpeningSet D t => o.val ⊆ S).card = S.card.choose t := by
    rw [← card_powersetCard (n := t) (s := S)]
    apply card_bij (fun o _ => o.val)
    · intro o ho; exact mem_powersetCard.mpr ⟨(mem_filter.mp ho).2, o.property⟩
    · intro o₁ _ o₂ _ h; exact Subtype.ext h
    · intro T hT
      have ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
      exact ⟨⟨T, hcard⟩, mem_filter.mpr ⟨mem_univ _, hsub⟩, rfl⟩
  congr 1
  calc
    _ = ∑ o ∈ univ.filter (fun o : OpeningSet D t => o.val ⊆ S), (1 : ℝ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro o _
            by_cases ho : o.val ⊆ S <;> simp [ho]
    _ = ((univ.filter fun o : OpeningSet D t => o.val ⊆ S).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (S.card.choose t : ℝ) := by exact_mod_cast hcnt

/-! ## 4. Exact closed-form unimodal maximization of `(1 - agreementValue f A a) * choose(a, t) / choose(n, t)` -/

/-- Exact integer maximizer of `(A - a) * choose(a, t)` over `a ∈ [f, A - 1]`. -/
def queryMaximizer (f A t : ℕ) : ℕ :=
  min (A - 1) (max f (t * (A + 1) / (t + 1)))

/-- Exact computable rational terminal opening error
`((A - a*) * choose(a*, t)) / ((A - f) * choose(n, t))`. -/
def remainingQueryErrorQ (n f A t : ℕ) : ℚ :=
  let a := queryMaximizer f A t
  (((A - a) * a.choose t : ℕ) : ℚ) / (((A - f) * n.choose t : ℕ) : ℚ)

theorem remainingQueryErrorQ_nonneg (n f A t : ℕ) :
    (0 : ℝ) ≤ (remainingQueryErrorQ n f A t : ℝ) := by
  unfold remainingQueryErrorQ
  positivity

private theorem choose_step_identity (a t : ℕ) :
    (a + 1 - t) * (a + 1).choose t = (a + 1) * a.choose t := by
  by_cases h : t ≤ a
  · have h2 : (a + 1).choose t * (a + 1 - t) = (a + 1) * a.choose t := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (show t ≤ a + 1 by omega)
      have hmul' := Nat.choose_mul_factorial_mul_factorial h
      have hfa : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
      have hfs : (a + 1 - t).factorial = (a + 1 - t) * (a - t).factorial := by
        have : a + 1 - t = (a - t) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have hpos : 0 < t.factorial * (a - t).factorial :=
        Nat.mul_pos (Nat.factorial_pos t) (Nat.factorial_pos (a - t))
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc
        (a + 1).choose t * (a + 1 - t) * (t.factorial * (a - t).factorial)
            = (a + 1).choose t * t.factorial * ((a + 1 - t) * (a - t).factorial) := by ring
        _ = (a + 1).choose t * t.factorial * (a + 1 - t).factorial := by rw [hfs]
        _ = (a + 1).factorial := hmul
        _ = (a + 1) * a.factorial := hfa
        _ = (a + 1) * (a.choose t * t.factorial * (a - t).factorial) := by rw [hmul']
        _ = (a + 1) * a.choose t * (t.factorial * (a - t).factorial) := by ring
    rw [Nat.mul_comm, h2]
  · have hgt : a < t := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.mul_zero]
    by_cases heq : a + 1 = t
    · simp [heq]
    · have hgt' : a + 1 < t := by omega
      rw [Nat.choose_eq_zero_of_lt hgt', Nat.mul_zero]

private theorem query_obj_step_le {A t a : ℕ} (ha : a + 1 ≤ A)
    (hstep : a + 1 ≤ t * (A + 1) / (t + 1)) :
    (A - a) * a.choose t ≤ (A - (a + 1)) * (a + 1).choose t := by
  by_cases hlt : a < t
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.mul_zero]; exact Nat.zero_le _
  have hta : t ≤ a := by omega
  have hpos : 0 < a + 1 - t := by omega
  have hdiv : (t + 1) * (a + 1) ≤ t * (A + 1) := by
    have := (Nat.le_div_iff_mul_le (Nat.succ_pos t)).mp hstep
    linarith
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    (a + 1 - t) * ((A - a) * a.choose t)
        = (A - a) * (a + 1 - t) * a.choose t := by ring
    _ ≤ (A - (a + 1)) * (a + 1) * a.choose t := by
          apply Nat.mul_le_mul_right
          zify [show a ≤ A by omega, show a + 1 ≤ A by omega, show t ≤ a + 1 by omega]
          nlinarith
    _ = (A - (a + 1)) * ((a + 1) * a.choose t) := by ring
    _ = (A - (a + 1)) * ((a + 1 - t) * (a + 1).choose t) := by rw [← choose_step_identity]
    _ = (a + 1 - t) * ((A - (a + 1)) * (a + 1).choose t) := by ring

private theorem query_obj_step_ge {A t a : ℕ} (ha : a + 1 ≤ A)
    (hstep : t * (A + 1) / (t + 1) ≤ a) :
    (A - (a + 1)) * (a + 1).choose t ≤ (A - a) * a.choose t := by
  by_cases hlt : a + 1 < t
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.mul_zero]; exact Nat.zero_le _
  by_cases heq : a + 1 = t
  · have hdiv : t * (A + 1) < (t + 1) * (a + 1) := by
      have := (Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mp (show t * (A + 1) / (t + 1) < a + 1 by omega)
      linarith
    rw [heq] at hdiv
    have hAt : A < t := by nlinarith
    omega
  have hta : t ≤ a := by omega
  have hpos : 0 < a + 1 - t := by omega
  have hdiv : t * (A + 1) < (t + 1) * (a + 1) := by
    have := (Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mp (show t * (A + 1) / (t + 1) < a + 1 by omega)
    linarith
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    (a + 1 - t) * ((A - (a + 1)) * (a + 1).choose t)
        = (A - (a + 1)) * ((a + 1 - t) * (a + 1).choose t) := by ring
    _ = (A - (a + 1)) * ((a + 1) * a.choose t) := by rw [choose_step_identity]
    _ = (A - (a + 1)) * (a + 1) * a.choose t := by ring
    _ ≤ (A - a) * (a + 1 - t) * a.choose t := by
          apply Nat.mul_le_mul_right
          zify [show a ≤ A by omega, show a + 1 ≤ A by omega, show t ≤ a + 1 by omega]
          nlinarith
    _ = (a + 1 - t) * ((A - a) * a.choose t) := by ring

private theorem query_obj_mono_left {A t : ℕ} :
    ∀ {a b : ℕ}, a ≤ b → b ≤ A → b ≤ t * (A + 1) / (t + 1) →
      (A - a) * a.choose t ≤ (A - b) * b.choose t := by
  intro a b hab
  induction hab with
  | refl => intro _ _; exact le_rfl
  | @step m hle ih =>
      intro hmA hmb
      exact (ih (by omega) (by omega)).trans (query_obj_step_le hmA hmb)

private theorem query_obj_anti_right {A t : ℕ} :
    ∀ {a b : ℕ}, a ≤ b → b ≤ A → t * (A + 1) / (t + 1) ≤ a →
      (A - b) * b.choose t ≤ (A - a) * a.choose t := by
  intro a b hab
  induction hab with
  | refl => intro _ _; exact le_rfl
  | @step m hle ih =>
      intro hmA hma
      exact (query_obj_step_ge hmA (hma.trans hle)).trans (ih (by omega) hma)

/-- **Exact Closed-Form Terminal Query Maximization Theorem:**
for EVERY agreement level `a : ℕ`,
`(1 - agreementValue f A a) * (choose(a, t) / choose(n, t)) ≤ remainingQueryErrorQ n f A t`. -/
theorem remainingQueryError_bound {n f A t : ℕ} (hfA : f < A) (htn : t ≤ n)
    (a : ℕ) :
    (1 - agreementValue f A a) * ((a.choose t : ℝ) / (n.choose t : ℝ)) ≤
      (remainingQueryErrorQ n f A t : ℝ) := by
  let aStar := queryMaximizer f A t
  have haStar_le_A : aStar ≤ A := by
    dsimp only [aStar, queryMaximizer]
    exact (min_le_left _ _).trans (Nat.sub_le A 1)
  have hobj : ∀ x, f ≤ x → x < A → (A - x) * x.choose t ≤ (A - aStar) * aStar.choose t := by
    intro x hfx hxA
    let a0 := t * (A + 1) / (t + 1)
    by_cases hle : x ≤ aStar
    · by_cases hfa0 : f ≤ a0
      · have haStar_le_a0 : aStar ≤ a0 := by
          dsimp only [aStar, queryMaximizer, a0]
          rw [max_eq_right hfa0]; exact min_le_right _ _
        exact query_obj_mono_left hle haStar_le_A haStar_le_a0
      · have haStar_eq_f : aStar = f := by
          dsimp only [aStar, queryMaximizer, a0]
          rw [max_eq_left (by omega : a0 ≤ f), min_eq_right (by omega : f ≤ A - 1)]
        have hxf : x = f := by omega
        rw [hxf, haStar_eq_f]
    · have hgt : aStar < x := by omega
      have ha0_le_aStar : a0 ≤ aStar := by
        have hlt1 : aStar < A - 1 := by omega
        dsimp only [aStar, queryMaximizer] at hlt1 ⊢
        have hmin : min (A - 1) (max f a0) = max f a0 := by omega
        rw [hmin]; exact le_max_right f a0
      exact query_obj_anti_right hgt.le hxA.le ha0_le_aStar
  have hAf_pos : (0 : ℝ) < ((A - f : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hfA)
  have hnt_pos : (0 : ℝ) < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htn)
  have hden_pos : (0 : ℝ) < (((A - f) * n.choose t : ℕ) : ℝ) := by
    push_cast; exact mul_pos hAf_pos hnt_pos
  have hrhs : (remainingQueryErrorQ n f A t : ℝ) =
      (((A - aStar) * aStar.choose t : ℕ) : ℝ) / (((A - f) * n.choose t : ℕ) : ℝ) := by
    unfold remainingQueryErrorQ; push_cast; rfl
  rw [hrhs]
  by_cases haA : A ≤ a
  · rw [agreementValue_eq_one_of_ge hfA haA, sub_self, zero_mul]
    positivity
  · have hltA : a < A := by omega
    by_cases haf : a ≤ f
    · rw [agreementValue_eq_zero_of_le haf, sub_zero, one_mul]
      have hch : a.choose t ≤ f.choose t := Nat.choose_le_choose t haf
      have htop : (A - f) * f.choose t ≤ (A - aStar) * aStar.choose t := hobj f le_rfl hfA
      rw [div_le_div_iff₀ hnt_pos hden_pos]
      have hnat : (A - f) * a.choose t ≤ (A - aStar) * aStar.choose t :=
        (Nat.mul_le_mul_left (A - f) hch).trans htop
      have hreal : (((A - f) * a.choose t : ℕ) : ℝ) ≤ (((A - aStar) * aStar.choose t : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal ⊢
      nlinarith
    · have hfa : f ≤ a := by omega
      have h1sub : 1 - agreementValue f A a = ((A - a : ℕ) : ℝ) / ((A - f : ℕ) : ℝ) := by
        unfold agreementValue
        rw [min_eq_right hltA.le, one_sub_div hAf_pos.ne']
        congr 1
        have hsub : (A - f) - (a - f) = A - a := by omega
        rw [← Nat.cast_sub (by omega : a - f ≤ A - f), hsub]
      rw [h1sub, div_mul_div_comm]
      have htop : ((A - a : ℕ) : ℝ) * (a.choose t : ℝ) ≤
          (((A - aStar) * aStar.choose t : ℕ) : ℝ) := by
        exact_mod_cast hobj a hfa hltA
      rw [show (((A - f) * n.choose t : ℕ) : ℝ) = ((A - f : ℕ) : ℝ) * (n.choose t : ℝ) by push_cast; rfl]
      exact div_le_div_of_nonneg_right htop (mul_nonneg hAf_pos.le hnt_pos.le)

end
end Drift.Coding
