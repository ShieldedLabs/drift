import Drift.LinearZK.MultiStage

/-!
# Causal Step-by-Step Bad-Tape Telescoping (`Drift.LinearZK.CausalTape`)

Eliminates flat-tape `IsIndepCoord` and `Function.update` non-interference proofs when discharging
`tapeDraw.prob (fun ρ => ¬ GoodTape x ρ) ≤ εBadTape` for `FiberMultiStageSpec`,
`ChainedMultiStageProto`, and `TriangularMultiStageProto`:

1. **Decidable Strict Prefix View (`tagLtBool`, `prefixView`):**
   Masks a tape `ρ : Tape s K Out` at tag `t` so only strictly earlier steps `tagLt t' t` are
   visible (`prefixView defaultOut t ρ`), guaranteeing strict causality by construction.
2. **Causal Conditional Telescoping (`tapeDraw_prob_bad_le_sum`):**
   Bounds `spec.tapeDraw.prob (fun ρ => ¬ GoodTape ρ) ≤ ∑ t : StageTag s K, ε t` whenever at each
   step `t`, **for any fixed prefix `ρ_prev` where all earlier steps `t' < t` succeeded**, the
   single 1D draw `y ~ (spec.stepKind t).outDraw` fails `StepGood t ρ_prev y` with probability
   `≤ ε t` — zero `Function.update` obligations in user proofs!
3. **One-Shot Causal Zero-Knowledge Entry Points:**
   `ChainedMultiStageProto.zeroKnowledge_of_causal` and
   `TriangularMultiStageProto.zeroKnowledge_of_causal`.
-/

namespace Drift.LinearZK

open Drift.Core Drift.Core.Chained Finset
open scoped BigOperators Classical

noncomputable section

/-! ## 1. Boolean `StageTag` Order & Strictly-Causal `prefixView` -/

/-- Boolean decision for `tagLt t₁ t₂` on `StageTag s K`. -/
def tagLtBool {s : ℕ} {K : Fin (s + 1) → ℕ} (t₁ t₂ : StageTag s K) : Bool :=
  decide (t₁.1.val < t₂.1.val) || (decide (t₁.1.val = t₂.1.val) && decide (t₁.2.val < t₂.2.val))

theorem tagLtBool_eq_true_iff {s : ℕ} {K : Fin (s + 1) → ℕ} (t₁ t₂ : StageTag s K) :
    tagLtBool t₁ t₂ = true ↔ tagLt t₁ t₂ := by
  simp [tagLtBool, tagLt]

theorem tagLt_trans {s : ℕ} {K : Fin (s + 1) → ℕ} {a b c : StageTag s K}
    (h₁ : tagLt a b) (h₂ : tagLt b c) : tagLt a c := by
  unfold tagLt at *
  omega

theorem tagLt_irrefl {s : ℕ} {K : Fin (s + 1) → ℕ} (t : StageTag s K) : ¬ tagLt t t := by
  unfold tagLt
  omega

/-- Strict prefix projection of `ρ : StageTag s K → Out` strictly before `t`
(replacing `t' ≥ t` with `defaultOut` so any predicate of `prefixView defaultOut t ρ` is
automatically causal at `t`!). -/
def prefixView {s : ℕ} {K : Fin (s + 1) → ℕ} {Out : Type}
    (defaultOut : Out) (t : StageTag s K) (ρ : StageTag s K → Out) : StageTag s K → Out :=
  fun t' => if tagLtBool t' t then ρ t' else defaultOut

theorem prefixView_congr {s : ℕ} {K : Fin (s + 1) → ℕ} {Out : Type}
    (defaultOut : Out) (t : StageTag s K) {ρ₁ ρ₂ : StageTag s K → Out}
    (h : ∀ t', tagLt t' t → ρ₁ t' = ρ₂ t') :
    prefixView defaultOut t ρ₁ = prefixView defaultOut t ρ₂ := by
  funext t'
  unfold prefixView
  by_cases hlt : tagLtBool t' t = true
  · simp [hlt, h t' ((tagLtBool_eq_true_iff t' t).mp hlt)]
  · simp [hlt]

@[simp] theorem prefixView_apply_of_lt {s : ℕ} {K : Fin (s + 1) → ℕ} {Out : Type}
    (defaultOut : Out) {t' t : StageTag s K} (hlt : tagLt t' t) (ρ : StageTag s K → Out) :
    prefixView defaultOut t ρ t' = ρ t' := by
  simp [prefixView, (tagLtBool_eq_true_iff t' t).mpr hlt]

/-! ## 2. Causal Step-by-Step Bad-Tape Telescoping on `tapeDraw` -/

section CausalTelescoping

variable {F : Type*} [Field F] [Fintype F]
  {Digest : Type} [Fintype Digest] [Nonempty Digest]
  {s : ℕ} {depth : Fin (s + 1) → ℕ} {Payload : Fin (s + 1) → Type}
  [∀ j, AddCommGroup (Payload j)] [∀ j, Module F (Payload j)]
  {K : Fin (s + 1) → ℕ}
  {Out Block : Type} {SQ : SqueezeSpec Digest Out}
  {R Tr X WireSt : Type} {W : X → Type}
  [AddCommGroup R] [Module F R] [Fintype R]
  [AddCommGroup Tr] [Module F Tr] [Fintype Tr]

/-- A step predicate `StepGood t ρ_prev y` is causal if it depends on `ρ_prev` strictly at `t' < t`. -/
def IsCausalStepPred {s : ℕ} {K : Fin (s + 1) → ℕ} {Out : Type}
    (StepGood : StageTag s K → (StageTag s K → Out) → Out → Prop) : Prop :=
  ∀ t ρ₁ ρ₂ y, (∀ t', tagLt t' t → ρ₁ t' = ρ₂ t') →
    (StepGood t ρ₁ y ↔ StepGood t ρ₂ y)

/-- Any predicate defined via `prefixView defaultOut t ρ_prev` is automatically `IsCausalStepPred`! -/
theorem isCausalStepPred_of_prefixView {s : ℕ} {K : Fin (s + 1) → ℕ} {Out : Type}
    (defaultOut : Out)
    (P : StageTag s K → (StageTag s K → Out) → Out → Prop) :
    IsCausalStepPred (fun t ρ_prev y => P t (prefixView defaultOut t ρ_prev) y) :=
  fun t _ _ y h => iff_of_eq (congrArg (fun ρ => P t ρ y) (prefixView_congr defaultOut t h))

private def BeforePos {s : ℕ} {K : Fin (s + 1) → ℕ} (j : ℕ) (m : ℕ) (t : StageTag s K) : Prop :=
  t.1.val < j ∨ (t.1.val = j ∧ t.2.val < m)

private def PrefixGoodBefore {s : ℕ} {K : Fin (s + 1) → ℕ} {Out : Type}
    (StepGood : StageTag s K → (StageTag s K → Out) → Out → Prop)
    (j m : ℕ) (ρ : StageTag s K → Out) : Prop :=
  ∀ t : StageTag s K, BeforePos j m t → StepGood t ρ (ρ t)

private theorem beforePos_of_tagLt {s : ℕ} {K : Fin (s + 1) → ℕ} {j m : ℕ}
    {t' t : StageTag s K} (h₁ : tagLt t' t) (h₂ : BeforePos j m t) :
    BeforePos j m t' := by
  unfold tagLt BeforePos at *
  omega

private theorem prefixGoodBefore_congr {s : ℕ} {K : Fin (s + 1) → ℕ} {Out : Type}
    {StepGood : StageTag s K → (StageTag s K → Out) → Out → Prop}
    (hcausal : IsCausalStepPred StepGood) {j m : ℕ}
    {ρ₁ ρ₂ : StageTag s K → Out}
    (heq : ∀ t, BeforePos j m t → ρ₁ t = ρ₂ t) :
    PrefixGoodBefore StepGood j m ρ₁ ↔ PrefixGoodBefore StepGood j m ρ₂ := by
  refine ⟨fun h t ht => ?_, fun h t ht => ?_⟩
  · have hiff := hcausal t ρ₁ ρ₂ (ρ₂ t) fun t' hlt => heq t' (beforePos_of_tagLt hlt ht)
    rw [← heq t ht] at hiff ⊢
    exact hiff.mp (h t ht)
  · have hiff := hcausal t ρ₁ ρ₂ (ρ₁ t) fun t' hlt => heq t' (beforePos_of_tagLt hlt ht)
    have h2 : StepGood t ρ₂ (ρ₁ t) := by rw [heq t ht]; exact h t ht
    exact hiff.mpr h2

private theorem stageTailDraw_prob_not_good_le
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    {StepGood : StageTag s K → (StageTag s K → Out) → Out → Prop}
    (hcausal : IsCausalStepPred StepGood)
    (ε : StageTag s K → ℝ) (hε_nn : ∀ t, 0 ≤ ε t)
    (hstep : ∀ (t : StageTag s K) (ρ_prev : StageTag s K → Out),
      (∀ t', tagLt t' t → StepGood t' ρ_prev (ρ_prev t')) →
      (spec.stepKind t).outDraw.prob (fun y => ¬ StepGood t ρ_prev y) ≤ ε t)
    (j : Fin (s + 1)) (m : ℕ) (hm : m ≤ K j)
    (ρ_acc : StageTag s K → Out)
    (hpref : PrefixGoodBefore StepGood j.val m ρ_acc) :
    (spec.stageTailDraw j m hm ρ_acc).prob
        (fun ρ => ¬ PrefixGoodBefore StepGood j.val (K j) ρ) ≤
      ∑ k : Fin (K j), if m ≤ k.val then ε ⟨j, k⟩ else 0 := by
  unfold FiberMultiStageSpec.stageTailDraw
  split_ifs with h
  · let t₀ : StageTag s K := ⟨j, ⟨m, h⟩⟩
    let tailSum : ℝ := ∑ k : Fin (K j), if m + 1 ≤ k.val then ε ⟨j, k⟩ else 0
    have htail_nn : 0 ≤ tailSum :=
      Finset.sum_nonneg fun k _ => by split_ifs; exact hε_nn _; exact le_rfl
    have hbind_le :
        ((spec.stepKind t₀).outDraw.bind fun y =>
          spec.stageTailDraw j (m + 1) h (Function.update ρ_acc t₀ y)).prob
          (fun ρ => ¬ PrefixGoodBefore StepGood j.val (K j) ρ) ≤
        (spec.stepKind t₀).outDraw.mean (fun y =>
          (if ¬ StepGood t₀ ρ_acc y then (1 : ℝ) else 0) + tailSum) := by
      unfold Draw.prob
      rw [Draw.mean_bind]
      refine (spec.stepKind t₀).outDraw.mean_mono fun y _ => ?_
      by_cases hy : StepGood t₀ ρ_acc y
      · simp only [hy, not_true_eq_false, ↓reduceIte, zero_add]
        let ρ₁ := Function.update ρ_acc t₀ y
        have hpref₁ : PrefixGoodBefore StepGood j.val (m + 1) ρ₁ := by
          intro t ht
          have hcase : BeforePos j.val m t ∨ t = t₀ := by
            rcases t with ⟨j', ⟨k', hk'⟩⟩
            unfold BeforePos at ht ⊢
            dsimp only at ht ⊢
            by_cases heq : j'.val = j.val ∧ k' = m
            · right
              rcases heq with ⟨hj', rfl⟩
              have hj_eq : j' = j := Fin.ext hj'
              subst hj_eq
              rfl
            · left; omega
          rcases hcase with hlt | rfl
          · have hne : ∀ t', BeforePos j.val m t' → ρ₁ t' = ρ_acc t' := by
              intro t' ht'
              refine Function.update_of_ne (fun heq => ?_) y ρ_acc
              subst heq
              unfold BeforePos at ht'
              dsimp only [t₀] at ht'
              omega
            exact ((prefixGoodBefore_congr hcausal hne).mpr hpref) t hlt
          · have hlt_eq : ∀ t', tagLt t' t₀ → ρ₁ t' = ρ_acc t' := by
              intro t' hlt'
              refine Function.update_of_ne (fun heq => ?_) y ρ_acc
              subst heq
              exact tagLt_irrefl t₀ hlt'
            have hy1 : ρ₁ t₀ = y := Function.update_self t₀ y ρ_acc
            rw [hy1]
            exact (hcausal t₀ ρ₁ ρ_acc y hlt_eq).mpr hy
        exact stageTailDraw_prob_not_good_le spec hcausal ε hε_nn hstep j (m + 1) h ρ₁ hpref₁
      · simp only [hy, not_false_eq_true, ↓reduceIte]
        have hp1 : (spec.stageTailDraw j (m + 1) h (Function.update ρ_acc t₀ y)).prob
            (fun ρ => ¬ PrefixGoodBefore StepGood j.val (K j) ρ) ≤ 1 :=
          Draw.prob_le_one _ _
        unfold Draw.prob at hp1
        linarith [hp1, htail_nn]
    have hmean_add :
        (spec.stepKind t₀).outDraw.mean (fun y =>
          (if ¬ StepGood t₀ ρ_acc y then (1 : ℝ) else 0) + tailSum) =
        (spec.stepKind t₀).outDraw.prob (fun y => ¬ StepGood t₀ ρ_acc y) + tailSum := by
      unfold Draw.prob
      rw [Draw.mean_add, Draw.mean_const]
      congr 1
      exact Draw.mean_congr _ fun _ _ => by split_ifs <;> first | rfl | contradiction
    have hlt_pref : ∀ t', tagLt t' t₀ → StepGood t' ρ_acc (ρ_acc t') := by
      intro t' hlt'
      exact hpref t' (by unfold tagLt at hlt'; unfold BeforePos; dsimp [t₀] at hlt'; exact hlt')
    have hstep₀ := hstep t₀ ρ_acc hlt_pref
    have hsum_split :
        ε t₀ + tailSum = ∑ k : Fin (K j), if m ≤ k.val then ε ⟨j, k⟩ else 0 := by
      have h0 : ε t₀ = ∑ k : Fin (K j), if k = ⟨m, h⟩ then ε ⟨j, k⟩ else 0 := by
        simp [t₀]
      rw [h0]
      dsimp only [tailSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val = m
      · have hkeq : k = ⟨m, h⟩ := Fin.ext hk
        subst hkeq
        simp
      · have hkne : k ≠ ⟨m, h⟩ := fun he => hk (congrArg Fin.val he)
        by_cases hle : m ≤ k.val
        · have hle1 : m + 1 ≤ k.val := by omega
          simp [hkne, hle, hle1]
        · have hnle1 : ¬ (m + 1 ≤ k.val) := by omega
          simp [hkne, hle, hnle1]
    linarith [hbind_le, hmean_add, hstep₀, hsum_split]
  · have hm_eq : m = K j := by omega
    subst hm_eq
    have hp0 : (Draw.pure ρ_acc).prob
        (fun ρ => ¬ PrefixGoodBefore StepGood j.val (K j) ρ) = 0 := by
      unfold Draw.prob
      simp [hpref]
    rw [hp0]
    exact Finset.sum_nonneg fun k _ => by split_ifs; exact hε_nn _; exact le_rfl
termination_by K j - m

private theorem stagesTailDraw_prob_not_good_le
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    {StepGood : StageTag s K → (StageTag s K → Out) → Out → Prop}
    (hcausal : IsCausalStepPred StepGood)
    (ε : StageTag s K → ℝ) (hε_nn : ∀ t, 0 ≤ ε t)
    (hstep : ∀ (t : StageTag s K) (ρ_prev : StageTag s K → Out),
      (∀ t', tagLt t' t → StepGood t' ρ_prev (ρ_prev t')) →
      (spec.stepKind t).outDraw.prob (fun y => ¬ StepGood t ρ_prev y) ≤ ε t)
    (j : ℕ) (hj : j ≤ s + 1)
    (ρ_acc : StageTag s K → Out)
    (hpref : PrefixGoodBefore StepGood j 0 ρ_acc) :
    (spec.stagesTailDraw j hj ρ_acc).prob
        (fun ρ => ¬ PrefixGoodBefore StepGood (s + 1) 0 ρ) ≤
      ∑ i : Fin (s + 1), if j ≤ i.val then ∑ k : Fin (K i), ε ⟨i, k⟩ else 0 := by
  unfold FiberMultiStageSpec.stagesTailDraw
  split_ifs with h
  · let jFin : Fin (s + 1) := ⟨j, h⟩
    let stgSum : ℝ := ∑ k : Fin (K jFin), ε ⟨jFin, k⟩
    let remSum : ℝ := ∑ i : Fin (s + 1), if j + 1 ≤ i.val then ∑ k : Fin (K i), ε ⟨i, k⟩ else 0
    have hrem_nn : 0 ≤ remSum := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · exact Finset.sum_nonneg fun k _ => hε_nn _
      · exact le_rfl
    have hbind_le :
        ((spec.stageTailDraw jFin 0 (Nat.zero_le _) ρ_acc).bind fun ρ₁ =>
          spec.stagesTailDraw (j + 1) h ρ₁).prob
          (fun ρ => ¬ PrefixGoodBefore StepGood (s + 1) 0 ρ) ≤
        (spec.stageTailDraw jFin 0 (Nat.zero_le _) ρ_acc).mean (fun ρ₁ =>
          (if ¬ PrefixGoodBefore StepGood j (K jFin) ρ₁ then (1 : ℝ) else 0) + remSum) := by
      unfold Draw.prob
      rw [Draw.mean_bind]
      refine (spec.stageTailDraw jFin 0 (Nat.zero_le _) ρ_acc).mean_mono fun ρ₁ _ => ?_
      by_cases h₁ : PrefixGoodBefore StepGood j (K jFin) ρ₁
      · simp only [h₁, not_true_eq_false, ↓reduceIte, zero_add]
        have hpref_next : PrefixGoodBefore StepGood (j + 1) 0 ρ₁ := by
          intro t ht
          refine h₁ t ?_
          unfold BeforePos at ht ⊢
          rcases ht with hlt | ⟨_, hk⟩
          · by_cases heq : t.1.val = j
            · right
              have hj_eq : t.1 = jFin := Fin.ext heq
              exact ⟨heq, hj_eq ▸ t.2.isLt⟩
            · left; omega
          · omega
        exact stagesTailDraw_prob_not_good_le spec hcausal ε hε_nn hstep (j + 1) h ρ₁ hpref_next
      · simp only [h₁, not_false_eq_true, ↓reduceIte]
        have hp1 : (spec.stagesTailDraw (j + 1) h ρ₁).prob
            (fun ρ => ¬ PrefixGoodBefore StepGood (s + 1) 0 ρ) ≤ 1 :=
          Draw.prob_le_one _ _
        unfold Draw.prob at hp1
        linarith [hp1, hrem_nn]
    have hmean_add :
        (spec.stageTailDraw jFin 0 (Nat.zero_le _) ρ_acc).mean (fun ρ₁ =>
          (if ¬ PrefixGoodBefore StepGood j (K jFin) ρ₁ then (1 : ℝ) else 0) + remSum) =
        (spec.stageTailDraw jFin 0 (Nat.zero_le _) ρ_acc).prob
          (fun ρ₁ => ¬ PrefixGoodBefore StepGood j (K jFin) ρ₁) + remSum := by
      unfold Draw.prob
      rw [Draw.mean_add, Draw.mean_const]
      congr 1
      exact Draw.mean_congr _ fun _ _ => by split_ifs <;> first | rfl | contradiction
    have hstg := stageTailDraw_prob_not_good_le spec hcausal ε hε_nn hstep jFin 0
      (Nat.zero_le _) ρ_acc hpref
    simp only [Nat.zero_le, ↓reduceIte] at hstg
    have hsum_split :
        stgSum + remSum =
          ∑ i : Fin (s + 1), if j ≤ i.val then ∑ k : Fin (K i), ε ⟨i, k⟩ else 0 := by
      have h0 : stgSum = ∑ i : Fin (s + 1),
          if i = ⟨j, h⟩ then ∑ k : Fin (K i), ε ⟨i, k⟩ else 0 := by
        simp [stgSum, jFin]
      rw [h0]
      dsimp only [remSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val = j
      · have hieq : i = ⟨j, h⟩ := Fin.ext hi
        subst hieq
        simp
      · have hine : i ≠ ⟨j, h⟩ := fun he => hi (congrArg Fin.val he)
        by_cases hle : j ≤ i.val
        · have hle1 : j + 1 ≤ i.val := by omega
          simp [hine, hle, hle1]
        · have hnle1 : ¬ (j + 1 ≤ i.val) := by omega
          simp [hine, hle, hnle1]
    have hstg' : (spec.stageTailDraw jFin 0 (Nat.zero_le _) ρ_acc).prob
        (fun ρ₁ => ¬ PrefixGoodBefore StepGood j (K jFin) ρ₁) ≤ stgSum := hstg
    linarith [hbind_le, hmean_add, hstg', hsum_split]
  · have hj_eq : j = s + 1 := by omega
    subst hj_eq
    have hp0 : (Draw.pure ρ_acc).prob
        (fun ρ => ¬ PrefixGoodBefore StepGood (s + 1) 0 ρ) = 0 := by
      unfold Draw.prob
      simp [hpref]
    rw [hp0]
    exact Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact Finset.sum_nonneg fun k _ => hε_nn _
      · exact le_rfl
termination_by (s + 1) - j

/-- **Headline Causal Bad-Tape Telescoping Theorem (`tapeDraw_prob_bad_le_sum`):**
bounds `spec.tapeDraw.prob (fun ρ => ¬ GoodTape ρ) ≤ ∑ t : StageTag s K, ε t` from 1D conditional
step bounds (with `ρ_prev` fixed and all strictly earlier `StepGood t'` already assumed!) —
eliminating `IsIndepCoord` and `Function.update` non-interference proofs! -/
theorem FiberMultiStageSpec.tapeDraw_prob_bad_le_sum
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    {GoodTape : (StageTag s K → Out) → Prop}
    (StepGood : StageTag s K → (StageTag s K → Out) → Out → Prop)
    (hcausal : IsCausalStepPred StepGood)
    (himp : ∀ ρ, (∀ t : StageTag s K, StepGood t ρ (ρ t)) → GoodTape ρ)
    (ε : StageTag s K → ℝ) (hε_nn : ∀ t, 0 ≤ ε t)
    (hstep : ∀ (t : StageTag s K) (ρ_prev : StageTag s K → Out),
      (∀ t', tagLt t' t → StepGood t' ρ_prev (ρ_prev t')) →
      (spec.stepKind t).outDraw.prob (fun y => ¬ StepGood t ρ_prev y) ≤ ε t) :
    spec.tapeDraw.prob (fun ρ => ¬ GoodTape ρ) ≤ ∑ t : StageTag s K, ε t := by
  have hmono : spec.tapeDraw.prob (fun ρ => ¬ GoodTape ρ) ≤
      spec.tapeDraw.prob (fun ρ => ¬ PrefixGoodBefore StepGood (s + 1) 0 ρ) := by
    refine spec.tapeDraw.prob_mono fun ρ _ hbad hpref => hbad (himp ρ fun t => ?_)
    exact hpref t (Or.inl t.1.isLt)
  have hpref0 : PrefixGoodBefore StepGood 0 0 spec.defaultTape := by
    intro t ht
    unfold BeforePos at ht
    omega
  have hmain := stagesTailDraw_prob_not_good_le spec hcausal ε hε_nn hstep 0
    (Nat.zero_le _) spec.defaultTape hpref0
  simp only [Nat.zero_le, ↓reduceIte] at hmain
  have hsigma : (∑ i : Fin (s + 1), ∑ k : Fin (K i), ε ⟨i, k⟩) = ∑ t : StageTag s K, ε t := by
    symm
    exact Fintype.sum_sigma (f := ε)
  exact hmono.trans (hmain.trans_eq hsigma)

/-- Zero-obligation `prefixView` specialization of `tapeDraw_prob_bad_le_sum`
(causality holds automatically by construction!). -/
theorem FiberMultiStageSpec.tapeDraw_prob_bad_of_prefixView
    (spec : FiberMultiStageSpec F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (defaultOut : Out)
    {GoodTape : (StageTag s K → Out) → Prop}
    (P : StageTag s K → (StageTag s K → Out) → Out → Prop)
    (himp : ∀ ρ, (∀ t : StageTag s K, P t (prefixView defaultOut t ρ) (ρ t)) → GoodTape ρ)
    (ε : StageTag s K → ℝ) (hε_nn : ∀ t, 0 ≤ ε t)
    (hstep : ∀ (t : StageTag s K) (ρ_prev : StageTag s K → Out),
      (∀ t', tagLt t' t → P t' (prefixView defaultOut t' ρ_prev) (ρ_prev t')) →
      (spec.stepKind t).outDraw.prob (fun y => ¬ P t (prefixView defaultOut t ρ_prev) y) ≤ ε t) :
    spec.tapeDraw.prob (fun ρ => ¬ GoodTape ρ) ≤ ∑ t : StageTag s K, ε t :=
  spec.tapeDraw_prob_bad_le_sum
    (fun t ρ_prev y => P t (prefixView defaultOut t ρ_prev) y)
    (isCausalStepPred_of_prefixView defaultOut P)
    himp ε hε_nn hstep

/-- **One-Shot Causal `ChainedMultiStageProto.zeroKnowledge_of_causal`:**
discharges `ChainedMultiStageProto.zeroKnowledge` directly from 1D causal per-step bad bounds! -/
theorem ChainedMultiStageProto.zeroKnowledge_of_causal
    (P : ChainedMultiStageProto F Digest s depth Payload K Block SQ R Tr X WireSt (W := W))
    (hzk : P.IsZK)
    (StepGood : X → StageTag s K → (StageTag s K → Out) → Out → Prop)
    (hcausal : ∀ x, IsCausalStepPred (StepGood x))
    (himp : ∀ x ρ, (∀ t, StepGood x t ρ (ρ t)) → hzk.GoodTape x ρ)
    (ε : X → StageTag s K → ℝ) (hε_nn : ∀ x t, 0 ≤ ε x t)
    {εBadTape : ℝ} (hsum : ∀ x, (∑ t : StageTag s K, ε x t) ≤ εBadTape)
    (hstep : ∀ (x : X) (t : StageTag s K) (ρ_prev : StageTag s K → Out),
      (∀ t', tagLt t' t → StepGood x t' ρ_prev (ρ_prev t')) →
      (P.stepKind t).outDraw.prob (fun y => ¬ StepGood x t ρ_prev y) ≤ ε x t) :
    ZeroKnowledge P.Rel (P.toSpec hzk).prove (P.toSpec hzk).sim
      ((P.toSpec hzk).εStat εBadTape) (P.toSpec hzk).εPre (P.toSpec hzk).εPost :=
  P.zeroKnowledge hzk εBadTape fun x =>
    ((P.toSpec hzk).toFiberSpec.tapeDraw_prob_bad_le_sum (StepGood x) (hcausal x)
      (himp x) (ε x) (hε_nn x) (hstep x)).trans (hsum x)

/-- **One-Shot Causal `TriangularMultiStageProto.zeroKnowledge_of_causal`:**
discharges `TriangularMultiStageProto.zeroKnowledge` directly from 1D causal per-step bad bounds! -/
theorem TriangularMultiStageProto.zeroKnowledge_of_causal
    {Pads : Type} [AddCommGroup Pads] [Module F Pads] [Fintype Pads]
    (P : TriangularMultiStageProto F Digest s depth Payload K Block SQ Pads R Tr X WireSt (W := W))
    (hzk : P.IsZK)
    (StepGood : X → Pads → StageTag s K → (StageTag s K → Out) → Out → Prop)
    (hcausal : ∀ x ct, IsCausalStepPred (StepGood x ct))
    (himp : ∀ x ct ρ, (∀ t, StepGood x ct t ρ (ρ t)) → hzk.GoodTape x ct ρ)
    (ε : X → Pads → StageTag s K → ℝ) (hε_nn : ∀ x ct t, 0 ≤ ε x ct t)
    {εBadTape : ℝ} (hsum : ∀ x ct, (∑ t : StageTag s K, ε x ct t) ≤ εBadTape)
    (hstep : ∀ (x : X) (ct : Pads) (t : StageTag s K) (ρ_prev : StageTag s K → Out),
      (∀ t', tagLt t' t → StepGood x ct t' ρ_prev (ρ_prev t')) →
      (P.stepKind t).outDraw.prob (fun y => ¬ StepGood x ct t ρ_prev y) ≤ ε x ct t) :
    ZeroKnowledge P.Rel (P.toFiberSpec hzk).prove (P.toFiberSpec hzk).sim
      ((P.toFiberSpec hzk).εStat εBadTape) (P.toFiberSpec hzk).εPre (P.toFiberSpec hzk).εPost :=
  P.zeroKnowledge hzk εBadTape fun x ct =>
    ((P.toFiberSpec hzk).tapeDraw_prob_bad_le_sum (StepGood x ct) (hcausal x ct)
      (himp x ct) (ε x ct) (hε_nn x ct) (hstep x ct)).trans (hsum x ct)

end CausalTelescoping

end
end Drift.LinearZK
