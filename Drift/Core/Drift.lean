import Drift.Core.Oracle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Supermartingale Drift and History Events (`Drift.Core.Drift`)

Proves the master optional-stopping / supermartingale theorem (`supermartingale_le`) for
adaptive randomized algorithms `p : PAlgo O α`, together with:
- `HasDrift`: tight one-step multiplicative drift `𝔼_y[Φ(ℓ') - Φ(ℓ)] ≤ d * (1 - Φ(ℓ))`.
- `totalDrift` & `totalWork`: unbudgeted adaptive stopping bounds (`drift_weighted_le`,
  `drift_le`, `prob_event_le_drift`, `weakest_link_le`, `totalDrift_linear_le`).
- `HistoryHit`: one-step charging of chronological history-dependent bad events
  (`prob_le_history_event`, `prob_le_history_event_work`).
-/

namespace Drift.Core

open Finset
open scoped BigOperators Classical

noncomputable section

/-! ## 1. Master Supermartingale Theorem -/

/-- One-step supermartingale condition: on every fresh query `(i, x)` from a
duplicate-free log `ℓ`, the conditional expectation of `M` cannot increase. -/
def IsSupermartingale {O : Oracles} (M : Log O → ℝ) : Prop :=
  ∀ (ℓ : Log O), Log.NodupKeys ℓ → ∀ (i : O.Idx) (x : O.In i), Log.lookup ℓ i x = none →
    (O.dist i x).mean (fun y => M (Log.snoc ℓ i x y)) ≤ M ℓ

/-- **Master Supermartingale Theorem (general starting log):**
for any adaptive randomized algorithm `p : PAlgo O α` and supermartingale `M`,
the expected terminal value `𝔼[M(ℓ')]` cannot exceed the starting value `M(ℓ)`. -/
theorem supermartingale_le_from {O : Oracles} {α : Type} {M : Log O → ℝ}
    (hM : IsSupermartingale M) (p : PAlgo O α) (ℓ : Log O) (hnd : Log.NodupKeys ℓ) :
    evalMean p ℓ (fun ℓ' _ => M ℓ') ≤ M ℓ := by
  induction p generalizing ℓ with
  | pure _ => simp [evalMean]
  | sample d k ih =>
      simp only [evalMean]
      calc
        d.mean (fun b => evalMean (k b) ℓ (fun ℓ' _ => M ℓ'))
            ≤ d.mean (fun _ => M ℓ) := d.mean_mono fun b _ => ih b ℓ hnd
        _ = M ℓ := d.mean_const _
  | query i x k ih =>
      simp only [evalMean]
      cases hlook : Log.lookup ℓ i x with
      | some y => exact ih y ℓ hnd
      | none =>
          calc
            (O.dist i x).mean (fun y => evalMean (k y) (Log.snoc ℓ i x y) (fun ℓ' _ => M ℓ'))
                ≤ (O.dist i x).mean (fun y => M (Log.snoc ℓ i x y)) :=
                  (O.dist i x).mean_mono fun y _ =>
                    ih y (Log.snoc ℓ i x y) (Log.nodupKeys_snoc_fresh y hnd hlook)
            _ ≤ M ℓ := hM ℓ hnd i x hlook

/-- **Master Supermartingale Theorem (from the empty log `[]`).** -/
theorem supermartingale_le {O : Oracles} {α : Type} {M : Log O → ℝ}
    (hM : IsSupermartingale M) (p : PAlgo O α) :
    evalMean p [] (fun ℓ' _ => M ℓ') ≤ M [] :=
  supermartingale_le_from hM p [] Log.nodupKeys_nil

/-! ## 2. Tight Multiplicative Drift (`HasDrift`) and Compensator (`totalDrift`) -/

/-- Tight one-step drift condition: every fresh query `(i, x)` increases `potential`
in conditional expectation by at most `stepDrift i ℓ x * (1 - potential ℓ)`. -/
def HasDrift {O : Oracles} (potential : Log O → ℝ)
    (stepDrift : (i : O.Idx) → Log O → O.In i → ℝ) : Prop :=
  ∀ (ℓ : Log O), Log.NodupKeys ℓ → ∀ (i : O.Idx) (x : O.In i), Log.lookup ℓ i x = none →
    (O.dist i x).mean (fun y => potential (Log.snoc ℓ i x y) - potential ℓ) ≤
      stepDrift i ℓ x * (1 - potential ℓ)

/-- Cumulative drift bound (Doob compensator) along a suffix of fresh queries from `pref`. -/
def totalDriftFrom {O : Oracles}
    (stepDrift : (i : O.Idx) → Log O → O.In i → ℝ) (pref : Log O) : Log O → ℝ
  | [] => 0
  | Entry.mk i x y :: rest =>
      stepDrift i pref x + totalDriftFrom stepDrift (Log.snoc pref i x y) rest

/-- Total cumulative drift accumulated along a log `ℓ` starting from `[]`. -/
def totalDrift {O : Oracles}
    (stepDrift : (i : O.Idx) → Log O → O.In i → ℝ) (ℓ : Log O) : ℝ :=
  totalDriftFrom stepDrift [] ℓ

theorem totalDriftFrom_append {O : Oracles}
    (stepDrift : (i : O.Idx) → Log O → O.In i → ℝ) (pref ℓ₁ ℓ₂ : Log O) :
    totalDriftFrom stepDrift pref (ℓ₁ ++ ℓ₂) =
      totalDriftFrom stepDrift pref ℓ₁ + totalDriftFrom stepDrift (pref ++ ℓ₁) ℓ₂ := by
  induction ℓ₁ generalizing pref with
  | nil => simp [totalDriftFrom]
  | cons e _ ih =>
      rcases e with ⟨i, x, y⟩
      simp only [List.cons_append, totalDriftFrom, Log.snoc, ih, List.append_assoc,
        List.nil_append]
      ring

theorem totalDrift_snoc {O : Oracles}
    (stepDrift : (i : O.Idx) → Log O → O.In i → ℝ) (ℓ : Log O) (i : O.Idx) (x : O.In i)
    (y : O.Out i) :
    totalDrift stepDrift (Log.snoc ℓ i x y) = totalDrift stepDrift ℓ + stepDrift i ℓ x := by
  unfold totalDrift Log.snoc
  rw [totalDriftFrom_append, List.nil_append]
  simp [totalDriftFrom]

theorem totalDriftFrom_mono {O : Oracles}
    {d₁ d₂ : (i : O.Idx) → Log O → O.In i → ℝ}
    (h : ∀ i ℓ x, d₁ i ℓ x ≤ d₂ i ℓ x) (pref tail : Log O) :
    totalDriftFrom d₁ pref tail ≤ totalDriftFrom d₂ pref tail := by
  induction tail generalizing pref with
  | nil => simp [totalDriftFrom]
  | cons e _ ih =>
      rcases e with ⟨i, x, y⟩
      exact add_le_add (h i pref x) (ih _)

theorem totalDrift_mono {O : Oracles}
    {d₁ d₂ : (i : O.Idx) → Log O → O.In i → ℝ}
    (h : ∀ i ℓ x, d₁ i ℓ x ≤ d₂ i ℓ x) (ℓ : Log O) :
    totalDrift d₁ ℓ ≤ totalDrift d₂ ℓ :=
  totalDriftFrom_mono h [] ℓ

theorem totalDrift_add {O : Oracles}
    (c₁ c₂ : (i : O.Idx) → Log O → O.In i → ℝ) (ℓ : Log O) :
    totalDrift (fun i ℓ k => c₁ i ℓ k + c₂ i ℓ k) ℓ = totalDrift c₁ ℓ + totalDrift c₂ ℓ := by
  suffices h : ∀ pref tail,
      totalDriftFrom (fun i ℓ k => c₁ i ℓ k + c₂ i ℓ k) pref tail =
        totalDriftFrom c₁ pref tail + totalDriftFrom c₂ pref tail from h [] ℓ
  intro pref tail
  induction tail generalizing pref with
  | nil => simp [totalDriftFrom]
  | cons e _ ih =>
      rcases e with ⟨i, x, y⟩
      simp only [totalDriftFrom, ih]; ring

theorem totalDrift_scale {O : Oracles} (r : ℝ)
    (c : (i : O.Idx) → Log O → O.In i → ℝ) (ℓ : Log O) :
    totalDrift (fun i ℓ k => c i ℓ k * r) ℓ = totalDrift c ℓ * r := by
  suffices h : ∀ pref tail,
      totalDriftFrom (fun i ℓ k => c i ℓ k * r) pref tail =
        totalDriftFrom c pref tail * r from h [] ℓ
  intro pref tail
  induction tail generalizing pref with
  | nil => simp [totalDriftFrom]
  | cons e _ ih =>
      rcases e with ⟨i, x, y⟩
      simp only [totalDriftFrom, ih]; ring

theorem totalDrift_congr {O : Oracles}
    {c₁ c₂ : (i : O.Idx) → Log O → O.In i → ℝ}
    (h : ∀ i ℓ k, c₁ i ℓ k = c₂ i ℓ k) (ℓ : Log O) :
    totalDrift c₁ ℓ = totalDrift c₂ ℓ := by
  suffices h' : ∀ pref tail, totalDriftFrom c₁ pref tail = totalDriftFrom c₂ pref tail from h' [] ℓ
  intro pref tail
  induction tail generalizing pref with
  | nil => rfl
  | cons e _ ih =>
      rcases e with ⟨i, x, y⟩
      simp only [totalDriftFrom, h, ih]

/-- **General Supermartingale Drift Theorem:**
whenever every fresh query `(i, x)` increases `potential` in conditional expectation by at most
`w i ℓ x`, `𝔼[potential(ℓ')] - potential([]) ≤ 𝔼[totalDrift w ℓ']`. -/
theorem supermartingale_drift_le {O : Oracles} {α : Type}
    {potential : Log O → ℝ} {w : (i : O.Idx) → Log O → O.In i → ℝ}
    (hstep : ∀ ℓ, Log.NodupKeys ℓ → ∀ i x, Log.lookup ℓ i x = none →
      (O.dist i x).mean (fun y => potential (Log.snoc ℓ i x y) - potential ℓ) ≤ w i ℓ x)
    (p : PAlgo O α) :
    evalMean p [] (fun ℓ' _ => potential ℓ') - potential [] ≤
      evalMean p [] (fun ℓ' _ => totalDrift w ℓ') := by
  let M : Log O → ℝ := fun ℓ => potential ℓ - totalDrift w ℓ
  have hM : IsSupermartingale M := by
    intro ℓ hnd i x hlook
    have hs := hstep ℓ hnd i x hlook
    have hcongr : (O.dist i x).mean (fun y => M (Log.snoc ℓ i x y)) =
        (O.dist i x).mean (fun y => potential (Log.snoc ℓ i x y) - potential ℓ) +
          (potential ℓ - totalDrift w ℓ - w i ℓ x) := by
      rw [← (O.dist i x).mean_const (potential ℓ - totalDrift w ℓ - w i ℓ x),
        ← (O.dist i x).mean_add]
      refine (O.dist i x).mean_congr fun _ _ => ?_
      simp only [M, totalDrift_snoc]; ring
    rw [hcongr]
    simp only [M]
    linarith
  have h := supermartingale_le hM p
  rw [evalMean.sub] at h
  have h0 : totalDrift w [] = 0 := rfl
  simp only [M, h0, sub_zero] at h
  linarith

/-- **Tightened Unbudgeted Drift Theorem:**
under `HasDrift potential stepDrift`, queries after reaching `potential = 1` accumulate `0` drift. -/
theorem drift_weighted_le {O : Oracles} {α : Type}
    {potential : Log O → ℝ} {stepDrift : (i : O.Idx) → Log O → O.In i → ℝ}
    (hdrift : HasDrift potential stepDrift) (p : PAlgo O α) :
    evalMean p [] (fun ℓ' _ => potential ℓ') - potential [] ≤
      evalMean p [] (fun ℓ' _ =>
        totalDrift (fun i ℓ x => stepDrift i ℓ x * (1 - potential ℓ)) ℓ') :=
  supermartingale_drift_le hdrift p

/-- **Unbudgeted Drift Theorem:**
for any adaptive algorithm `p` with no query budget cap, whenever `0 ≤ potential` and
`0 ≤ stepDrift`, `𝔼[potential(ℓ')] - potential([]) ≤ 𝔼[totalDrift stepDrift ℓ']`. -/
theorem drift_le {O : Oracles} {α : Type}
    {potential : Log O → ℝ} {stepDrift : (i : O.Idx) → Log O → O.In i → ℝ}
    (hnonneg : ∀ ℓ, 0 ≤ potential ℓ)
    (hd0 : ∀ i ℓ x, 0 ≤ stepDrift i ℓ x)
    (hdrift : HasDrift potential stepDrift) (p : PAlgo O α) :
    evalMean p [] (fun ℓ' _ => potential ℓ') - potential [] ≤
      evalMean p [] (fun ℓ' _ => totalDrift stepDrift ℓ') := by
  refine (drift_weighted_le hdrift p).trans ?_
  apply evalMean.mono p []
  intro ℓ' _
  refine totalDrift_mono (fun i ℓ x => ?_) ℓ'
  have h1 : 1 - potential ℓ ≤ 1 := by linarith [hnonneg ℓ]
  exact (mul_le_mul_of_nonneg_left h1 (hd0 i ℓ x)).trans_eq (mul_one _)

/-- **Unbudgeted Event Probability Bound (Markov + Drift):**
if `potential` starts at `0`, is nonnegative, and dominates the indicator of `E`,
then `Pr[E] ≤ 𝔼[totalDrift stepDrift ℓ']`. -/
theorem prob_event_le_drift {O : Oracles} {α : Type}
    {potential : Log O → ℝ} {stepDrift : (i : O.Idx) → Log O → O.In i → ℝ}
    {E : Log O → α → Prop}
    (h0 : potential [] = 0)
    (hnonneg : ∀ ℓ, 0 ≤ potential ℓ)
    (hdom : ∀ ℓ a, E ℓ a → 1 ≤ potential ℓ)
    (hd0 : ∀ i ℓ x, 0 ≤ stepDrift i ℓ x)
    (hdrift : HasDrift potential stepDrift)
    (p : PAlgo O α) :
    evalProb p [] E ≤ evalMean p [] (fun ℓ' _ => totalDrift stepDrift ℓ') := by
  have h1 : evalProb p [] E ≤ evalMean p [] (fun ℓ' _ => potential ℓ') := by
    refine evalMean.mono p [] fun ℓ a => ?_
    split_ifs with hE
    · exact hdom ℓ a hE
    · exact hnonneg ℓ
  have h2 := drift_le hnonneg hd0 hdrift p
  linarith

/-! ## 3. Constant Per-Oracle Rates (`totalWork`), Weakest-Link, and Quadratic Drift -/

@[simp] theorem totalWork_nil {O : Oracles} (work : O.Idx → ℝ) :
    totalWork work [] = 0 := rfl

theorem totalWork_append {O : Oracles} (work : O.Idx → ℝ) (ℓ₁ ℓ₂ : Log O) :
    totalWork work (ℓ₁ ++ ℓ₂) = totalWork work ℓ₁ + totalWork work ℓ₂ := by
  unfold totalWork
  rw [List.map_append, List.sum_append]

theorem totalWork_snoc {O : Oracles} (work : O.Idx → ℝ) (ℓ : Log O)
    (i : O.Idx) (x : O.In i) (y : O.Out i) :
    totalWork work (Log.snoc ℓ i x y) = totalWork work ℓ + work i := by
  rw [Log.snoc, totalWork_append]
  simp [totalWork]

theorem totalWork_add {O : Oracles} (w₁ w₂ : O.Idx → ℝ) (ℓ : Log O) :
    totalWork (fun i => w₁ i + w₂ i) ℓ = totalWork w₁ ℓ + totalWork w₂ ℓ := by
  induction ℓ with
  | nil => simp [totalWork]
  | cons e _ ih =>
      simp only [totalWork, List.map_cons, List.sum_cons] at ih ⊢
      linarith

theorem totalWork_mono {O : Oracles} {w₁ w₂ : O.Idx → ℝ} (hle : ∀ i, w₁ i ≤ w₂ i) (ℓ : Log O) :
    totalWork w₁ ℓ ≤ totalWork w₂ ℓ := by
  induction ℓ with
  | nil => simp [totalWork]
  | cons e _ ih =>
      simp only [totalWork, List.map_cons, List.sum_cons] at ih ⊢
      linarith [hle e.idx]

theorem totalWork_nonneg {O : Oracles} {work : O.Idx → ℝ} (hw : ∀ i, 0 ≤ work i) (ℓ : Log O) :
    0 ≤ totalWork work ℓ := by
  have h0 : totalWork (fun _ => 0) ℓ = 0 := by induction ℓ <;> simp [totalWork, *]
  rw [← h0]
  exact totalWork_mono hw ℓ

theorem totalDrift_const {O : Oracles} (rate : O.Idx → ℝ) (ℓ : Log O) :
    totalDrift (fun i _ _ => rate i) ℓ = totalWork rate ℓ := by
  suffices h : ∀ pref ℓ, totalDriftFrom (fun i _ _ => rate i) pref ℓ = totalWork rate ℓ from h [] ℓ
  intro pref ℓ
  induction ℓ generalizing pref with
  | nil => simp [totalDriftFrom, totalWork]
  | cons e _ ih =>
      rcases e with ⟨i, x, y⟩
      simp [totalDriftFrom, totalWork, ih]

theorem totalDrift_const_eq_sum_counts {O : Oracles} [Fintype O.Idx]
    (rate : O.Idx → ℝ) (ℓ : Log O) :
    totalDrift (fun i _ _ => rate i) ℓ =
      ∑ i : O.Idx, rate i * (Log.freshCount i ℓ : ℝ) := by
  rw [totalDrift_const]
  induction ℓ with
  | nil => simp [Log.freshCount_nil]
  | cons e rest ih =>
      rcases e with ⟨j, x, y⟩
      simp only [totalWork, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      have hcnt : ∀ i : O.Idx, (Log.freshCount i (Entry.mk j x y :: rest) : ℝ) =
          (if j = i then 1 else 0) + (Log.freshCount i rest : ℝ) := by
        intro i
        unfold Log.freshCount
        simp only [List.filter_cons]
        by_cases h : j = i <;> simp [h, add_comm]
      simp_rw [hcnt, mul_add, Finset.sum_add_distrib]
      have hsingle : ∑ i : O.Idx, rate i * (if j = i then (1 : ℝ) else 0) = rate j := by
        simp [Finset.sum_ite_eq]
      rw [hsingle]

theorem evalMean_totalDrift_add {O : Oracles} {α : Type} (r₁ r₂ : O.Idx → ℝ) (p : PAlgo O α) :
    evalMean p [] (fun ℓ' _ => totalDrift (fun i _ _ => r₁ i + r₂ i) ℓ') =
      evalMean p [] (fun ℓ' _ => totalDrift (fun i _ _ => r₁ i) ℓ') +
      evalMean p [] (fun ℓ' _ => totalDrift (fun i _ _ => r₂ i) ℓ') := by
  rw [← evalMean.add]
  exact evalMean.congr p [] fun ℓ' _ => totalDrift_add _ _ ℓ'

theorem evalMean_totalDrift_const_eq_sum {O : Oracles} [Fintype O.Idx] {α : Type}
    (rate : O.Idx → ℝ) (p : PAlgo O α) :
    evalMean p [] (fun ℓ' _ => totalDrift (fun i _ _ => rate i) ℓ') =
      ∑ i : O.Idx, rate i * evalMean p [] (fun ℓ' _ => (Log.freshCount i ℓ' : ℝ)) := by
  simp_rw [totalDrift_const_eq_sum_counts]
  have hsum : ∀ (S : Finset O.Idx) (g : O.Idx → Log O → α → ℝ),
      evalMean p [] (fun ℓ' a => ∑ i ∈ S, g i ℓ' a) =
        ∑ i ∈ S, evalMean p [] (g i) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simpa using evalMean.const p [] 0
    | insert a s ha ihs =>
        simp_rw [Finset.sum_insert ha]
        rw [evalMean.add, ihs]
  rw [hsum]
  exact sum_congr rfl fun i _ => evalMean.scale p [] (rate i) _

theorem evalMean_totalDrift_le_weakest_link {O : Oracles} {α : Type}
    {rate work : O.Idx → ℝ} {Λ : ℝ}
    (hle : ∀ i, rate i ≤ Λ * work i) (p : PAlgo O α) :
    evalMean p [] (fun ℓ' _ => totalDrift (fun i _ _ => rate i) ℓ') ≤
      Λ * evalMean p [] (fun ℓ' _ => totalWork work ℓ') := by
  rw [← evalMean.scale]
  refine evalMean.mono p [] fun ℓ' _ => ?_
  calc
    totalDrift (fun i _ _ => rate i) ℓ'
        ≤ totalDrift (fun i _ _ => work i * Λ) ℓ' :=
          totalDrift_mono (fun i _ _ => by linarith [hle i]) ℓ'
    _ = Λ * totalWork work ℓ' := by
          rw [totalDrift_scale, totalDrift_const, mul_comm]

theorem drift_const_rate_le {O : Oracles} [Fintype O.Idx] {α : Type}
    {potential : Log O → ℝ} {rate : O.Idx → ℝ}
    (hnonneg : ∀ ℓ, 0 ≤ potential ℓ)
    (hrate0 : ∀ i, 0 ≤ rate i)
    (hdrift : HasDrift potential (fun i _ _ => rate i)) (p : PAlgo O α) :
    evalMean p [] (fun ℓ' _ => potential ℓ') - potential [] ≤
      ∑ i : O.Idx, rate i * evalMean p [] (fun ℓ' _ => (Log.freshCount i ℓ' : ℝ)) := by
  rw [← evalMean_totalDrift_const_eq_sum]
  exact drift_le hnonneg (fun i _ _ => hrate0 i) hdrift p

theorem weakest_link_le {O : Oracles} {α : Type}
    {potential : Log O → ℝ} {rate work : O.Idx → ℝ} {Λ : ℝ}
    (hnonneg : ∀ ℓ, 0 ≤ potential ℓ)
    (hrate0 : ∀ i, 0 ≤ rate i)
    (hle : ∀ i, rate i ≤ Λ * work i)
    (hdrift : HasDrift potential (fun i _ _ => rate i)) (p : PAlgo O α) :
    evalMean p [] (fun ℓ' _ => potential ℓ') - potential [] ≤
      Λ * evalMean p [] (fun ℓ' _ => totalWork work ℓ') :=
  (drift_le hnonneg (fun i _ _ => hrate0 i) hdrift p).trans
    (evalMean_totalDrift_le_weakest_link hle p)

/-- **Quadratic / Birthday Drift Helper:**
if each fresh query at log length `k` has drift at most `c * (k + 1)`, then
`totalDrift` over `ℓ` is at most `c * |ℓ| * (|ℓ| + 1) / 2`. -/
theorem totalDrift_linear_le {O : Oracles}
    {stepDrift : (i : O.Idx) → Log O → O.In i → ℝ} {c : ℝ}
    (hlin : ∀ i ℓ x, stepDrift i ℓ x ≤ c * ((ℓ.length : ℝ) + 1)) (ℓ : Log O) :
    totalDrift stepDrift ℓ ≤ c * (ℓ.length : ℝ) * ((ℓ.length : ℝ) + 1) / 2 := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [totalDrift, totalDriftFrom]
  | append_singleton ℓ e ih =>
      rcases e with ⟨i, x, y⟩
      change totalDrift stepDrift (Log.snoc ℓ i x y) ≤ _
      rw [totalDrift_snoc]
      have hstep := hlin i ℓ x
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      linarith

/-! ## 4. Chronological History-Dependent Events (`HistoryHit`) -/

/-- A bad query event depending only on the log prefix strictly before its own draw. -/
def HistoryHit {O : Oracles} (bad : Log O → Entry O → Prop) (ℓ : Log O) : Prop :=
  ∃ pre e post, ℓ = pre ++ e :: post ∧ bad pre e

theorem HistoryHit.append_one {O : Oracles} (bad : Log O → Entry O → Prop)
    (ℓ : Log O) (e : Entry O) :
    HistoryHit bad (ℓ ++ [e]) ↔ HistoryHit bad ℓ ∨ bad ℓ e := by
  constructor
  · rintro ⟨pre, x, post, eq, hit⟩
    induction post using List.reverseRecOn with
    | nil =>
        have pair := List.append_inj_left' eq (by simp)
        have item := List.append_inj_right' eq (by simp)
        obtain rfl := pair
        exact Or.inr ((List.cons.inj item).1.symm ▸ hit)
    | append_singleton ys _ _ =>
        rw [← List.cons_append, ← List.append_assoc] at eq
        have pair := List.append_inj_left' eq (by simp)
        exact Or.inl ⟨pre, x, ys, pair, hit⟩
  · rintro (⟨pre, x, post, rfl, hit⟩ | hit)
    · exact ⟨pre, x, post ++ [e], by simp, hit⟩
    · exact ⟨ℓ, e, [], rfl, hit⟩

/-- Charge a history-dependent bad query predicate using the oracle law at the moment of
each fresh draw, allowing arbitrary subsequent adaptive choices. -/
theorem prob_le_history_event {O : Oracles} {α : Type}
    (bad : Log O → Entry O → Prop) (rate : O.Idx → ℝ)
    (bound : ∀ ℓ i k, (O.dist i k).prob (fun y => bad ℓ ⟨i, k, y⟩) ≤ rate i)
    (event : Log O → α → Prop)
    (explains : ∀ ℓ a, event ℓ a → HistoryHit bad ℓ) (adv : PAlgo O α) :
    evalProb adv [] event ≤ evalMean adv [] (fun ℓ _ => totalWork rate ℓ) := by
  simp_rw [← totalDrift_const rate]
  apply prob_event_le_drift (potential := fun ℓ => if HistoryHit bad ℓ then 1 else 0)
  · simp [HistoryHit]
  · intro _; split <;> norm_num
  · intro ℓ a h; simp [explains ℓ a h]
  · intro i _ k; exact le_trans ((O.dist i k).prob_nonneg _) (bound [] i k)
  · intro ℓ _ i k _
    have later (y : O.Out i) := HistoryHit.append_one bad ℓ ⟨i, k, y⟩
    by_cases old : HistoryHit bad ℓ
    · have yes (y : O.Out i) : HistoryHit bad (Log.snoc ℓ i k y) := (later y).mpr (Or.inl old)
      simp [yes, old]
    · have gain : (O.dist i k).mean (fun y =>
          (if HistoryHit bad (Log.snoc ℓ i k y) then (1 : ℝ) else 0) -
          (if HistoryHit bad ℓ then 1 else 0)) = (O.dist i k).prob (fun y => bad ℓ ⟨i, k, y⟩) := by
        refine Draw.mean_congr _ fun y _ => ?_
        simp [Log.snoc, later, old]
      rw [gain]
      simpa only [old, ite_false, sub_zero, mul_one] using bound ℓ i k

end
end Drift.Core
