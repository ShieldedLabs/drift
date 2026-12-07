import Drift.Coding.Johnson

/-!
# Sharp Weighted Triples (`3 B (B - 1)`) and One-Shared-OOD-Probe Soundness

Proves the tight one-shared-OOD-probe theorem directly on partial received words
`W : D → Option (α × α)`:

1. **Line geometry & partial-word fold gain (`valid_parent_line_gain`):**
   for any parent pair `l = (u, v)`, accidental agreements of `foldPartial r W` with
   `enc (u + r • v)` outside `parentAgreement` are pairwise disjoint across distinct `r`,
   so total excess agreement along a valid line is at most `|D| - f`.
2. **Sharp weighted triples (`weighted_code_line_triples_all`):**
   with `tripleFactor B := if 6 ≤ B then 3 * B * (B - 1) else B * (B - 1)`,
   any weight function `w : I → [0, 1]` whose sum on every codeword line is `≤ B` satisfies
   `tripleFactor B * max 0 ((∑ i, w i) - B) ≤ ∑ i j k, w i * w j * w k * offLine r v i j k`.
3. **One shared OOD probe (`weighted_probe_average`, `probe_charge_exact`, `probe_charge`):**
   a noncollinear triple prescribes a unique reply pair `p = (y_U, y_V)` iff the OOD probe
   annihilates its nonzero discrepancy `discrepancy r h`, allowing summation over *all*
   replies `p : F × F` with zero `|F|²` reply blowup.
-/

namespace Drift.Coding

open Finset Polynomial Drift.Core
open scoped BigOperators Classical

noncomputable section

/-! ## 1. Codeword lines, partial-word folding, and valid-line gain conservation -/

/-- A codeword line `(u, v)` evaluated at scalar `r` gives `u + r • v`. -/
def onCodeLine {F V : Type*} [SMul F V] [Add V] (line : V × V) (r : F) (v : V) : Prop :=
  line.1 + r • line.2 = v

theorem two_fold_values_injective {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a b : F} (hne : b ≠ a) {u₁ v₁ u₂ v₂ : V}
    (h₁ : u₁ + a • v₁ = u₂ + a • v₂) (h₂ : u₁ + b • v₁ = u₂ + b • v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hsub : (b - a) • (v₁ - v₂) = 0 := by
    have hdiff : (u₁ + b • v₁) - (u₁ + a • v₁) = (u₂ + b • v₂) - (u₂ + a • v₂) := by
      rw [h₁, h₂]
    have hl : (u₁ + b • v₁) - (u₁ + a • v₁) = (b - a) • v₁ := by rw [sub_smul]; abel
    have hr : (u₂ + b • v₂) - (u₂ + a • v₂) = (b - a) • v₂ := by rw [sub_smul]; abel
    rw [hl, hr] at hdiff
    rw [smul_sub, sub_eq_zero]
    exact hdiff
  have hv : v₁ = v₂ := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne))
  subst hv
  exact ⟨add_right_cancel h₁, rfl⟩

/-- Unique line passing through `(a, v)` and `(b, w)` when `b ≠ a`. -/
def through {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (a b : F) (v w : V) : V × V :=
  let slope := (b - a)⁻¹ • (w - v)
  (v - a • slope, slope)

theorem anchors {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a b : F} (hne : b ≠ a) (v w : V) :
    onCodeLine (through a b v w) a v ∧ onCodeLine (through a b v w) b w := by
  let slope := (b - a)⁻¹ • (w - v)
  have eval (r : F) : (v - a • slope) + r • slope = v + (r - a) • slope := by rw [sub_smul]; abel
  constructor
  · simp [onCodeLine, through]
  · change (v - a • slope) + b • slope = w
    rw [eval]
    simp [slope, smul_smul, sub_ne_zero.mpr hne]

theorem same_line {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a b : F} (hne : b ≠ a) {l t : V × V} {v w : V}
    (l₁ : onCodeLine l a v) (l₂ : onCodeLine l b w)
    (t₁ : onCodeLine t a v) (t₂ : onCodeLine t b w) : l = t := by
  obtain ⟨he, hs⟩ := two_fold_values_injective hne (l₁.trans t₁.symm) (l₂.trans t₂.symm)
  exact Prod.ext he hs

/-- Indicator (`0` or `1`) of a triple `(i, j, k)` through which no codeword line passes. -/
def offLine {F V I : Type*} [SMul F V] [Add V] (r : I → F) (v : I → V) (i j k : I) : ℕ :=
  if ∃ l, onCodeLine l (r i) (v i) ∧ onCodeLine l (r j) (v j) ∧ onCodeLine l (r k) (v k)
  then 0 else 1

/-- Partial-word scalar fold: folds each present symbol `(u, v)` to `u + r • v`. -/
def foldPartial {F D α : Type*} [SMul F α] [Add α] (r : F)
    (W : D → Option (α × α)) : D → Option α :=
  fun x => (W x).map fun uv => uv.1 + r • uv.2

/-- Joint agreement positions of paired partial word `W` with parent pair `l = (u, v)`. -/
def parentAgreement {F D α M : Type*} [Field F] [Fintype D]
    [AddCommGroup α] [Module F α] [AddCommGroup M] [Module F M]
    (enc : M →ₗ[F] (D → α)) (W : D → Option (α × α)) (l : M × M) : Finset D :=
  agreeSet W (fun x => (enc l.1 x, enc l.2 x))

/-- Agreement positions of `foldPartial r W` with child `h`. -/
def childAgreement {F D α M : Type*} [Field F] [Fintype D]
    [AddCommGroup α] [Module F α] [AddCommGroup M] [Module F M]
    (enc : M →ₗ[F] (D → α)) (W : D → Option (α × α)) (rh : F × M) : Finset D :=
  agreeSet (foldPartial rh.1 W) (enc rh.2)

/-- Accidental agreements outside `core` are pairwise disjoint, bounding total excess gain
along any valid parent line by `|domain| - score`. -/
theorem line_agreement_gain {X R : Type*} [DecidableEq X] [DecidableEq R]
    (domain core : Finset X) (selected : Finset R) (acc : R → Finset X)
    (score : ℕ) (gain : R → ℕ) (coreSub : core ⊆ domain) (coreLe : core.card ≤ score)
    (outside : ∀ r ∈ selected, acc r ⊆ domain \ core)
    (separate : (selected : Set R).PairwiseDisjoint acc)
    (gainLe : ∀ r ∈ selected, gain r + (score - core.card) ≤ (acc r).card) :
    ∑ r ∈ selected, gain r ≤ domain.card - score := by
  obtain empty | nonempty := selected.eq_empty_or_nonempty
  · simp [empty]
  have allOutside : selected.biUnion acc ⊆ domain \ core := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := mem_biUnion.mp hx
    exact outside r hr hxr
  have cardBound := card_le_card allOutside
  rw [card_biUnion separate, card_sdiff_of_subset coreSub] at cardBound
  have hsum := sum_le_sum gainLe
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have used : score - core.card ≤ selected.card * (score - core.card) := by
    simpa using Nat.mul_le_mul_right (score - core.card) nonempty.card_pos
  have both : (∑ r ∈ selected, gain r) + (score - core.card) ≤ domain.card - core.card :=
    ((Nat.add_le_add_left used _).trans (by simpa using hsum)).trans cardBound
  have coreSize := card_le_card coreSub
  omega

/-- **Partial-Word Valid-Line Gain Conservation:**
for any parent pair `l = (u, v)` with `|parentAgreement| ≤ b`, summing excess agreement
`min A |childAgreement(r, u + r • v)| - max f b` over any set `selected` of distinct scalars `r`
cannot exceed `|D| - max f b`. -/
theorem valid_parent_line_gain {F D α M : Type*} [Field F] [Fintype D]
    [AddCommGroup α] [Module F α] [AddCommGroup M] [Module F M]
    (enc : M →ₗ[F] (D → α)) (W : D → Option (α × α)) (l : M × M)
    (f A b : ℕ) (hb : (parentAgreement enc W l).card ≤ b) (selected : Finset F) :
    ∑ r ∈ selected, (min A (childAgreement enc W (r, l.1 + r • l.2)).card - max f b) ≤
      Fintype.card D - max f b := by
  let core := parentAgreement enc W l
  let acc : F → Finset D := fun r => childAgreement enc W (r, l.1 + r • l.2) \ core
  have hcore_sub_child : ∀ r : F, core ⊆ childAgreement enc W (r, l.1 + r • l.2) := by
    intro r x hx
    have hWx : W x = some (enc l.1 x, enc l.2 x) := mem_agreeSet.mp hx
    refine mem_agreeSet.mpr ?_
    simp only [foldPartial, hWx, Option.map_some, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  have hdisj : (selected : Set F).PairwiseDisjoint acc := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have ⟨hch₁, hnot⟩ := mem_sdiff.mp hx₁
    have hch₂ := (mem_sdiff.mp hx₂).1
    have h1 := mem_agreeSet.mp hch₁
    have h2 := mem_agreeSet.mp hch₂
    cases hWx : W x with
    | none => simp [foldPartial, hWx] at h1
    | some uv =>
        simp only [foldPartial, hWx, Option.map_some, Option.some.injEq, map_add, map_smul,
          Pi.add_apply, Pi.smul_apply] at h1 h2
        have ⟨hu, hv⟩ := two_fold_values_injective hne.symm h1 h2
        apply hnot
        exact mem_agreeSet.mpr (by rw [hWx]; exact congrArg some (Prod.ext hu hv))
  let active := selected.filter fun r => max f b < (childAgreement enc W (r, l.1 + r • l.2)).card
  have hsum_eq : ∑ r ∈ selected, (min A (childAgreement enc W (r, l.1 + r • l.2)).card - max f b) =
      ∑ r ∈ active, (min A (childAgreement enc W (r, l.1 + r • l.2)).card - max f b) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _
    by_cases hgt : max f b < (childAgreement enc W (r, l.1 + r • l.2)).card
    · simp [hgt]
    · have hle : min A (childAgreement enc W (r, l.1 + r • l.2)).card ≤ max f b :=
        (min_le_right _ _).trans (Nat.le_of_not_lt hgt)
      simp [hgt, Nat.sub_eq_zero_of_le hle]
  rw [hsum_eq]
  have hdisj' : (active : Set F).PairwiseDisjoint acc :=
    hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hgain : ∀ r ∈ active,
      (min A (childAgreement enc W (r, l.1 + r • l.2)).card - max f b) +
        (max f b - core.card) ≤ (acc r).card := by
    intro r hr
    have hgt : max f b < (childAgreement enc W (r, l.1 + r • l.2)).card := (mem_filter.mp hr).2
    have hcard : (acc r).card = (childAgreement enc W (r, l.1 + r • l.2)).card - core.card :=
      card_sdiff_of_subset (hcore_sub_child r)
    have hcle : core.card ≤ max f b := hb.trans (le_max_right f b)
    have hmin : min A (childAgreement enc W (r, l.1 + r • l.2)).card ≤
        (childAgreement enc W (r, l.1 + r • l.2)).card := min_le_right _ _
    omega
  simpa only [card_univ] using line_agreement_gain (univ : Finset D) core active acc (max f b)
    (fun r => min A (childAgreement enc W (r, l.1 + r • l.2)).card - max f b)
    (subset_univ _) (hb.trans (le_max_right f b))
    (fun r _ => sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    hdisj' hgain

/-! ## 2. Sharp weighted-triples inequality (`3 B (B - 1)` for `6 ≤ B`) -/

/-- The sharp triple factor: `3 B (B - 1)` once `B ≥ 6`, and `B (B - 1)` for `1 < B < 6`. -/
def tripleFactor (B : ℝ) : ℝ :=
  if 6 ≤ B then 3 * B * (B - 1) else B * (B - 1)

theorem tripleFactor_pos {B : ℝ} (h : 1 < B) : 0 < tripleFactor B := by
  have hb : 0 < B := by linarith
  have diff : 0 < B - 1 := by linarith
  unfold tripleFactor; split <;> positivity

theorem sharp_weighted_triple_from_counts {B m S T : ℝ} (hB : 6 ≤ B)
    (hm : m ≤ B) (nonneg : 0 ≤ T)
    (pairs : S * (S - 1) * (S - m) ≤ T)
    (inside : 3 * m * (m - 1) * (S - m) ≤ T)
    (mixed : 3 * (m - 1) * (S - m) * (S - 1) ≤ T) :
    3 * B * (B - 1) * max 0 (S - B) ≤ T := by
  by_cases he : S ≤ B
  · simpa [max_eq_left (sub_nonpos.mpr he)] using nonneg
  rw [max_eq_right (by linarith : 0 ≤ S - B)]
  have es : 0 < S - B := by linarith
  have ss : B * (B - 1) ≤ S * (S - 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hss0 : 0 ≤ S * (S - 1) := by nlinarith
  by_cases small : S - B ≤ 1
  · by_cases away : 3 * (S - B) ≤ S - m
    · have h := mul_le_mul ss away (by positivity : 0 ≤ 3 * (S - B)) hss0
      linarith
    · have close : B - 2 ≤ m := by linarith
      have prod : (B - 2) * (B - 3) ≤ m * (m - 1) :=
        mul_le_mul close (by linarith) (by linarith) (by linarith)
      have enough : 2 * B - 1 ≤ (B - 2) * (B - 3) := by
        nlinarith [mul_nonneg (show 0 ≤ B - 6 by linarith) (show 0 ≤ B - 1 by linarith)]
      have sq : (S - B) * (B + m - 1) ≤ 1 * (B + m - 1) :=
        mul_le_mul_of_nonneg_right small (by linarith)
      nlinarith [mul_nonneg (show 0 ≤ B - m by linarith)
        (show 0 ≤ m * (m - 1) - (S - B) * (B + m - 1) by linarith)]
  · by_cases away : m ≤ S - B + 1
    · have cmp : 3 * B * (S - B) ≤ S * (S - 1) := by
        nlinarith [sq_nonneg ((S - B) - (B + 1) / 2),
          mul_nonneg (show 0 ≤ B - 3 by linarith) (show 0 ≤ 3 * B + 3 by linarith)]
      have h := mul_le_mul cmp (by linarith : B - 1 ≤ S - m) (by linarith) hss0
      linarith
    · have h : (S - B) * (B - 1) ≤ (m - 1) * (S - m) := by
        nlinarith [mul_nonneg (show 0 ≤ m - (S - B) - 1 by linarith) (show 0 ≤ B - m by linarith)]
      have h' := mul_le_mul h (by linarith : B ≤ S - 1) (by linarith)
        (show 0 ≤ (m - 1) * (S - m) by apply mul_nonneg <;> linarith)
      linarith

private def cube {I : Type*} (t : I → I → I → ℝ) (X Y Z : Finset I) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, t i j k

private theorem mixed_mass {I : Type*} [DecidableEq I] (t : I → I → I → ℝ)
    (pos : ∀ i j k, 0 ≤ t i j k) (sym12 : ∀ i j k, t i j k = t j i k)
    (sym23 : ∀ i j k, t i j k = t i k j) (L O : Finset I) (dis : Disjoint L O) :
    3 * (cube t L L O + cube t O O L) ≤ cube t (L ∪ O) (L ∪ O) (L ∪ O) := by
  have swap12 (X Y Z : Finset I) : cube t X Y Z = cube t Y X Z := by
    unfold cube; rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => sym12 _ _ _
  have swap23 (X Y Z : Finset I) : cube t X Y Z = cube t X Z Y := by
    unfold cube
    apply sum_congr rfl; intro i _; rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => sym23 _ _ _
  have nn (X : Finset I) : 0 ≤ cube t X X X :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => pos i j k
  have first (Y Z : Finset I) : cube t (L ∪ O) Y Z = cube t L Y Z + cube t O Y Z := by
    simp only [cube, sum_union dis]
  have second (X Z : Finset I) : cube t X (L ∪ O) Z = cube t X L Z + cube t X O Z := by
    simp only [cube, sum_union dis, sum_add_distrib]
  have third (X Y : Finset I) : cube t X Y (L ∪ O) = cube t X Y L + cube t X Y O := by
    simp only [cube, sum_union dis, sum_add_distrib]
  simp only [first, second, third]
  linarith [swap23 L L O, swap12 O L L, swap23 O O L, swap12 L O O, nn L, nn O]

private theorem pair_mass {I : Type*} [DecidableEq I] (p : I → ℝ) (t : I → I → I → ℝ)
    (hw : ∀ i, 0 ≤ p i) (unit : ∀ i, p i ≤ 1) (nn : ∀ i j k, 0 ≤ t i j k)
    (X Z : Finset I) (c : ℝ) (hc : 0 ≤ c)
    (finish : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → p i * p j * c ≤ ∑ k ∈ Z, t i j k) :
    (∑ i ∈ X, p i) * ((∑ i ∈ X, p i) - 1) * c ≤ cube t X X Z := by
  let m := ∑ i ∈ X, p i
  have step (i) (hi : i ∈ X) : p i * (m - 1) * c ≤ ∑ j ∈ X, ∑ k ∈ Z, t i j k := by
    have mass : (∑ j ∈ X.erase i, p j) + p i = m := sum_erase_add _ _ hi
    calc
      _ ≤ p i * (∑ j ∈ X.erase i, p j) * c := by
        apply mul_le_mul_of_nonneg_right _ hc
        apply mul_le_mul_of_nonneg_left _ (hw i)
        linarith [unit i]
      _ = ∑ j ∈ X.erase i, p i * p j * c := by rw [mul_sum, sum_mul]
      _ ≤ _ := sum_le_sum fun j hj => finish i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ =>
        sum_nonneg fun k _ => nn i j k
  change m * (m - 1) * c ≤ _
  calc
    _ = ∑ i ∈ X, p i * (m - 1) * c := by change (∑ i ∈ X, p i) * _ * _ = _; rw [sum_mul, sum_mul]
    _ ≤ _ := sum_le_sum step

/-- **Sharp Weighted Code-Line Triples Inequality:**
if `w : I → [0, 1]` sums to at most `B` on every codeword line, then
`tripleFactor B * max 0 ((∑ i, w i) - B) ≤ ∑ i j k, w i * w j * w k * offLine r v i j k`. -/
theorem weighted_code_line_triples_all {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype I] [DecidableEq I] (r : I → F) (v : I → V) (separate : Function.Injective r)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (unit : ∀ i, w i ≤ 1) (B : ℝ) (one : 1 < B)
    (cap : ∀ l, (∑ i ∈ univ.filter (fun i => onCodeLine l (r i) (v i)), w i) ≤ B) :
    tripleFactor B * max 0 ((∑ i, w i) - B) ≤
      ∑ i, ∑ j, ∑ k, w i * w j * w k * (offLine r v i j k : ℝ) := by
  let S := (univ : Finset I)
  let members := fun l : V × V => S.filter fun i => onCodeLine l (r i) (v i)
  let traces := S.powerset.filter fun L => ∃ l, members l = L
  have existsTrace (l : V × V) : members l ∈ traces :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), l, rfl⟩
  obtain ⟨L, hL, greatest⟩ := traces.exists_max_image (fun X => ∑ i ∈ X, w i) ⟨_, existsTrace (0, 0)⟩
  obtain ⟨g, hg⟩ := (mem_filter.mp hL).2
  let O := S \ L
  let total := ∑ i ∈ S, w i
  let m := ∑ i ∈ L, w i
  have inL (i) : i ∈ L ↔ onCodeLine g (r i) (v i) := by simp [← hg, members, S]
  have mB : m ≤ B := by simpa [m, ← hg, members, S] using cap g
  have Lsub : L ⊆ S := subset_univ _
  have outsider : ∑ i ∈ O, w i = total - m := by
    have h := sum_sdiff Lsub (f := w)
    dsimp [O, total, m]; linarith
  have nonnegO : 0 ≤ total - m := outsider ▸ sum_nonneg fun i _ => hw i
  let t := fun i j k => w i * w j * w k * (offLine r v i j k : ℝ)
  have pos (i j k) : 0 ≤ t i j k :=
    mul_nonneg (mul_nonneg (mul_nonneg (hw i) (hw j)) (hw k)) (Nat.cast_nonneg _)
  have sym12 (i j k) : t i j k = t j i k := by
    simp [t, offLine, and_left_comm, mul_comm (w i) (w j)]
  have sym23 (i j k) : t i j k = t i k j := by
    simp [t, offLine, and_comm, mul_right_comm (w i) (w j) (w k)]
  have mix := mixed_mass t pos sym12 sym23 L O disjoint_sdiff
  rw [show L ∪ O = S from union_sdiff_of_subset Lsub] at mix
  let line := fun i j => through (r i) (r j) (v i) (v j)
  have complete (i j : I) (hne : i ≠ j) (Z : Finset I) :
      ∑ k ∈ Z, t i j k = w i * w j * (∑ k ∈ Z \ members (line i j), w k) := by
    have hits := anchors (separate.ne hne.symm) (v i) (v j)
    rw [mul_sum, sdiff_eq_filter, sum_filter]
    apply sum_congr rfl; intro k _
    have eq : (∃ l, onCodeLine l (r i) (v i) ∧ onCodeLine l (r j) (v j) ∧
        onCodeLine l (r k) (v k)) ↔ k ∈ members (line i j) := by
      constructor
      · rintro ⟨l, a, b, c⟩
        have h := same_line (separate.ne hne.symm) a b hits.1 hits.2
        simpa [members, S, line, ← h] using c
      · intro hk; exact ⟨_, hits.1, hits.2, (mem_filter.mp hk).2⟩
    dsimp only [t]; unfold offLine; rw [eq]
    by_cases hk : k ∈ members (line i j) <;> simp [hk]
  have baseline := pair_mass w t hw unit pos S S (total - m) nonnegO (by
    intro i _ j _ hne
    rw [complete _ _ hne]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
    have h := greatest _ (existsTrace (line i j))
    have hf := sum_sdiff (filter_subset (fun k => onCodeLine (line i j) (r k) (v k)) S) (f := w)
    change _ ≤ m at h
    change (∑ k ∈ S \ members (line i j), w k) + (∑ k ∈ members (line i j), w k) = total at hf
    linarith)
  have inCount := pair_mass w t hw unit pos L O (total - m) nonnegO (by
    intro i hi j hj hne
    have hits := anchors (separate.ne hne.symm) (v i) (v j)
    have eql : members (line i j) = L := (congrArg members (same_line (separate.ne hne.symm)
      ((inL i).mp hi) ((inL j).mp hj) hits.1 hits.2)).symm.trans hg
    rw [complete _ _ hne, eql, sdiff_eq_left.mpr (Disjoint.symm disjoint_sdiff), outsider])
  have cubeNN (X Y Z : Finset I) : 0 ≤ cube t X Y Z :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => pos i j k
  change m * (m - 1) * (total - m) ≤ _ at inCount
  change total * (total - 1) * (total - m) ≤ _ at baseline
  have ins : 3 * m * (m - 1) * (total - m) ≤ cube t S S S := by linarith [cubeNN O O L]
  change tripleFactor B * max 0 (total - B) ≤ cube t S S S
  by_cases hb : 6 ≤ B
  case neg =>
    simp only [tripleFactor, hb, ↓reduceIte]
    by_cases small : total ≤ B
    · simpa [max_eq_left (sub_nonpos.mpr small)] using cubeNN S S S
    rw [max_eq_right (by linarith : 0 ≤ total - B)]
    have grow : B * (B - 1) ≤ total * (total - 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    exact (mul_le_mul grow (by linarith : total - B ≤ total - m) (by linarith)
      (mul_nonneg (by linarith) (by linarith))).trans baseline
  simp only [tripleFactor, hb, ↓reduceIte]
  by_cases low : total ≤ B
  · simpa [max_eq_left (sub_nonpos.mpr low)] using cubeNN S S S
  apply sharp_weighted_triple_from_counts hb mB (cubeNN S S S) baseline ins
  by_cases big : 1 ≤ m
  · have outCount := pair_mass w t hw unit pos O L (m - 1) (by linarith) (by
      intro i hi j _ hne
      rw [complete _ _ hne]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
      have hits := anchors (separate.ne hne.symm) (v i) (v j)
      have thin : (L ∩ members (line i j)).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb'
        by_contra h
        have e := same_line (separate.ne (Ne.symm h)) ((inL a).mp (mem_inter.mp ha).1)
          ((inL b).mp (mem_inter.mp hb').1) (mem_filter.mp (mem_inter.mp ha).2).2
          (mem_filter.mp (mem_inter.mp hb').2).2
        exact (mem_sdiff.mp hi).2 ((inL i).mpr (e.symm ▸ hits.1))
      have atMost : (∑ a ∈ L ∩ members (line i j), w a) ≤ 1 := by
        calc
          _ ≤ ∑ _ ∈ L ∩ members (line i j), (1 : ℝ) := sum_le_sum fun a _ => unit a
          _ = ((L ∩ members (line i j)).card : ℝ) := by simp
          _ ≤ 1 := by exact_mod_cast thin
      have h := sum_sdiff (show L ∩ members (line i j) ⊆ L from inter_subset_left) (f := w)
      have diff : L \ (L ∩ members (line i j)) = L \ members (line i j) := by ext a; simp
      rw [diff] at h
      change _ + _ = m at h
      linarith)
    rw [outsider] at outCount
    linarith
  · have h := mul_nonpos_of_nonpos_of_nonneg (show 3 * (m - 1) ≤ 0 by linarith)
      (mul_nonneg nonnegO (by linarith : 0 ≤ total - 1))
    linarith [cubeNN S S S]

/-! ## 3. One shared OOD probe: weighted triples summed over all replies -/

abbrev Three (X : Type*) := X × X × X

def entries {X Y : Type*} (f : X → Y) (t : Three X) : Three Y :=
  (f t.1, f t.2.1, f t.2.2)

def distinctScalars {F : Type*} (r : Three F) : Prop :=
  r.2.1 ≠ r.1 ∧ r.2.2 ≠ r.1 ∧ r.2.2 ≠ r.2.1

/-- Discrepancy of the third child from the line through the first two children. -/
def discrepancy {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (r : Three F) (h : Three M) : M :=
  h.2.2 - (h.1 + (r.2.2 - r.1) • ((r.2.1 - r.1)⁻¹ • (h.2.1 - h.1)))

def onReply {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (φ : M →ₗ[F] F) (p : F × F) (r : Three F) (h : Three M) : Prop :=
  p.1 + r.1 • p.2 = φ h.1 ∧ p.1 + r.2.1 • p.2 = φ h.2.1 ∧ p.1 + r.2.2 • p.2 = φ h.2.2

def pointWeight {F M : Type*} (ω : F → M → ℝ) (r : Three F) (h : Three M) : ℝ :=
  ω r.1 h.1 * ω r.2.1 h.2.1 * ω r.2.2 h.2.2

/-- A triple with distinct scalars admits a (unique) reply pair `p` iff `φ (discrepancy r h) = 0`. -/
theorem triple_reply_iff {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (φ : M →ₗ[F] F) {r : Three F} (hr : r.2.1 ≠ r.1) (h : Three M) :
    (∃! p : F × F, onReply φ p r h) ↔ φ (discrepancy r h) = 0 := by
  let slope := (r.2.1 - r.1)⁻¹ * (φ h.2.1 - φ h.1)
  let p₀ : F × F := (φ h.1 - r.1 * slope, slope)
  have hdis : φ (discrepancy r h) = φ h.2.2 - (p₀.1 + r.2.2 * p₀.2) := by
    simp only [discrepancy, map_sub, map_add, map_smul, smul_eq_mul, p₀, slope]
    ring
  have hp1 : p₀.1 + r.1 • p₀.2 = φ h.1 := by simp [p₀, smul_eq_mul]
  have hp2 : p₀.1 + r.2.1 • p₀.2 = φ h.2.1 := by
    simp only [p₀, slope, smul_eq_mul]
    have hne : r.2.1 - r.1 ≠ 0 := sub_ne_zero.mpr hr
    field_simp [hne]
    ring
  constructor
  · rintro ⟨p, hp, _⟩
    have heq := two_fold_values_injective hr (hp.1.trans hp1.symm) (hp.2.1.trans hp2.symm)
    have h3 : p₀.1 + r.2.2 * p₀.2 = φ h.2.2 := by
      rw [← heq.1, ← heq.2]; simpa [smul_eq_mul] using hp.2.2
    rw [hdis, h3, sub_self]
  · intro h0
    refine ⟨p₀, ⟨hp1, hp2, ?_⟩, fun q hq => ?_⟩
    · rw [hdis, sub_eq_zero] at h0
      simpa [smul_eq_mul] using h0.symm
    · have heq := two_fold_values_injective hr (hq.1.trans hp1.symm) (hq.2.1.trans hp2.symm)
      exact Prod.ext heq.1 heq.2

private theorem offGraph {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {v : F → M} {i j k : F} (off : offLine id v i j k ≠ 0) :
    distinctScalars (i, j, k) ∧ discrepancy (i, j, k) (v i, v j, v k) ≠ 0 := by
  have miss : ¬ ∃ l, onCodeLine l i (v i) ∧ onCodeLine l j (v j) ∧ onCodeLine l k (v k) :=
    fun ok => by simp [offLine, ok] at off
  have pair (a b : F) : ∃ l, onCodeLine l a (v a) ∧ onCodeLine l b (v b) := by
    by_cases h : b = a
    · subst b; exact ⟨(v a, 0), by simp [onCodeLine], by simp [onCodeLine]⟩
    · exact ⟨_, anchors h _ _⟩
  have ij : j ≠ i := by rintro rfl; obtain ⟨l, x, y⟩ := pair j k; exact miss ⟨l, x, x, y⟩
  have ik : k ≠ i := by rintro rfl; obtain ⟨l, x, y⟩ := pair k j; exact miss ⟨l, x, y, x⟩
  have jk : k ≠ j := by rintro rfl; obtain ⟨l, x, y⟩ := pair i k; exact miss ⟨l, x, y, y⟩
  refine ⟨⟨ij, ik, jk⟩, fun eq => ?_⟩
  have h₃ := sub_eq_zero.mp eq
  have hs := anchors ij (v i) (v j)
  refine miss ⟨_, hs.1, hs.2, ?_⟩
  change (v i - i • _) + k • _ = v k
  change v k = v i + (k - i) • _ at h₃
  rw [h₃, sub_smul]; abel

private theorem cover_selection {F M : Type*} [Field F] [Fintype F]
    [AddCommGroup M] [Module F M] [Fintype M]
    (φ : M →ₗ[F] F) (p : F × F) (v : F → M) (w : F → ℝ) (ω : F → M → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hω : ∀ r h, 0 ≤ ω r h)
    (le : ∀ r, w r ≤ ω r (v r)) (fit : ∀ r, w r ≠ 0 → p.1 + r • p.2 = φ (v r)) (r : Three F) :
    w r.1 * w r.2.1 * w r.2.2 * (offLine id v r.1 r.2.1 r.2.2 : ℝ) ≤
      ∑ h : Three M, if distinctScalars r ∧ discrepancy r h ≠ 0 ∧ onReply φ p r h
        then pointWeight ω r h else 0 := by
  have positive (h : Three M) : 0 ≤ pointWeight ω r h :=
    mul_nonneg (mul_nonneg (hω _ _) (hω _ _)) (hω _ _)
  have terms (h : Three M) : 0 ≤
      if distinctScalars r ∧ discrepancy r h ≠ 0 ∧ onReply φ p r h then pointWeight ω r h else 0 := by
    split <;> simp [positive]
  by_cases off : offLine id v r.1 r.2.1 r.2.2 = 0
  · simpa [off] using sum_nonneg fun h _ => terms h
  by_cases nz : w r.1 ≠ 0 ∧ w r.2.1 ≠ 0 ∧ w r.2.2 ≠ 0
  · have ok := offGraph off
    have pass : onReply φ p r (entries v r) := ⟨fit _ nz.1, fit _ nz.2.1, fit _ nz.2.2⟩
    have onew : offLine id v r.1 r.2.1 r.2.2 = 1 := by
      have hno : ¬ ∃ l, onCodeLine l (id r.1) (v r.1) ∧ onCodeLine l (id r.2.1) (v r.2.1) ∧
          onCodeLine l (id r.2.2) (v r.2.2) := by
        rintro ⟨⟨a, b⟩, h1, h2, h3⟩
        simp [offLine] at off
        exact off a b h1 h2 h3
      simp only [offLine, hno, ↓reduceIte]
    have weights : w r.1 * w r.2.1 * w r.2.2 ≤ pointWeight ω r (entries v r) :=
      mul_le_mul (mul_le_mul (le _) (le _) (hw _) (hω _ _)) (le _) (hw _)
        (mul_nonneg (hω _ _) (hω _ _))
    have bound := single_le_sum (s := (univ : Finset (Three M))) (fun h _ => terms h)
      (mem_univ (entries v r))
    have good : distinctScalars r ∧ discrepancy r (entries v r) ≠ 0 ∧ onReply φ p r (entries v r) :=
      ⟨ok.1, ok.2, pass⟩
    have hite : (if distinctScalars r ∧ discrepancy r (entries v r) ≠ 0 ∧ onReply φ p r (entries v r)
        then pointWeight ω r (entries v r) else 0) = pointWeight ω r (entries v r) := by simp [good]
    rw [hite] at bound
    simpa only [onew, Nat.cast_one, mul_one] using weights.trans bound
  · push Not at nz
    by_cases x : w r.1 = 0
    · simpa [x] using sum_nonneg fun h _ => terms h
    by_cases y : w r.2.1 = 0
    · simpa [y] using sum_nonneg fun h _ => terms h
    have z := nz x y
    simpa [z] using sum_nonneg fun h _ => terms h

/-- Sum the weighted excess over *all* replies `p : F × F` at a fixed probe `φ`:
each noncollinear triple enters at most once (only when `φ (discrepancy r h) = 0`). -/
theorem weighted_probe_at {F M : Type*} [Field F] [Fintype F]
    [AddCommGroup M] [Module F M] [Fintype M]
    (φ : M →ₗ[F] F) (pick : F × F → F → M) (w : F × F → F → ℝ) (ω : F → M → ℝ)
    (B : ℝ) (hb : 1 < B) (hw : ∀ p r, 0 ≤ w p r) (unit : ∀ p r, w p r ≤ 1)
    (hω : ∀ r h, 0 ≤ ω r h) (le : ∀ p r, w p r ≤ ω r (pick p r))
    (fit : ∀ p r, w p r ≠ 0 → p.1 + r • p.2 = φ (pick p r))
    (line : ∀ p l, (∑ r ∈ univ.filter (fun r => onCodeLine l r (pick p r)), w p r) ≤ B) :
    tripleFactor B * (∑ p, max 0 ((∑ r, w p r) - B)) ≤
      ∑ r : Three F, ∑ h : Three M,
        if distinctScalars r ∧ discrepancy r h ≠ 0 ∧ φ (discrepancy r h) = 0
        then pointWeight ω r h else 0 := by
  let term (p : F × F) (r : Three F) (h : Three M) :=
    if distinctScalars r ∧ discrepancy r h ≠ 0 ∧ onReply φ p r h then pointWeight ω r h else 0
  have each (p) : tripleFactor B * max 0 ((∑ r, w p r) - B) ≤ ∑ r, ∑ h, term p r h := by
    apply (weighted_code_line_triples_all id (pick p) Function.injective_id
      (w p) (hw p) (unit p) B hb (line p)).trans
    have cov := sum_le_sum (s := (univ : Finset (Three F))) (fun r _ =>
      cover_selection φ p (pick p) (w p) ω (hw p) hω (le p) (fit p) r)
    simpa only [Fintype.sum_prod_type, term] using cov
  rw [mul_sum]
  apply (sum_le_sum fun p _ => each p).trans
  rw [sum_comm]
  apply sum_le_sum; intro r _
  rw [sum_comm]
  apply sum_le_sum; intro h _
  by_cases geom : distinctScalars r ∧ discrepancy r h ≠ 0
  · have uniq := triple_reply_iff φ geom.1.1 h
    by_cases zero : φ (discrepancy r h) = 0
    · obtain ⟨a, ha, only⟩ := uniq.mpr zero
      have eq (p : F × F) : onReply φ p r h ↔ p = a := ⟨fun hp => only p hp, fun e => e ▸ ha⟩
      simp [term, geom.1, geom.2, zero, eq]
    · have no (p : F × F) : ¬ onReply φ p r h := by
        intro pass
        apply zero (uniq.mp ⟨p, pass, fun q hq => ?_⟩)
        have heq := two_fold_values_injective geom.1.1 (hq.1.trans pass.1.symm)
          (hq.2.1.trans pass.2.1.symm)
        exact Prod.ext heq.1 heq.2
      simp [term, zero, no]
  · by_cases d : distinctScalars r
    · have e : discrepancy r h = 0 := by by_contra hn; exact geom ⟨d, hn⟩
      simp [term, e]
    · simp [term, d]

/-- Probability that probe `z ~ d` annihilates a fixed discrepancy `e : M`. -/
def collisionMass {F M Z : Type*} [Field F] [AddCommGroup M] [Module F M]
    (d : Draw Z) (φ : Z → M →ₗ[F] F) (e : M) : ℝ :=
  d.prob (fun z => φ z e = 0)

/-- Exact pre-probe triple moment over all noncollinear triples `(r, h)`. -/
def tripleMoment {F M Z : Type*} [Field F] [Fintype F] [AddCommGroup M] [Module F M] [Fintype M]
    (d : Draw Z) (φ : Z → M →ₗ[F] F) (ω : F → M → ℝ) : ℝ :=
  ∑ r : Three F, ∑ h : Three M,
    if distinctScalars r ∧ discrepancy r h ≠ 0 then
      pointWeight ω r h * collisionMass d φ (discrepancy r h)
    else 0

/-- **Averaged One-Shared-OOD-Probe Inequality:** -/
theorem weighted_probe_average {F M Z : Type*} [Field F] [Fintype F]
    [AddCommGroup M] [Module F M] [Fintype M]
    (d : Draw Z) (φ : Z → M →ₗ[F] F) (pick : Z → F × F → F → M)
    (w : Z → F × F → F → ℝ) (ω : F → M → ℝ) (B : ℝ) (hb : 1 < B)
    (hw : ∀ z p r, 0 ≤ w z p r) (unit : ∀ z p r, w z p r ≤ 1)
    (hω : ∀ r h, 0 ≤ ω r h) (le : ∀ z p r, w z p r ≤ ω r (pick z p r))
    (fit : ∀ z p r, w z p r ≠ 0 → p.1 + r • p.2 = φ z (pick z p r))
    (line : ∀ z p l, (∑ r ∈ univ.filter (fun r => onCodeLine l r (pick z p r)), w z p r) ≤ B) :
    tripleFactor B * d.mean (fun z => ∑ p, max 0 ((∑ r, w z p r) - B)) ≤
      tripleMoment d φ ω := by
  rw [← d.mean_scale]
  apply (d.mean_mono fun z _ => weighted_probe_at (φ z) (pick z) (w z) ω B hb
    (hw z) (unit z) hω (le z) (fit z) (line z)).trans
  unfold tripleMoment collisionMass Draw.prob Draw.mean
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_le_sum; intro r _
  rw [sum_comm]
  apply sum_le_sum; intro h _
  by_cases geom : distinctScalars r ∧ discrepancy r h ≠ 0
  · conv_rhs => simp [geom]
    apply le_of_eq
    apply sum_congr rfl; intro z _
    by_cases hit : φ z (discrepancy r h) = 0
    · simp [geom.1, geom.2, hit, mul_comm]
    · simp [geom.1, geom.2, hit]
  · by_cases distinct : distinctScalars r
    · have zero : discrepancy r h = 0 := by by_contra hn; exact geom ⟨distinct, hn⟩
      simp [zero]
    · simp [distinct]

theorem triple_moment_le_cube {F M Z : Type*} [Field F] [Fintype F]
    [AddCommGroup M] [Module F M] [Fintype M]
    (d : Draw Z) (φ : Z → M →ₗ[F] F) (ω : F → M → ℝ)
    (κ : ℝ) (hκ : 0 ≤ κ) (hω : ∀ r h, 0 ≤ ω r h)
    (collide : ∀ e ≠ 0, collisionMass d φ e ≤ κ) :
    tripleMoment d φ ω ≤ κ * (∑ r, ∑ h, ω r h) ^ 3 := by
  have positive (r : Three F) (h : Three M) : 0 ≤ pointWeight ω r h :=
    mul_nonneg (mul_nonneg (hω _ _) (hω _ _)) (hω _ _)
  unfold tripleMoment
  calc
    _ ≤ ∑ r : Three F, ∑ h : Three M, κ * pointWeight ω r h := by
      apply sum_le_sum; intro r _
      apply sum_le_sum; intro h _
      split_ifs with geom
      · rw [mul_comm κ]
        exact mul_le_mul_of_nonneg_left (collide _ geom.2) (positive _ _)
      · exact mul_nonneg hκ (positive _ _)
    _ = _ := by
      simp only [Fintype.sum_prod_type, pointWeight, ← Finset.mul_sum,
        ← Finset.sum_mul, pow_succ, pow_zero, one_mul, mul_assoc]

/-! ## 4. One-fold setup on a partial received word (`FoldSetup`) and exact probe charge -/

/-- Coding data for one binary scalar fold on a paired partial received word `W : D → Option (α × α)`. -/
structure FoldSetup (F D α M Z Msg : Type) [Field F] [Fintype F] [Fintype D] [Fintype M]
    [AddCommGroup α] [Module F α] [AddCommGroup M] [Module F M] where
  W : D → Option (α × α)
  enc : M →ₗ[F] (D → α)
  Γ : Finset (Claim F (M × M))
  probe : Z → M →ₗ[F] F
  residual : Msg → F → M → F
  f : ℕ
  A : ℕ
  floor_lt : f < A
  top_le : A ≤ Fintype.card D

namespace FoldSetup

variable {F D α M Z Msg : Type} [Field F] [Fintype F] [Fintype D] [Fintype M]
  [AddCommGroup α] [Module F α] [AddCommGroup M] [Module F M]
variable (S : FoldSetup F D α M Z Msg)

def parentEnc : M × M → D → α × α := fun p x => (S.enc p.1 x, S.enc p.2 x)

def parentMax : ℕ := bestAgreement S.parentEnc S.W S.Γ

def parentScore : ℝ := score S.f S.A S.parentEnc S.W S.Γ

/-- Child claims after sumcheck message `g`, probe `z`, reply `p = (y_U, y_V)`, and fold scalar `r`. -/
def foldClaims (g : Msg) (z : Z) (p : F × F) (r : F) : Finset (Claim F M) :=
  {(0, S.residual g r), (p.1 + r * p.2, fun h => S.probe z h)}

def foldScore (g : Msg) (z : Z) (p : F × F) (r : F) : ℝ :=
  score S.f S.A S.enc (foldPartial r S.W) (S.foldClaims g z p r)

def actualGain (g : Msg) (z : Z) (p : F × F) (r : F) : ℝ :=
  max (S.foldScore g z p r - S.parentScore) 0

def replyGain (g : Msg) (z : Z) (p : F × F) : ℝ :=
  (Draw.uniform F).mean (S.actualGain g z p)

/-- Pre-probe candidate weight at `(r, h)`. -/
def candidateWeight (g : Msg) (r : F) (h : M) : ℝ :=
  if S.residual g r h = 0 then
    ((min S.A (childAgreement S.enc S.W (r, h)).card - max S.f S.parentMax : ℕ) : ℝ) /
      ((S.A - S.f : ℕ) : ℝ)
  else 0

theorem candidateWeight_nonneg (g : Msg) (r : F) (h : M) : 0 ≤ S.candidateWeight g r h := by
  unfold candidateWeight; split <;> positivity

theorem child_attains_gain (g : Msg) (z : Z) (p : F × F) (r : F) :
    ∃ h : M, S.actualGain g z p r ≤ S.candidateWeight g r h ∧
      (S.actualGain g z p r ≠ 0 →
        S.residual g r h = 0 ∧ p.1 + r • p.2 = S.probe z h ∧
        S.actualGain g z p r = S.candidateWeight g r h) := by
  by_cases nz : S.actualGain g z p r = 0
  · exact ⟨0, nz ▸ S.candidateWeight_nonneg g r 0, by simp [nz]⟩
  let good := univ.filter (Satisfies (S.foldClaims g z p r))
  let agree := fun h : M => (agreeSet (foldPartial r S.W) (S.enc h)).card
  have value : S.actualGain g z p r =
      ((min S.A (good.sup agree) - max S.f S.parentMax : ℕ) : ℝ) / ((S.A - S.f : ℕ) : ℝ) :=
    agreementValue_gain S.f S.A _ _
  have inhabited : good.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at value
    simp at value
    exact nz value
  obtain ⟨h, hh, best⟩ := good.exists_mem_eq_sup inhabited agree
  have valid := (mem_filter.mp hh).2
  have ordinary : S.residual g r h = 0 := valid (0, S.residual g r) (by simp [foldClaims])
  have ood : S.probe z h = p.1 + r * p.2 :=
    valid (p.1 + r * p.2, fun m => S.probe z m) (by simp [foldClaims])
  have eq : S.actualGain g z p r = S.candidateWeight g r h := by
    rw [value, best]; simp only [candidateWeight, ordinary, ↓reduceIte]; rfl
  exact ⟨h, eq.le, fun _ => ⟨ordinary, by simpa [smul_eq_mul] using ood.symm, eq⟩⟩

def chosen (g : Msg) (z : Z) (p : F × F) (r : F) : M :=
  (S.child_attains_gain g z p r).choose

theorem gain_le_one (g : Msg) (z : Z) (p : F × F) (r : F) : S.actualGain g z p r ≤ 1 := by
  have child : S.foldScore g z p r ≤ 1 := score_le_one S.floor_lt _ _ _
  have parent : 0 ≤ S.parentScore := score_nonneg _ _ _ _ _
  exact max_le (by linarith) zero_le_one

/-- Ordinary sumcheck root bound on failing parent lines. -/
def RootBound (g : Msg) (degree : ℕ) : Prop :=
  ∀ l : M × M, ¬ Satisfies S.Γ l →
    (univ.filter fun r : F => S.residual g r (l.1 + r • l.2) = 0).card ≤ degree

theorem roots_of_polynomial (g : Msg) (degree : ℕ)
    (identity : ∀ l : M × M, ¬ Satisfies S.Γ l →
      ∃ p : Polynomial F, p ≠ 0 ∧ p.natDegree ≤ degree ∧
        ∀ r, S.residual g r (l.1 + r • l.2) = p.eval r) :
    S.RootBound g degree := by
  intro l invalid
  obtain ⟨p, hp, deg, evaluate⟩ := identity l invalid
  apply le_trans _ deg
  apply Polynomial.card_le_degree_of_subset_roots
  intro r hr
  exact (Polynomial.mem_roots hp).2 ((evaluate r).symm.trans (mem_filter.mp hr).2)

/-- **Line Hypothesis for Weighted Triples:**
valid lines spend their partial-word agreement allowance `≤ (n - f) / (A - f) ≤ B`;
invalid lines spend their sumcheck roots `≤ degree ≤ B`. -/
theorem selected_line (g : Msg) (z : Z) (p : F × F) (degree : ℕ) (roots : S.RootBound g degree)
    (B : ℝ) (hd : (degree : ℝ) ≤ B)
    (geometry : ((Fintype.card D - S.f : ℕ) : ℝ) / ((S.A - S.f : ℕ) : ℝ) ≤ B)
    (l : M × M) :
    (∑ r ∈ univ.filter (fun r => onCodeLine l r (S.chosen g z p r)), S.actualGain g z p r) ≤ B := by
  let R := univ.filter fun r => onCodeLine l r (S.chosen g z p r)
  let w := S.actualGain g z p
  let active := R.filter fun r => w r ≠ 0
  have discard : ∑ r ∈ R, w r = ∑ r ∈ active, w r := (sum_filter_ne_zero R).symm
  change ∑ r ∈ R, w r ≤ B
  rw [discard]
  have data (r) (hr : r ∈ active) :
      S.residual g r (l.1 + r • l.2) = 0 ∧
      w r = S.candidateWeight g r (l.1 + r • l.2) := by
    have nz : w r ≠ 0 := (mem_filter.mp hr).2
    have on : onCodeLine l r (S.chosen g z p r) := (mem_filter.mp (mem_filter.mp hr).1).2
    have h := (S.child_attains_gain g z p r).choose_spec.2 nz
    change l.1 + r • l.2 = S.chosen g z p r at on
    rw [on]
    exact ⟨h.1, h.2.2⟩
  by_cases valid : Satisfies S.Γ l
  · have hb : (parentAgreement S.enc S.W l).card ≤ S.parentMax :=
      agreement_le_best S.parentEnc S.W S.Γ l valid
    have budget := valid_parent_line_gain S.enc S.W l S.f S.A S.parentMax hb active
    have count : ∑ r ∈ active,
        (min S.A (childAgreement S.enc S.W (r, l.1 + r • l.2)).card - max S.f S.parentMax) ≤
        Fintype.card D - S.f :=
      budget.trans (Nat.sub_le_sub_left (le_max_left _ _) _)
    calc
      ∑ r ∈ active, w r
          = ∑ r ∈ active,
              ((min S.A (childAgreement S.enc S.W (r, l.1 + r • l.2)).card -
                max S.f S.parentMax : ℕ) : ℝ) / ((S.A - S.f : ℕ) : ℝ) := by
            apply sum_congr rfl; intro r hr
            rw [(data r hr).2]; simp only [candidateWeight, (data r hr).1, ↓reduceIte]
      _ ≤ ((Fintype.card D - S.f : ℕ) : ℝ) / ((S.A - S.f : ℕ) : ℝ) := by
            rw [← sum_div]
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast count
      _ ≤ B := geometry
  · have subset : active ⊆ univ.filter fun r : F => S.residual g r (l.1 + r • l.2) = 0 :=
      fun r hr => mem_filter.mpr ⟨mem_univ _, (data r hr).1⟩
    calc
      ∑ r ∈ active, w r ≤ ∑ _r ∈ active, (1 : ℝ) := sum_le_sum fun r _ => S.gain_le_one g z p r
      _ = (active.card : ℝ) := by simp
      _ ≤ (degree : ℝ) := by exact_mod_cast (card_le_card subset).trans (roots l valid)
      _ ≤ B := hd

/-- Pre-probe candidate pool at agreement level `j`: pairs `(r, h)` passing the residual
with agreement `≥ j > parentMax`. -/
def pool (g : Msg) (j : ℕ) : Finset (F × M) :=
  univ.filter fun t => S.parentMax < j ∧ j ≤ (childAgreement S.enc S.W t).card ∧
    S.residual g t.1 t.2 = 0

/-- Exact orphan predicate (child `(r, h)` at level `j` whose agreement set is not covered
by any parent line `(u, v)` with `u + r • v = h`). -/
def IsOrphan (j : ℕ) (t : F × M) : Prop :=
  j ≤ (childAgreement S.enc S.W t).card ∧
    ∀ l : M × M, l.1 + t.1 • l.2 = t.2 →
      ¬ (childAgreement S.enc S.W t ⊆ parentAgreement S.enc S.W l)

def parentList (j : ℕ) : Finset (M × M) :=
  univ.filter fun l => j ≤ (parentAgreement S.enc S.W l).card

theorem mass_levels (g : Msg) :
    (∑ r, ∑ h, S.candidateWeight g r h) =
      (∑ j ∈ Ioc S.f S.A, ((S.pool g j).card : ℝ)) / ((S.A - S.f : ℕ) : ℝ) := by
  have weight_levels (t : F × M) :
      S.candidateWeight g t.1 t.2 =
        (∑ j ∈ Ioc S.f S.A, if t ∈ S.pool g j then (1 : ℝ) else 0) / ((S.A - S.f : ℕ) : ℝ) := by
    by_cases residual : S.residual g t.1 t.2 = 0
    · have levels : (Ioc S.f S.A).filter (fun j => t ∈ S.pool g j) =
          Ioc (max S.f S.parentMax) (min S.A (childAgreement S.enc S.W t).card) := by
        ext j; simp [pool, residual, and_assoc, and_left_comm, and_comm]
      simp only [candidateWeight, residual, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul,
        mul_one, levels, Nat.card_Ioc]
    · simp [candidateWeight, pool, residual]
  have flatten : (∑ r, ∑ h, S.candidateWeight g r h) = ∑ t : F × M, S.candidateWeight g t.1 t.2 :=
    (Fintype.sum_prod_type (fun t : F × M => S.candidateWeight g t.1 t.2)).symm
  rw [flatten]
  simp_rw [weight_levels]
  rw [← sum_div, sum_comm]
  congr 1; apply sum_congr rfl; intro j _; simp

/-- **Pool Size Decomposition:**
every pre-probe pair in `pool g j` is either an orphan or a sumcheck root on a failing
jointly-close parent line. -/
theorem pool_card (g : Msg) (j degree : ℕ) (roots : S.RootBound g degree) :
    (S.pool g j).card ≤
      (univ.filter (S.IsOrphan j)).card + (S.parentList j).card * degree := by
  let orphans := univ.filter (S.IsOrphan j)
  let fails := (S.parentList j).filter fun l => ¬ Satisfies S.Γ l
  let line (l : M × M) := (univ.filter fun r : F => S.residual g r (l.1 + r • l.2) = 0).image
    fun r => (r, l.1 + r • l.2)
  have on (l) (hl : l ∈ fails) : (line l).card ≤ degree :=
    card_image_le.trans (roots l (mem_filter.mp hl).2)
  have cover : S.pool g j ⊆ orphans ∪ fails.biUnion line := by
    rintro ⟨r, h⟩ ht
    obtain ⟨absent, close, ordinary⟩ := (mem_filter.mp ht).2
    by_cases orphan : S.IsOrphan j (r, h)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, orphan⟩)
    · unfold IsOrphan at orphan
      push Not at orphan
      obtain ⟨l, equation, hsub⟩ := orphan close
      have closel : j ≤ (parentAgreement S.enc S.W l).card := close.trans (card_le_card hsub)
      have invalid : ¬ Satisfies S.Γ l := fun valid =>
        not_le_of_gt absent (closel.trans (agreement_le_best S.parentEnc S.W S.Γ l valid))
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨l, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, closel⟩, invalid⟩, ?_⟩
      apply mem_image.mpr
      exact ⟨r, mem_filter.mpr ⟨mem_univ _, equation ▸ ordinary⟩, Prod.ext rfl equation⟩
  calc
    (S.pool g j).card ≤ (orphans ∪ fails.biUnion line).card := card_le_card cover
    _ ≤ orphans.card + (fails.biUnion line).card := card_union_le _ _
    _ ≤ orphans.card + ∑ l ∈ fails, (line l).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ orphans.card + ∑ _l ∈ fails, degree := Nat.add_le_add_left (sum_le_sum on) _
    _ ≤ orphans.card + (S.parentList j).card * degree := by
          simp only [sum_const, nsmul_eq_mul]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))) _

/-- **Exact One-Shared-OOD-Probe Charge:**
`𝔼_{z ~ d}[∑_{p ∈ F²} max(replyGain(g, z, p) - B / |F|, 0)] ≤ tripleMoment / (tripleFactor B * |F|)`. -/
theorem probe_charge_exact (d : Draw Z) (g : Msg) (degree : ℕ) (roots : S.RootBound g degree)
    (B : ℝ) (hb : 1 < B) (hd : (degree : ℝ) ≤ B)
    (geometry : ((Fintype.card D - S.f : ℕ) : ℝ) / ((S.A - S.f : ℕ) : ℝ) ≤ B) :
    d.mean (fun z => ∑ p, max (S.replyGain g z p - B / (Fintype.card F : ℝ)) 0) ≤
      tripleMoment d S.probe (S.candidateWeight g) / (tripleFactor B * (Fintype.card F : ℝ)) := by
  let w := S.actualGain g
  let ω := S.candidateWeight g
  have moment := weighted_probe_average d S.probe (S.chosen g) w ω B hb
    (fun _ _ _ => le_max_right _ 0) (S.gain_le_one g) (S.candidateWeight_nonneg g)
    (fun z p r => (S.child_attains_gain g z p r).choose_spec.1)
    (fun z p r h => ((S.child_attains_gain g z p r).choose_spec.2 h).2.1)
    (fun z p => S.selected_line g z p degree roots B hd geometry)
  have q : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have den : 0 < tripleFactor B * (Fintype.card F : ℝ) := mul_pos (tripleFactor_pos hb) q
  have scalar (z p) : max (S.replyGain g z p - B / (Fintype.card F : ℝ)) 0 =
      (Fintype.card F : ℝ)⁻¹ * max 0 ((∑ r, w z p r) - B) := by
    have hmean : S.replyGain g z p = (∑ r, w z p r) / (Fintype.card F : ℝ) :=
      Draw.mean_uniform _
    rw [hmean, ← sub_div, div_eq_inv_mul, mul_max_of_nonneg _ _ (inv_nonneg.mpr q.le),
      mul_zero, max_comm]
  simp_rw [scalar, ← mul_sum]
  rw [d.mean_scale, le_div_iff₀ den]
  calc
    (Fintype.card F : ℝ)⁻¹ * d.mean (fun z => ∑ p, max 0 ((∑ r, w z p r) - B)) *
        (tripleFactor B * (Fintype.card F : ℝ))
        = tripleFactor B * d.mean (fun z => ∑ p, max 0 ((∑ r, w z p r) - B)) := by
          field_simp [q.ne']
    _ ≤ tripleMoment d S.probe ω := moment

/-- **Parameter-Only One-Shared-OOD-Probe Charge** from level-wise pool bounds `J : ℕ → ℕ`
and probe collision bound `κ`. -/
theorem probe_charge (d : Draw Z) (g : Msg) (degree : ℕ) (roots : S.RootBound g degree)
    (B κ : ℝ) (hb : 1 < B) (hd : (degree : ℝ) ≤ B) (hκ : 0 ≤ κ)
    (geometry : ((Fintype.card D - S.f : ℕ) : ℝ) / ((S.A - S.f : ℕ) : ℝ) ≤ B)
    (collide : ∀ e ≠ 0, collisionMass d S.probe e ≤ κ)
    (J : ℕ → ℕ) (leJ : ∀ j ∈ Ioc S.f S.A, (S.pool g j).card ≤ J j) :
    d.mean (fun z => ∑ p, max (S.replyGain g z p - B / (Fintype.card F : ℝ)) 0) ≤
      κ * ((∑ j ∈ Ioc S.f S.A, (J j : ℝ)) / ((S.A - S.f : ℕ) : ℝ)) ^ 3 /
        (tripleFactor B * (Fintype.card F : ℝ)) := by
  apply (S.probe_charge_exact d g degree roots B hb hd geometry).trans
  apply div_le_div_of_nonneg_right _ (mul_nonneg (tripleFactor_pos hb).le (by positivity))
  apply (triple_moment_le_cube d S.probe _ κ hκ (S.candidateWeight_nonneg g) collide).trans
  rw [S.mass_levels g]
  apply mul_le_mul_of_nonneg_left _ hκ
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun j hj => by exact_mod_cast leJ j hj

end FoldSetup
end
end Drift.Coding
