module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Affine lines in a vector space. The sharp counting proof is adapted from
    Epoch's Codex/drift/Drift/Coding/Triples.lean. This module uses only Mathlib.
    The first two points determine the reply. A third point off their line
    forces a nonzero vector into the probe kernel. -/
@[expose] public section
namespace DriftLab.Coding
open Finset
open scoped BigOperators Classical
noncomputable section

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
  have hv : v₁ = v₂ := by
    have e := congrArg ((b - a)⁻¹ • ·) hsub
    simpa [smul_smul, sub_ne_zero.mpr hne, sub_eq_zero] using e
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

def onReply {F M Y : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup Y] [Module F Y]
    (φ : M →ₗ[F] Y) (p : Y × Y) (r : Three F) (h : Three M) : Prop :=
  p.1 + r.1 • p.2 = φ h.1 ∧ p.1 + r.2.1 • p.2 = φ h.2.1 ∧ p.1 + r.2.2 • p.2 = φ h.2.2

def pointWeight {F M : Type*} (ω : F → M → ℝ) (r : Three F) (h : Three M) : ℝ :=
  ω r.1 h.1 * ω r.2.1 h.2.1 * ω r.2.2 h.2.2

/-- A triple with distinct scalars admits a (unique) reply pair `p` iff `φ (discrepancy r h) = 0`. -/
theorem triple_reply_iff {F M Y : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup Y] [Module F Y]
    (φ : M →ₗ[F] Y) {r : Three F} (hr : r.2.1 ≠ r.1) (h : Three M) :
    (∃! p : Y × Y, onReply φ p r h) ↔ φ (discrepancy r h) = 0 := by
  let p₀ := through r.1 r.2.1 (φ h.1) (φ h.2.1)
  have first : onCodeLine p₀ r.1 (φ h.1) ∧ onCodeLine p₀ r.2.1 (φ h.2.1) :=
    anchors hr _ _
  have third : φ (discrepancy r h) = 0 ↔ onCodeLine p₀ r.2.2 (φ h.2.2) := by
    simp only [discrepancy, map_sub, map_add, map_smul, sub_eq_zero, onCodeLine,
      p₀, through, sub_smul]
    constructor <;> intro hp
    · rw [hp]; abel
    · rw [← hp]; abel
  constructor
  · rintro ⟨p, hp, _⟩
    have he : p = p₀ := same_line hr hp.1 hp.2.1 first.1 first.2
    exact third.mpr (he ▸ hp.2.2)
  · intro h₀
    exact ⟨p₀, ⟨first.1, first.2, third.mp h₀⟩,
      fun p hp => same_line hr hp.1 hp.2.1 first.1 first.2⟩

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

private theorem cover_selection {F M Y : Type*} [Field F] [Fintype F] [AddCommGroup Y] [Module F Y]
    [AddCommGroup M] [Module F M] [Fintype M]
    (φ : M →ₗ[F] Y) (p : Y × Y) (v : F → M) (w : F → ℝ) (ω : F → M → ℝ)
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

/-- Sum the weighted excess over *all* replies `p : Y × Y` at a fixed probe `φ`:
each noncollinear triple enters at most once (only when `φ (discrepancy r h) = 0`). -/
theorem weighted_probe_at {F M Y : Type*} [Field F] [Fintype F] [AddCommGroup Y] [Module F Y] [Fintype Y]
    [AddCommGroup M] [Module F M] [Fintype M]
    (φ : M →ₗ[F] Y) (pick : Y × Y → F → M) (w : Y × Y → F → ℝ) (ω : F → M → ℝ)
    (B : ℝ) (hb : 1 < B) (hw : ∀ p r, 0 ≤ w p r) (unit : ∀ p r, w p r ≤ 1)
    (hω : ∀ r h, 0 ≤ ω r h) (le : ∀ p r, w p r ≤ ω r (pick p r))
    (fit : ∀ p r, w p r ≠ 0 → p.1 + r • p.2 = φ (pick p r))
    (line : ∀ p l, (∑ r ∈ univ.filter (fun r => onCodeLine l r (pick p r)), w p r) ≤ B) :
    tripleFactor B * (∑ p, max 0 ((∑ r, w p r) - B)) ≤
      ∑ r : Three F, ∑ h : Three M,
        if distinctScalars r ∧ discrepancy r h ≠ 0 ∧ φ (discrepancy r h) = 0
        then pointWeight ω r h else 0 := by
  let term (p : Y × Y) (r : Three F) (h : Three M) :=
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
      have eq (p : Y × Y) : onReply φ p r h ↔ p = a := ⟨fun hp => only p hp, fun e => e ▸ ha⟩
      simp [term, geom.1, geom.2, zero, eq]
    · have no (p : Y × Y) : ¬ onReply φ p r h := by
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


end
end DriftLab.Coding
