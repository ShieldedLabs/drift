import Drift.Core.Draw
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Coding Foundations: Partial-Word Agreement, Column Splitting, Reed–Solomon, and Multilinear Probes

Defines the coding-theoretic primitives on partial received words `D → Option α`,
importing only `Drift.Core.Draw`:

- Total received words embed via `fun x => some (W x)`.
- Merkle-extracted words `Merkle.extractNode T ℓ root : BitPath d → Option Val` plug in
  directly with zero conversion glue.
- Every coding bound (intersection, Johnson list/mass, accidental-agreement disjointness,
  weighted triples, claim batching, and hypergeometric query hitting) holds verbatim on
  partial words.
-/

namespace Drift.Coding

open Finset Polynomial Drift.Core
open scoped BigOperators Classical

noncomputable section

/-! ## 1. Claims, agreement sets, and continuous `[f, A]` agreement score -/

/-- A public linear claim `(μ, Φ)` asserting `Φ h = μ`. -/
abbrev Claim (F M : Type*) := F × (M → F)

/-- Predicate that candidate `h` satisfies every claim in `Γ`. -/
def Satisfies {F M : Type*} (Γ : Finset (Claim F M)) (h : M) : Prop :=
  ∀ c ∈ Γ, c.2 h = c.1

/-- Positions where partial received word `W : D → Option α` matches codeword `c : D → α`. -/
def agreeSet {D α : Type*} [Fintype D] (W : D → Option α) (c : D → α) : Finset D :=
  univ.filter fun x => W x = some (c x)

@[simp] theorem mem_agreeSet {D α : Type*} [Fintype D]
    {W : D → Option α} {c : D → α} {x : D} :
    x ∈ agreeSet W c ↔ W x = some (c x) := by
  unfold agreeSet; simp

/-- Maximum agreement count over all candidates `h : M` satisfying `Γ`. -/
def bestAgreement {F D α M : Type*} [Fintype D] [Fintype M]
    (enc : M → D → α) (W : D → Option α) (Γ : Finset (Claim F M)) : ℕ :=
  (univ.filter (Satisfies Γ)).sup fun h => (agreeSet W (enc h)).card

theorem agreement_le_best {F D α M : Type*} [Fintype D] [Fintype M]
    (enc : M → D → α) (W : D → Option α) (Γ : Finset (Claim F M))
    (h : M) (valid : Satisfies Γ h) :
    (agreeSet W (enc h)).card ≤ bestAgreement enc W Γ :=
  le_sup (f := fun m => (agreeSet W (enc m)).card) (mem_filter.mpr ⟨mem_univ h, valid⟩)

/-- Continuous agreement score on the integer interval `[f, A]`:
- `0` for `a ≤ f`,
- `(a - f) / (A - f)` for `f < a < A`,
- `1` for `a ≥ A`. -/
def agreementValue (f A a : ℕ) : ℝ :=
  ((min A a - f : ℕ) : ℝ) / ((A - f : ℕ) : ℝ)

theorem agreementValue_nonneg (f A a : ℕ) : 0 ≤ agreementValue f A a := by
  unfold agreementValue; positivity

theorem agreementValue_le_one {f A : ℕ} (h : f < A) (a : ℕ) :
    agreementValue f A a ≤ 1 := by
  have den : (0 : ℝ) < ((A - f : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  rw [agreementValue, div_le_one den]
  exact_mod_cast Nat.sub_le_sub_right (min_le_left A a) f

theorem agreementValue_mono (f A : ℕ) : Monotone (agreementValue f A) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.sub_le_sub_right (min_le_min_left A hab) f

theorem agreementValue_eq_zero_of_le {f A a : ℕ} (ha : a ≤ f) :
    agreementValue f A a = 0 := by
  unfold agreementValue
  rw [Nat.sub_eq_zero_of_le ((min_le_right A a).trans ha), Nat.cast_zero, zero_div]

theorem agreementValue_eq_one_of_ge {f A a : ℕ} (hfA : f < A) (ha : A ≤ a) :
    agreementValue f A a = 1 := by
  unfold agreementValue
  rw [min_eq_left ha]
  have hpos : ((A - f : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hfA).ne'
  exact div_self hpos

/-- Exact positive score gain from agreement `b` to agreement `a`. -/
theorem agreementValue_gain (f A a b : ℕ) :
    max (agreementValue f A a - agreementValue f A b) 0 =
      ((min A a - max f b : ℕ) : ℝ) / ((A - f : ℕ) : ℝ) := by
  unfold agreementValue
  rw [← sub_div]
  have eq : (min A a - f) - (min A b - f) = min A a - max f b := by omega
  rw [← eq]
  by_cases h : min A b - f ≤ min A a - f
  · have hc : ((min A b - f : ℕ) : ℝ) ≤ ((min A a - f : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_left (div_nonneg (sub_nonneg.mpr hc) (by positivity))]
  · have hn : min A a - f ≤ min A b - f := by omega
    rw [Nat.sub_eq_zero_of_le hn, Nat.cast_zero, zero_div, max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hn)) (by positivity)

/-- Continuous agreement score `σ(W, Γ)` of partial received word `W` under claims `Γ`. -/
def score {F D α M : Type*} [Fintype D] [Fintype M]
    (f A : ℕ) (enc : M → D → α) (W : D → Option α) (Γ : Finset (Claim F M)) : ℝ :=
  agreementValue f A (bestAgreement enc W Γ)

theorem score_nonneg {F D α M : Type*} [Fintype D] [Fintype M]
    (f A : ℕ) (enc : M → D → α) (W : D → Option α) (Γ : Finset (Claim F M)) :
    0 ≤ score f A enc W Γ :=
  agreementValue_nonneg f A _

theorem score_le_one {F D α M : Type*} [Fintype D] [Fintype M]
    {f A : ℕ} (hfA : f < A) (enc : M → D → α) (W : D → Option α) (Γ : Finset (Claim F M)) :
    score f A enc W Γ ≤ 1 :=
  agreementValue_le_one hfA _

/-- Agreement interval `[f, A]` shared across a stage (`f < A ≤ |D|`). -/
structure Interval (D : Type) [Fintype D] where
  f : ℕ
  A : ℕ
  floor_lt : f < A
  top_le : A ≤ Fintype.card D

/-! ## 2. Interleaved linear codes, even–odd column splitting, and Reed–Solomon encoder -/

/-- Interleaved `m`-column linear encoder: each physical leaf holds all `m` column symbols. -/
def columns {F D H α : Type*} [Field F] [AddCommGroup H] [Module F H]
    [AddCommGroup α] [Module F α]
    (enc : H →ₗ[F] (D → α)) (m : ℕ) : (Fin m → H) →ₗ[F] (D → Fin m → α) where
  toFun h x i := enc (h i) x
  map_add' h₁ h₂ := by funext x i; exact congrFun (enc.map_add (h₁ i) (h₂ i)) x
  map_smul' r h := by funext x i; exact congrFun (enc.map_smul r (h i)) x

theorem columns_injective {F D H α : Type*} [Field F] [AddCommGroup H] [Module F H]
    [AddCommGroup α] [Module F α]
    (enc : H →ₗ[F] (D → α)) (hinj : Function.Injective enc) (m : ℕ) :
    Function.Injective (columns enc m) := by
  intro h₁ h₂ eq
  funext i; apply hinj; funext x
  exact congrFun (congrFun eq x) i

/-- Split a width-`2m` vector into its even (`2i`) and odd (`2i + 1`) width-`m` halves. -/
def evenOdd (m : ℕ) (α : Type*) : (Fin (2 * m) → α) ≃ (Fin m → α) × (Fin m → α) where
  toFun v :=
    (fun i => v ⟨2 * i.val, by omega⟩, fun i => v ⟨2 * i.val + 1, by omega⟩)
  invFun p j :=
    if h : j.val % 2 = 0 then
      p.1 ⟨j.val / 2, by omega⟩
    else
      p.2 ⟨j.val / 2, by omega⟩
  left_inv v := by
    funext ⟨j, hj⟩
    by_cases h : j % 2 = 0
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, v⟩
    ext i
    · have h : (2 * i.val) % 2 = 0 := by omega
      simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
    · have h : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega

/-- **Exact Binary Split Invariance:** splitting a `2m`-column partial word into
paired `m`-column halves `(U, V)` preserves `bestAgreement` and `score` identically,
allowing ONE shared `[f, A]` interval across an entire multi-round folding stage. -/
theorem score_evenOdd {F D H α : Type*} [Field F] [Fintype D] [Fintype H]
    [AddCommGroup H] [Module F H] [AddCommGroup α] [Module F α]
    (m f A : ℕ) (enc : H →ₗ[F] (D → α))
    (W : D → Option (Fin (2 * m) → α)) (Γ : Finset (Claim F (Fin (2 * m) → H))) :
    score f A (columns enc (2 * m)) W Γ =
      score f A (fun p x => (columns enc m p.1 x, columns enc m p.2 x))
        (fun x => (W x).map (evenOdd m α))
        (Γ.image fun c => (c.1, c.2 ∘ (evenOdd m H).symm)) := by
  let eH := evenOdd m H
  let eα := evenOdd m α
  let enc₂ : (Fin m → H) × (Fin m → H) → D → (Fin m → α) × (Fin m → α) :=
    fun p x => (columns enc m p.1 x, columns enc m p.2 x)
  have hcomm : ∀ (h : Fin (2 * m) → H) (x : D),
      eα (columns enc (2 * m) h x) = enc₂ (eH h) x := by
    intro h x; ext i <;> rfl
  have hagree : ∀ h : Fin (2 * m) → H,
      agreeSet W (columns enc (2 * m) h) =
        agreeSet (fun x => (W x).map eα) (enc₂ (eH h)) := by
    intro h; ext x
    simp only [agreeSet, mem_filter, mem_univ, true_and, ← hcomm h x]
    cases W x with
    | none => simp
    | some v => simp [eα.injective.eq_iff]
  have hsat : ∀ h : Fin (2 * m) → H,
      Satisfies Γ h ↔ Satisfies (Γ.image fun c => (c.1, c.2 ∘ eH.symm)) (eH h) := by
    intro h
    simp only [Satisfies, mem_image, forall_exists_index, and_imp]
    constructor
    · intro hG _ c hc rfl
      simpa [Function.comp, eH.symm_apply_apply] using hG c hc
    · intro hG c hc
      simpa [Function.comp, eH.symm_apply_apply] using hG _ c hc rfl
  unfold score bestAgreement
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun h hh => ?_
    rw [hagree h]
    exact le_sup (f := fun p => (agreeSet (fun x => (W x).map eα) (enc₂ p)).card)
      (mem_filter.mpr ⟨mem_univ _, (hsat h).mp (mem_filter.mp hh).2⟩)
  · refine Finset.sup_le fun p hp => ?_
    have hEq : eH (eH.symm p) = p := eH.apply_symm_apply p
    rw [← hEq, ← hagree (eH.symm p)]
    exact le_sup (f := fun h => (agreeSet W (columns enc (2 * m) h)).card)
      (mem_filter.mpr ⟨mem_univ _, (hsat (eH.symm p)).mpr (hEq.symm ▸ (mem_filter.mp hp).2)⟩)

/-- Monomial-coefficient univariate polynomial of degree `< k`. -/
def messagePolynomial {F : Type*} [Semiring F] (k : ℕ) (h : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, monomial i.val (h i)

theorem messagePolynomial_coeff {F : Type*} [Semiring F] (k : ℕ) (h : Fin k → F) (j : Fin k) :
    (messagePolynomial k h).coeff j.val = h j := by
  simp only [messagePolynomial, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  simpa only [Fin.val_inj, mem_univ, ↓reduceIte] using
    (sum_ite_eq' (s := (univ : Finset (Fin k))) (a := j) h)

theorem messagePolynomial_injective {F : Type*} [Semiring F] (k : ℕ) :
    Function.Injective (messagePolynomial (F := F) k) := by
  intro h g eq; funext i
  rw [← messagePolynomial_coeff k h i, eq, messagePolynomial_coeff]

theorem messagePolynomial_natDegree {F : Type*} [Semiring F] {k : ℕ} (h : Fin k → F) :
    (messagePolynomial k h).natDegree ≤ k - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le (h i)).trans (by omega)

/-- Concrete Reed–Solomon linear encoder of dimension `k` over evaluation domain `pos : D ↪ F`. -/
def rsEncoder {F D : Type*} [Field F] (pos : D ↪ F) (k : ℕ) : (Fin k → F) →ₗ[F] (D → F) where
  toFun h x := (messagePolynomial k h).eval (pos x)
  map_add' a b := by
    funext x
    simp [messagePolynomial, map_add, sum_add_distrib, eval_add]
  map_smul' c h := by
    funext x
    simp [messagePolynomial, eval_finsetSum, eval_monomial, Pi.smul_apply, smul_eq_mul,
      mul_sum, mul_assoc]

theorem rsEncoder_injective {F D : Type*} [Field F] [Fintype D]
    (pos : D ↪ F) {k : ℕ} (hk : 0 < k) (hsize : k ≤ Fintype.card D) :
    Function.Injective (rsEncoder pos k) := by
  intro h g eq
  apply messagePolynomial_injective k
  by_contra hne
  have hsub0 : messagePolynomial k h - messagePolynomial k g ≠ 0 := sub_ne_zero.mpr hne
  have hcard : Fintype.card D ≤ (messagePolynomial k h - messagePolynomial k g).natDegree := by
    calc
      Fintype.card D = (univ.image pos).card := (card_image_of_injective univ pos.injective).symm
      _ ≤ (messagePolynomial k h - messagePolynomial k g).natDegree := by
            apply Polynomial.card_le_degree_of_subset_roots
            intro y hy
            rcases mem_image.mp hy with ⟨x, _, rfl⟩
            exact (Polynomial.mem_roots hsub0).mpr (by
              simpa [rsEncoder, Polynomial.IsRoot, eval_sub, sub_eq_zero] using congrFun eq x)
  have hdeg : (messagePolynomial k h - messagePolynomial k g).natDegree ≤ k - 1 :=
    (natDegree_sub_le _ _).trans (max_le (messagePolynomial_natDegree h) (messagePolynomial_natDegree g))
  omega

/-- **Interleaved RS Intersection Bound (for Partial Words):**
any two distinct interleaved Reed–Solomon codewords agree with the same partial received
word `W : D → Option (Fin m → F)` on at most `k - 1` positions. -/
theorem rs_intersection {F D : Type*} [Field F] [Fintype D]
    (pos : D ↪ F) {k m : ℕ} (W : D → Option (Fin m → F))
    (h₁ h₂ : Fin m → Fin k → F) (hne : h₁ ≠ h₂) :
    (agreeSet W (columns (rsEncoder pos k) m h₁) ∩
      agreeSet W (columns (rsEncoder pos k) m h₂)).card ≤ k - 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let p := messagePolynomial k (h₁ i) - messagePolynomial k (h₂ i)
  have hp0 : p ≠ 0 := fun eq => hi (messagePolynomial_injective k (sub_eq_zero.mp eq))
  calc
    (agreeSet W (columns (rsEncoder pos k) m h₁) ∩
        agreeSet W (columns (rsEncoder pos k) m h₂)).card
        = ((agreeSet W (columns (rsEncoder pos k) m h₁) ∩
            agreeSet W (columns (rsEncoder pos k) m h₂)).map pos).card := (card_map _).symm
    _ ≤ p.natDegree := by
          apply Polynomial.card_le_degree_of_subset_roots
          intro y hy
          rcases mem_map.mp hy with ⟨x, hx, rfl⟩
          rcases mem_inter.mp hx with ⟨h1x, h2x⟩
          have h1eq := mem_agreeSet.mp h1x
          have h2eq := mem_agreeSet.mp h2x
          have heq : columns (rsEncoder pos k) m h₁ x i = columns (rsEncoder pos k) m h₂ x i :=
            congrFun (Option.some.inj (h1eq.symm.trans h2eq)) i
          exact (Polynomial.mem_roots hp0).mpr (by
            simpa [p, Polynomial.IsRoot, eval_sub, columns, rsEncoder, sub_eq_zero] using heq)
    _ ≤ k - 1 := (natDegree_sub_le _ _).trans
          (max_le (messagePolynomial_natDegree _) (messagePolynomial_natDegree _))

/-! ## 3. Multilinear OOD probe and exact Schwartz–Zippel collision bound -/

/-- Multilinear evaluation of coefficient table `c : (Fin ν → Bool) → F` at point `z : Fin ν → F`:
`∑_{b ∈ {0,1}^ν} c(b) ∏_{i : b_i = true} z_i`. -/
def multilinearEval {F : Type*} [Field F] (ν : ℕ) (z : Fin ν → F) :
    ((Fin ν → Bool) → F) →ₗ[F] F where
  toFun c := ∑ b : Fin ν → Bool, c b * ∏ i : Fin ν, if b i then z i else 1
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, RingHom.id_apply]

/-- Exact multilinear non-zero root count bound (`|F|^ν - (|F| - 1)^ν`) by induction on `ν`. -/
theorem multilinearEval_zeros_le {F : Type*} [Field F] [Fintype F] :
    ∀ (ν : ℕ) (c : (Fin ν → Bool) → F), c ≠ 0 →
      (univ.filter fun z : Fin ν → F => multilinearEval ν z c = 0).card ≤
        (Fintype.card F) ^ ν - (Fintype.card F - 1) ^ ν
  | 0, c, hc => by
      have hc0 : c Fin.elim0 ≠ 0 := fun h => hc (funext fun b => by
        have hb : b = Fin.elim0 := funext fun i => Fin.elim0 i
        rw [hb]; exact h)
      have hemp : (univ.filter fun z : Fin 0 → F => multilinearEval 0 z c = 0) = ∅ := by
        ext z
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have hsum : multilinearEval 0 z c = c Fin.elim0 := by
          unfold multilinearEval
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          have huniv : (univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
            ext b; simp [funext_iff]
          rw [huniv, sum_singleton]
          simp
        rw [hsum]; exact hc0
      rw [hemp]; simp
  | ν + 1, c, hc => by
      let c0 : (Fin ν → Bool) → F := fun b => c (Fin.cons (α := fun _ => Bool) false b)
      let c1 : (Fin ν → Bool) → F := fun b => c (Fin.cons (α := fun _ => Bool) true b)
      have hdecomp : ∀ (z : Fin (ν + 1) → F),
          multilinearEval (ν + 1) z c =
            multilinearEval ν (fun i => z i.succ) c0 +
            z 0 * multilinearEval ν (fun i => z i.succ) c1 := by
        intro z
        simp only [multilinearEval, LinearMap.coe_mk, AddHom.coe_mk]
        let e : (Bool × (Fin ν → Bool)) ≃ (Fin (ν + 1) → Bool) :=
          { toFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
            invFun := fun b => (b 0, fun i => b i.succ)
            left_inv := fun ⟨a, b⟩ => by ext <;> simp
            right_inv := fun b => by funext i; cases i using Fin.cases <;> simp }
        rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
        have htrue : ∑ b : Fin ν → Bool,
            c (Fin.cons (α := fun _ => Bool) true b) *
              ∏ i : Fin (ν + 1), (if Fin.cons (α := fun _ => Bool) true b i then z i else 1) =
            z 0 * ∑ b : Fin ν → Bool, c1 b * ∏ i : Fin ν, (if b i then z i.succ else 1) := by
          rw [mul_sum]
          apply sum_congr rfl; intro b _
          rw [Fin.prod_univ_succ]; simp [c1]; ring
        have hfalse : ∑ b : Fin ν → Bool,
            c (Fin.cons (α := fun _ => Bool) false b) *
              ∏ i : Fin (ν + 1), (if Fin.cons (α := fun _ => Bool) false b i then z i else 1) =
            ∑ b : Fin ν → Bool, c0 b * ∏ i : Fin ν, (if b i then z i.succ else 1) := by
          apply sum_congr rfl; intro b _
          rw [Fin.prod_univ_succ]; simp [c0]
        simp only [e, Equiv.coe_fn_mk]
        rw [htrue, hfalse, add_comm]
      let eZ : (F × (Fin ν → F)) ≃ (Fin (ν + 1) → F) :=
        { toFun := fun p => Fin.cons (α := fun _ => F) p.1 p.2
          invFun := fun z => (z 0, fun i => z i.succ)
          left_inv := fun ⟨a, b⟩ => by ext <;> simp
          right_inv := fun z => by funext i; cases i using Fin.cases <;> simp }
      let Z := univ.filter fun p : F × (Fin ν → F) =>
        multilinearEval ν p.2 c0 + p.1 * multilinearEval ν p.2 c1 = 0
      have hcardEq : (univ.filter fun z : Fin (ν + 1) → F => multilinearEval (ν + 1) z c = 0).card =
          Z.card := by
        apply card_bij (fun z _ => eZ.symm z)
        · intro z hz
          have h0 := (mem_filter.mp hz).2
          rw [hdecomp z] at h0
          exact mem_filter.mpr ⟨mem_univ _, h0⟩
        · intro z₁ _ z₂ _ h; exact eZ.symm.injective h
        · intro p hp
          refine ⟨eZ p, mem_filter.mpr ⟨mem_univ _, ?_⟩, eZ.symm_apply_apply p⟩
          rw [hdecomp (eZ p)]
          simpa [eZ] using (mem_filter.mp hp).2
      rw [hcardEq]
      have hfib : Z.card = ∑ y : Fin ν → F,
          (univ.filter fun a : F => multilinearEval ν y c0 + a * multilinearEval ν y c1 = 0).card := by
        simp only [Z, Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_comm
      rw [hfib]
      set q := Fintype.card F
      have hq1 : 1 ≤ q := Fintype.card_pos
      have hmulq : ∀ a : ℕ, a * q = a * (q - 1) + a := fun a => by
        rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right a hq1)]
      have hsub_le : (q - 1) ^ ν ≤ q ^ ν := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      by_cases hc1 : c1 = 0
      · have hc0 : c0 ≠ 0 := by
          intro h0
          apply hc
          funext b
          have hbe : b = Fin.cons (α := fun _ => Bool) (b 0) (fun i => b i.succ) := by
            funext i; cases i using Fin.cases <;> simp
          rw [hbe]
          cases b 0
          · exact congrFun h0 _
          · exact congrFun hc1 _
        have hzero1 : ∀ y, multilinearEval ν y c1 = 0 := fun y => by
          rw [hc1]; exact map_zero _
        have hsum : (∑ y : Fin ν → F,
            (univ.filter fun a : F => multilinearEval ν y c0 + a * multilinearEval ν y c1 = 0).card) =
            q * (univ.filter fun y : Fin ν → F => multilinearEval ν y c0 = 0).card := by
          have hterm : ∀ y : Fin ν → F,
              (univ.filter fun a : F => multilinearEval ν y c0 + a * multilinearEval ν y c1 = 0).card =
              if multilinearEval ν y c0 = 0 then q else 0 := by
            intro y
            simp only [hzero1 y, mul_zero, add_zero]
            by_cases hy : multilinearEval ν y c0 = 0 <;> simp [hy, q]
          simp_rw [hterm]
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
            mul_comm]
        rw [hsum]
        have ih := multilinearEval_zeros_le ν c0 hc0
        have hle1 : q * (q ^ ν - (q - 1) ^ ν) ≤ q ^ (ν + 1) - (q - 1) ^ (ν + 1) := by
          rw [Nat.mul_sub, pow_succ', pow_succ']
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
        exact (Nat.mul_le_mul_left q ih).trans hle1
      · let B := univ.filter fun y : Fin ν → F => multilinearEval ν y c1 = 0
        have ih : B.card ≤ q ^ ν - (q - 1) ^ ν := multilinearEval_zeros_le ν c1 hc1
        have hterm : ∀ y : Fin ν → F,
            (univ.filter fun a : F => multilinearEval ν y c0 + a * multilinearEval ν y c1 = 0).card ≤
              if y ∈ B then q else 1 := by
          intro y
          by_cases hy : y ∈ B
          · simp only [hy, ↓reduceIte]
            exact card_le_univ _
          · simp only [hy, ↓reduceIte]
            have hne : multilinearEval ν y c1 ≠ 0 := by simpa [B] using hy
            apply card_le_one.mpr
            intro a₁ ha₁ a₂ ha₂
            have h1 := (mem_filter.mp ha₁).2
            have h2 := (mem_filter.mp ha₂).2
            exact mul_right_cancel₀ hne (add_left_cancel (h1.trans h2.symm))
        have hbound : (∑ y : Fin ν → F,
            (univ.filter fun a : F => multilinearEval ν y c0 + a * multilinearEval ν y c1 = 0).card) ≤
            B.card * (q - 1) + q ^ ν := by
          calc
            _ ≤ ∑ y : Fin ν → F, (if y ∈ B then q else 1) := sum_le_sum fun y _ => hterm y
            _ = ∑ y ∈ B, q + ∑ y ∈ univ \ B, 1 := by
                  rw [← sum_add_sum_compl B]
                  congr 1
                  · apply sum_congr rfl; intro y hy; simp [hy]
                  · apply sum_congr rfl; intro y hy
                    have : y ∉ B := (mem_sdiff.mp hy).2
                    simp [this]
            _ = B.card * q + (q ^ ν - B.card) := by
                  simp [q, card_sdiff]
            _ = B.card * (q - 1) + q ^ ν := by
                  have hB_le : B.card ≤ q ^ ν := by
                    simpa [q] using card_le_univ B
                  have hm := hmulq B.card
                  omega
        have hstep : B.card * (q - 1) + q ^ ν ≤ q ^ (ν + 1) - (q - 1) ^ (ν + 1) := by
          have h1 : B.card * (q - 1) ≤ (q ^ ν - (q - 1) ^ ν) * (q - 1) :=
            Nat.mul_le_mul_right _ ih
          have h2 : (q ^ ν - (q - 1) ^ ν) * (q - 1) + q ^ ν = q ^ (ν + 1) - (q - 1) ^ (ν + 1) := by
            have hm := hmulq (q ^ ν)
            rw [Nat.sub_mul, pow_succ, pow_succ]
            have hle_sub : (q - 1) ^ ν * (q - 1) ≤ q ^ ν * (q - 1) :=
              Nat.mul_le_mul_right _ hsub_le
            omega
          omega
        exact hbound.trans hstep

/-- Exact Schwartz–Zippel collision fraction `(|F|^ν - (|F| - 1)^ν) / |F|^ν`. -/
def multilinearCollision (F : Type) [Fintype F] (ν : ℕ) : ℝ :=
  (((Fintype.card F) ^ ν - (Fintype.card F - 1) ^ ν : ℕ) : ℝ) / ((Fintype.card F : ℝ) ^ ν)

theorem multilinearCollision_nonneg (F : Type) [Fintype F] (ν : ℕ) :
    0 ≤ multilinearCollision F ν := by
  unfold multilinearCollision; positivity

/-- Uniform multilinear evaluation probability of hitting zero on any nonzero coefficient vector. -/
theorem multilinearEval_prob_zero_le {F : Type} [Field F] [Fintype F] (ν : ℕ)
    {c : (Fin ν → Bool) → F} (hc : c ≠ 0) :
    (Draw.uniform (Fin ν → F)).prob (fun z => multilinearEval ν z c = 0) ≤
      multilinearCollision F ν := by
  unfold Draw.prob multilinearCollision
  rw [Draw.mean_uniform]
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast multilinearEval_zeros_le ν c hc

theorem multilinearCollision_le (F : Type) [Field F] [Fintype F] (ν : ℕ) :
    multilinearCollision F ν ≤ (ν : ℝ) / (Fintype.card F : ℝ) := by
  have hq : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hpow : ∀ n : ℕ, ((Fintype.card F : ℝ) ^ n - ((Fintype.card F : ℝ) - 1) ^ n) ≤
      (n : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        cases m with
        | zero => simp
        | succ k =>
            have h1 : ((Fintype.card F : ℝ) - 1) ^ (k + 1) ≤ (Fintype.card F : ℝ) ^ (k + 1) :=
              pow_le_pow_left₀ (by linarith) (by linarith) _
            have h2 : (Fintype.card F : ℝ) ^ (k + 2) - ((Fintype.card F : ℝ) - 1) ^ (k + 2) =
                (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) ^ (k + 1) - ((Fintype.card F : ℝ) - 1) ^ (k + 1)) +
                ((Fintype.card F : ℝ) - 1) ^ (k + 1) := by ring
            have ih' : (Fintype.card F : ℝ) ^ (k + 1) - ((Fintype.card F : ℝ) - 1) ^ (k + 1) ≤
                ((k + 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ k := by simpa using ih
            calc
              (Fintype.card F : ℝ) ^ (k + 2) - ((Fintype.card F : ℝ) - 1) ^ (k + 2)
                  ≤ (Fintype.card F : ℝ) * (((k + 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ k) +
                    (Fintype.card F : ℝ) ^ (k + 1) := by
                      rw [h2]; nlinarith [mul_le_mul_of_nonneg_left ih' hqpos.le]
              _ = ((k + 2 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (k + 1) := by
                      push_cast; ring
  unfold multilinearCollision
  have hle_nat : (Fintype.card F - 1) ^ ν ≤ (Fintype.card F) ^ ν :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) _
  rw [Nat.cast_sub hle_nat, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub (Fintype.card_pos (α := F)), Nat.cast_one]
  cases ν with
  | zero => simp
  | succ m =>
      have hnum := hpow (m + 1)
      simp only [Nat.add_sub_cancel] at hnum
      rw [div_le_div_iff₀ (pow_pos hqpos _) hqpos]
      calc
        ((Fintype.card F : ℝ) ^ (m + 1) - ((Fintype.card F : ℝ) - 1) ^ (m + 1)) * (Fintype.card F : ℝ)
            ≤ ((m + 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ m * (Fintype.card F : ℝ) :=
              mul_le_mul_of_nonneg_right hnum hqpos.le
        _ = ((m + 1 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

end
end Drift.Coding
