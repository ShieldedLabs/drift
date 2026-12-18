module

public import Drift.Folding.Proofs.Anchors
public import Drift.Folding.Proofs.FoldGain
public import Drift.Coding.Proofs.Excess
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
/-! Instantiate weighted triples with the actual endpoint reply and fold gain. -/
noncomputable section
namespace Drift.Folding
open Binary Coding Finset
open scoped Classical BigOperators
variable {F I : Type} [Field F] {s : Shape} {n : ℕ}

private def endpoints (k : ℕ) : (Fin k → F × F) ≃ (Fin k → F) × (Fin k → F) where
  toFun e := (fun i => (e i).1, fun i => (e i).2 - (e i).1)
  invFun y i := (y.1 i, y.1 i + y.2 i)
  left_inv e := by ext <;> simp
  right_inv y := by ext <;> simp

private theorem fold_line {m : ℕ} (u v : Table F m n) :
    ∃ t : Table F m (n+1), ∀ r : F, fold r t = u + r • v := by
  refine ⟨fun i => if i 0 then (u+v) (Fin.tail i) else u (Fin.tail i), ?_⟩
  intro r
  funext i j
  simp [Binary.fold, side]
  ring

variable [Fintype I] [Fintype F] (v : View F I s.m s.depth) (x : State F s (n+1))
    (a : Packet F s)

theorem mem_pool (r : F) (h : Table F s.m n)
    (pos : x.best v < v.score (x.path.push r) (x.pinned v) h)
    (anchors : ∀ i, ((x.anchors i).advance (a.2 i) r).holds h) : h ∈ pool v x a r := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,anchors⟩
  by_contra! small
  have le : (v.support (x.path.push r) h).card ≤
      v.baseline (x.path.push r) (x.pinned v) h := by
    unfold View.baseline
    split
    · rename_i pin
      exact small.trans pin.choose_spec.1.1.2.le
    · exact small
  have lt := (best_nonneg v x).trans_lt pos
  simp [View.score, View.ramp, Nat.sub_eq_zero_of_le le] at lt

/-- The sum is over every reply, including any selected after seeing p.
    Exact tests ignore w, so any fixed vector gives the same bound. -/
theorem fresh_bound (w : Weights F n (s.fresh n)) {B : ℝ} (six : 6 ≤ B)
    (width : ((Fintype.card I - v.cutoff : ℕ) : ℝ) / v.width.val ≤ B)
    (pin : v.ambiguity s.depth (fun i => (x.pins i).point) = 0) :
    3 * B * (B - 1) * (𝔼 p, ∑ e, excess B (gain v x a p e w)) ≤
      (((n : ℝ) + s.m) / Fintype.card F) ^ s.fresh n * (poolSize v x a : ℝ)^3 := by
  let ω := fun r h => if h ∈ pool v x a r then (1 : ℝ) else 0
  have total : (poolSize v x a : ℝ) = ∑ r, ∑ h, ω r h := by
    simp [poolSize, ω]
  have factor : tripleFactor B = 3 * B * (B-1) := ite_eq_left six
  rw [← factor,total]
  refine excess_bound (F := F) (M := Table F s.m n) (Z := Points F s n) (E := Reply F s n)
    (Y := Fin (s.fresh n) → F) (fun p => probe p) (endpoints (s.fresh n)) ω
    (fun p e => gain v x a p e w) ((by linarith : (1:ℝ) < 6).trans_le six) (by positivity)
    (fun t ht => probe_zero t ht _) (fun _ _ => by unfold ω; split <;> simp) ?_ ?_ ?_
  · intro p e r h
    have one : max 0 (v.score (x.path.push r) (x.pinned v) h - x.best v) ≤ 1 :=
      max_le zero_le_one ((sub_le_self _ (best_nonneg v x)).trans (min_le_left _ _))
    unfold gain ω
    split
    · rename_i pass
      refine ⟨le_max_left _ _,one,?_⟩
      split
      · exact one
      · rename_i miss
        exact max_le le_rfl (sub_nonpos.mpr (le_of_not_gt fun pos =>
          miss (mem_pool v x a r h pos pass.2.2.1)))
    · split <;> simp
  · intro p e r h nz
    unfold gain at nz
    split at nz
    · rename_i pass
      funext i
      change (e i).1 + r * ((e i).2 - (e i).1) = eval (p i) h
      have eq : eval (p i) h = (1-r) * (e i).1 + r * (e i).2 := pass.2.2.2 i
      rw [eq]
      ring
    · contradiction
  · intro p e u d
    obtain ⟨t,eq⟩ := fold_line u d
    simp_rw [← eq]
    exact (line_bound v x a p e w t (pin_unique v x pin)).trans
      (max_le ((by linarith : (3:ℝ) ≤ 6).trans six) width)

end Drift.Folding
