module

public import examples.Proofs.Fresh
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
/-! A fresh close draws independent tag, scalar and weights. Only an interior
    fold can admit a child through cancellation in a batch. -/
noncomputable section
namespace DriftLab.Folding
open Binary Coding Finset
open scoped Classical BigOperators

variable {F I : Type} [Field F] [Fintype F] [Fintype I] {s : Shape} {n : ℕ}

instance {k : ℕ} : Fintype (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

variable (v : View F I s.m s.depth) (x : State F s (n+1))
    (a : Packet F s) (p : Points F s n) (e : Reply F s n)
    (w₀ : Weights F n (s.fresh n))

private theorem false_pass (r : F) (h : Table F s.m n) :
    chance (fun w => (advance x a p e (0,r,w)).eligible h ∧
      ¬(advance x a p e (0,r,w₀)).exact h) ≤
      if n = 0 then 0 else 1 / (Fintype.card F : ℝ) := by
  cases n with
  | zero =>
    have no (w : Weights F 0 (s.fresh 0)) :
        ¬ ((advance x a p e (0,r,w)).eligible h ∧ ¬(advance x a p e (0,r,w₀)).exact h) :=
      fun f => f.2 f.1
    simp [chance, no]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    let y := advance x a p e (0,r,w₀)
    by_cases bad : ¬(y.ordinary.holds h ∧ ∀ i, (y.fresh i).holds h)
    · apply le_trans (b := chance (fun w => (y.ordinary.batch y.fresh w).holds h))
      · apply expect_le_expect
        intro w _
        split
        · rename_i pass
          exact (ite_eq_left (show (y.ordinary.batch y.fresh w).holds h from pass.1.2.1)).symm.le
        · split <;> simp
      · rw [chance_eq, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact_mod_cast Binary.Sum.false_batch y.ordinary y.fresh h bad
    · obtain ⟨ord,fr⟩ := not_not.mp bad
      apply expect_le ⟨w₀,mem_univ _⟩
      intro w _
      split
      · rename_i pass
        exact (pass.2 ⟨pass.1.1,ord,pass.1.2.2,fr⟩).elim
      · positivity

omit [Fintype F] in
private theorem eligible_anchors (y : State F s n) (h : Table F s.m n) (pass : y.eligible h) :
    ∀ i, (y.anchors i).holds h := by
  cases n
  · exact pass.2.2.1
  · exact pass.2.2

private theorem at_scalar (r : F) :
    (𝔼 w, max 0 ((advance x a p e (0,r,w)).best v - x.best v)) ≤
      univ.sup' univ_nonempty (gain v x a p e w₀ r) +
        (pool v x a r).card * (if n = 0 then 0 else 1 / (Fintype.card F : ℝ)) := by
  let S := univ.sup' univ_nonempty (gain v x a p e w₀ r)
  let bad := fun (h : ↥(pool v x a r)) w =>
    (advance x a p e (0,r,w)).eligible h ∧ ¬(advance x a p e (0,r,w₀)).exact h
  let hit := fun w => ∃ h, bad h w
  have pay : chance hit ≤
      (pool v x a r).card * (if n = 0 then 0 else 1 / (Fintype.card F : ℝ)) := by
    apply (union_bound bad).trans
    simpa [bad] using sum_le_sum (s := univ) (fun (h : ↥(pool v x a r)) _ =>
      false_pass x a p e w₀ r h.val)
  have pos : 0 ≤ S := by
    apply le_trans _ (le_sup' (gain v x a p e w₀ r) (mem_univ 0))
    unfold gain
    split <;> simp
  have ne : (univ : Finset (Weights F n (s.fresh n))).Nonempty := ⟨w₀,mem_univ _⟩
  apply le_trans _ (add_le_add_right pay S)
  rw [chance, ← expect_const ne S, ← expect_add_distrib]
  apply expect_le_expect
  intro w _
  have add : S ≤ S + (@ite ℝ (hit w) (Classical.propDecidable _) 1 0) :=
    le_add_of_nonneg_right (by split <;> simp)
  refine max_le (pos.trans add) (sub_le_iff_le_add.mpr ?_)
  apply sup'_le
  intro h _
  have zero := add_nonneg (pos.trans add) (best_nonneg v x)
  split
  · rename_i pass
    change v.score (x.path.push r) (x.pinned v) h ≤ _
    by_cases gt : x.best v < v.score (x.path.push r) (x.pinned v) h
    · by_cases exactHit : (advance x a p e (0,r,w₀)).exact h
      · have le := le_sup' (gain v x a p e w₀ r) (mem_univ h)
        apply sub_le_iff_le_add.mp
        apply le_trans _ (le.trans add)
        rw [gain,ite_eq_left exactHit]
        exact le_max_right _ _
      · have anchors : ∀ i, ((x.anchors i).advance (a.2 i) r).holds h :=
          eligible_anchors (advance x a p e (0,r,w)) h pass
        have ex : hit w := ⟨⟨h,mem_pool v x a r h gt anchors⟩,pass,exactHit⟩
        rw [ite_eq_left ex]
        exact (min_le_left _ _).trans ((le_add_of_nonneg_left pos).trans
          (le_add_of_nonneg_right (best_nonneg v x)))
    · exact (not_lt.mp gt).trans (le_add_of_nonneg_left (pos.trans add))
  · exact zero

/-- Positive part of the change in the boundary when extraction has not
    succeeded. A recovered valid witness instead makes both potentials one. -/
def increase (c : Coins F s n) := max 0 ((advance x a p e c).best v - x.best v)

private theorem tag_average :
    (𝔼 c, increase v x a p e c) =
      (∑ r, 𝔼 w, increase v x a p e (0,r,w)) / Fintype.card F / 2^s.workBits := by
  have miss (t : Fin (2^s.workBits)) (ne : t ≠ 0) (r : F) (w : Weights F n (s.fresh n)) :
      increase v x a p e (t,r,w) = 0 := by
    apply max_eq_left
    apply sub_nonpos.mpr
    apply sup'_le
    intro h _
    split
    · rename_i pass
      have off : ¬(advance x a p e (t,r,w)).ok := fun h => ne (Fin.ext h.2)
      cases n <;> exact (off pass.1).elim
    · exact best_nonneg v x
  rw [← univ_product_univ, expect_product, expect_eq_sum_div_card, sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [← univ_product_univ, expect_product, expect_eq_sum_div_card, card_univ, card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · intro t _ ne
    rw [← univ_product_univ, expect_product]
    simp only [miss t ne, expect_const_zero]

/-- Local bound at one fresh nonce, for any fixed reply. The excess can
    be paid at the preceding probe. There is no batch at exit. -/
theorem close_bound (B : ℝ) :
    (𝔼 c, increase v x a p e c) ≤
      (B + (if n = 0 then 0 else (poolSize v x a : ℝ) / Fintype.card F)
        + excess B (gain v x a p e w₀)) / Fintype.card F / 2^s.workBits := by
  rw [tag_average]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sum_le_sum (s := univ) fun r _ => at_scalar v x a p e w₀ r).trans
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum]
  have price : (poolSize v x a : ℝ) * (if n = 0 then 0 else 1 / (Fintype.card F : ℝ)) =
      if n = 0 then 0 else (poolSize v x a : ℝ) / Fintype.card F := by
    split <;> simp [div_eq_mul_inv]
  unfold poolSize at price
  rw [price, add_right_comm B]
  apply add_le_add_left
  unfold excess
  exact sub_le_iff_le_add'.mp (le_max_right _ _)

end DriftLab.Folding
