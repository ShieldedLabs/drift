module

public import Drift.Sumcheck.Sumcheck
public import Drift.Sumcheck.Proofs.BoundIdentity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

@[expose] public section
noncomputable section
namespace Drift.Sumcheck
open Binary Polynomial Finset
open scoped Classical

variable {H W F E : Type} [Field F] {b n : ℕ} (src : Source H W F b)

theorem split (t : Tables F (n+1)) (y : Fin (n+1) → F) :
    t.sum y =
      (1-y 0) * (Tables.mk (side false t.a) (side false t.b) (side false t.c)).sum (Fin.tail y) +
      y 0 * (Tables.mk (side true t.a) (side true t.b) (side true t.c)).sum (Fin.tail y) := by
  have parts (f : Bits (n+1) → F) :
      ∑ i, f i = (∑ i, f (Fin.cons false i)) + ∑ i, f (Fin.cons true i) := by
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool)
      (fun z => f (Fin.cons z.1 z.2)) f (fun _ => rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rw [Tables.sum, parts]
  simp only [Tables.sum, basis, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.tail_def, Bool.false_eq_true, ↓reduceIte, side, mul_sum, mul_assoc]

theorem line_eval (t : Cube (n+1) F) (i : Bits n) (r : F) :
    (line t i).eval r = fold r t i := by
  simp [line,Binary.fold]; ring

theorem actual_eval (x : State H F b (n+1)) (w : W) (r : F) :
    (actual src x w).eval r =
      x.scale * ((src.tables x.handle w).atPath (x.path.push r)).sum (Fin.tail x.y) := by
  simp only [actual, eval_mul, eval_C, eval_finsetSum, eval_add, line_eval, Tables.sum,
    Tables.atPath, Path.apply]

theorem endpoints (x : State H F b (n+1)) (m : Message F) (w : W)
    (same : proposed x m = actual src x w) :
    x.target = x.scale * ((src.tables x.handle w).atPath x.path).sum x.y := by
  calc
    x.target = (1-x.y 0) * (proposed x m).eval 0 + x.y 0 * (proposed x m).eval 1 := by
      simp [proposed]; ring
    _ = _ := by
      rw [same, actual_eval, actual_eval, split _ x.y]
      simp only [Tables.atPath, Path.apply, Binary.fold, sub_zero, one_smul, zero_smul,
        add_zero, sub_self, zero_add]
      ring

private theorem line_degree (t : Cube (n+1) F) (i : Bits n) : (line t i).natDegree ≤ 1 := by
  apply (natDegree_add_le ..).trans
  exact max_le (by simp) (natDegree_mul_le.trans (by simp))

theorem degrees (k : Request H F b n) :
    ((comparison src n).proposed k).natDegree ≤ 2 ∧
    ((comparison src n).actual k ((comparison src n).fixed k)).natDegree ≤ 2 := by
  constructor
  · unfold comparison proposed
    refine (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le (by rw [natDegree_C]; decide) (natDegree_mul_le.trans (by simp)))) (natDegree_mul_le.trans (by simp)))
  · simp only [comparison, actual]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact (natDegree_add_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (line_degree ..) (line_degree ..)))
      ((line_degree ..).trans (by decide)))

/-- At dimension zero the terminal assertion uses one evaluation of each table. -/
theorem terminal (x : State H F b 0) (w : W) :
    holds src x w ↔ (w = src.fixed x.handle ∧ src.keep x.handle w) ∧
      let t := (src.tables x.handle w).atPath x.path
      x.target = x.scale * (t.a default * t.b default + t.c default) := by
  simp only [holds, Tables.sum, basis, Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
  congr!

variable [Fintype F] (replies : E → Type) [∀ e, Fintype (replies e)] [∀ e, Nonempty (replies e)]

theorem send_sound : Sound (send src replies n) (fun _ => 0) := by
  apply Sound.ofNonincrease
  intro l x m y run w
  simp [send, Algo.replay] at run
  subst y
  cases w with
  | none => simp [send, Boundary.input]
  | some w =>
    have h : (comparison src n).before (x,m) w → holds src x w :=
      fun e => ⟨e.1,endpoints src x m w e.2⟩
    simp [send, Boundary.input]
    split_ifs <;> grind

def stepRate (n : ℕ) (q : Query H F b E) : ℝ :=
  match q with
  | .prior _ => 0
  | .step j _ => if j = n then 2 / Fintype.card (Answer replies q) else 0

theorem round_sound : Sound (round src replies n) (Log.weightedCount (stepRate replies n)) := by
  have bound := BoundIdentity.sound (comparison src n) (key E n) (point replies)
    (fun _ _ _ h => Subtype.ext h) 2
    (degrees src) (stepRate replies n)
    (by
      intro q
      cases q with
      | prior => exact le_rfl
      | step => simp only [stepRate]; split <;> positivity)
    (by
      intro k
      change (↑(2:ℕ) : ℝ) / Fintype.card (Answer replies (.step n k)) ≤
        stepRate replies n (.step n k)
      simp [stepRate])
  have comb := (send_sound src replies).compose bound
  simp only [zero_add] at comb
  apply comb.repack
  rintro l ⟨k,r⟩ w
  have h (v : W) : holds src (advance k r) v →
      (comparison src n).after (k,r.val) v := by
    intro h
    refine ⟨h.1,?_⟩
    change (proposed k.1 k.2).eval r.val = (actual src k.1 v).eval r.val
    rw [actual_eval]
    apply mul_left_cancel₀ (show eqWeight (k.1.y 0) r.val ≠ 0 from r.property)
    rw [← mul_assoc, mul_comm (eqWeight _ _) k.1.scale]
    exact h.2
  change (if ∃ v, w = some v ∧ holds src (advance k r) v then (1:ℝ) else 0) ≤
    if ∃ v, w = some v ∧ (comparison src n).after (k,r.val) v then 1 else 0
  split_ifs <;> grind

theorem rounds_sound (n : ℕ) :
    Sound (rounds src replies n) (Log.weightedCount (rate replies n)) := by
  induction n with
  | zero =>
    have z : rate (b := b) (H := H) (F := F) replies 0 = fun _ => 0 := by
      funext q; cases q <;> simp [rate]
    rw [z,Log.weightedCount_zero]
    exact Sound.id _
  | succ n ih =>
    have add : rate (b := b) (H := H) (F := F) replies (n+1) =
        fun q => stepRate replies n q + rate replies n q := by
      funext q
      cases q with
      | prior => simp [rate,stepRate]
      | step j k =>
        simp only [rate,stepRate]
        split_ifs <;> first | omega | simp
    rw [add]
    exact (round_sound src replies).composeRates ih

theorem plain_sound : Sound (plain src replies) (Log.weightedCount (rate replies b)) := by
  have entry : Sound (init src replies) (fun _ => 0) := by
    apply Sound.ofNonincrease
    intro l x m y run w
    simp [init, Algo.replay] at run
    subst y
    simp [init,Boundary.input,holds,statement,start,Tables.atPath,Path.apply]
  have h := entry.compose (rounds_sound src replies b)
  simp only [zero_add] at h
  exact h

theorem verified : Security := fun _ _ _ _ _ _ src => plain_sound src noPrior

theorem knowledge : Knowledge := by
  intro H W F _ _ b src Y V M accept tail cost tail_sound
  apply ((verified H W F b src).compose tail_sound).knowledge
  exact fun _ _ _ w ext valid => ⟨w,ext,valid⟩

omit [∀ e, Nonempty (replies e)] in
/-- In characteristic two the unique excluded point is 1 + y. -/
theorem step_card [CharP F 2] (k : Request H F b n) :
    Fintype.card (Answer replies (.step n k)) = Fintype.card F - 1 := by
  have eq (y r : F) : eqWeight y r = 0 ↔ r = 1 + y := by
    rw [show eqWeight y r = r + (1+y) by
      unfold eqWeight
      rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add]
      calc
        _ = r + (1+y) + (y*r + y*r) := by ring
        _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero], CharTwo.add_eq_zero]
  let e : {r : F // eqWeight (k.1.y 0) r ≠ 0} ≃ {r : F // ¬ r = 1 + k.1.y 0} :=
    Equiv.subtypeEquivRight fun r => not_congr (eq _ r)
  refine (Fintype.card_congr (show Answer replies (.step n k) ≃ _ from e)).trans ?_
  convert! Fintype.card_subtype_compl (fun r => r = 1 + k.1.y 0) using 1


end Drift.Sumcheck
