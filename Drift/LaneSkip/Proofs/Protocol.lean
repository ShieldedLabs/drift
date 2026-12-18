module

public import Drift.LaneSkip.Protocol
public import Drift.Sumcheck.Proofs.Protocol

@[expose] public section
noncomputable section
namespace Drift.LaneSkip
open Binary Polynomial Finset
open scoped Classical

variable {H W F : Type} [Field F] {b : ℕ} (nodes : Nodes F) (src : Source H W F b)

theorem proposed_zero (m : Message F) (i : Fin 64) :
    (proposed nodes m).eval (lane nodes i) = 0 :=
  Lagrange.eval_interpolate_at_node (s := univ) (v := nodes) (i := .inl i)
    (Sum.elim (fun _ => 0) m) nodes.injective.injOn (mem_univ _)

theorem extend_lane (v : Fin 64 → F) (i : Fin 64) :
    (extend nodes v).eval (lane nodes i) = v i :=
  Lagrange.eval_interpolate_at_node v (lane nodes).injective.injOn (mem_univ i)

theorem actual_lane (x : Input H F b) (w : W) (i : Fin 64) :
    (actual nodes src x w).eval (lane nodes i) = (src.lanes x.1 w i).sum x.2 := by
  simp only [actual, polys, eval_finsetSum, eval_mul, eval_add, eval_C, extend_lane,
    Sumcheck.Tables.sum]

theorem actual_eval (x : Input H F b) (w : W) (z : F) :
    (actual nodes src x w).eval z = ((atPoint nodes src).tables (x.1,z) w).sum x.2 := by
  simp only [actual, polys, eval_finsetSum, eval_mul, eval_add, eval_C, atPoint, evaluate,
    Sumcheck.Tables.sum]

theorem extend_degree (v : Fin 64 → F) : (extend nodes v).natDegree ≤ 63 := by
  apply natDegree_le_iff_degree_le.mpr
  exact (Lagrange.degree_interpolate_le (s := univ) v (lane nodes).injective.injOn).trans (by simp)

theorem degrees (k : Request H F b) :
    ((comparison nodes src).proposed k).natDegree ≤ 126 ∧
    ((comparison nodes src).actual k ((comparison nodes src).fixed k)).natDegree ≤ 126 := by
  constructor
  · apply natDegree_le_iff_degree_le.mpr
    exact (Lagrange.degree_interpolate_le (s := univ) (Sum.elim (fun _ => 0) k.2)
      nodes.injective.injOn).trans (by simp)
  · simp only [comparison, actual, polys]
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact (natDegree_add_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (extend_degree ..) (extend_degree ..)))
      ((extend_degree ..).trans (by decide)))

variable [Fintype F]

theorem send_sound : Sound (send nodes src) (fun _ => 0) := by
  apply Sound.ofNonincrease
  intro l x m y run w
  simp [send, Algo.replay] at run
  subst y
  cases w with
  | none => simp [send, Boundary.input]
  | some w =>
    have h : (comparison nodes src).before (x,m) w → statement src x w := by
      intro e
      have eq : proposed nodes m = actual nodes src x w := e.2
      refine ⟨e.1.1,fun i => ?_⟩
      rw [← actual_lane nodes, ← eq, proposed_zero]
    simp [send, Boundary.input]
    split_ifs <;> grind

theorem skip_sound : Sound (skip nodes src) (Log.weightedCount (skipRate nodes)) := by
  have bound := BoundIdentity.sound (comparison nodes src) key
    (point nodes) (fun _ _ _ h => Subtype.ext h) 126 (degrees nodes src) (skipRate nodes)
    (by intro q; cases q <;> simp only [skipRate] <;> positivity)
    (by
      intro k
      change (↑(126:ℕ) : ℝ) / Fintype.card (Answer nodes (.prior k)) ≤ skipRate nodes (.prior k)
      simp [skipRate])
  have comb := (send_sound nodes src).compose bound
  simp only [zero_add] at comb
  apply comb.repack
  rintro l ⟨k,z⟩ w
  have h (v : W) : Sumcheck.statement (atPoint nodes src) (advance nodes k z.val) v →
      (comparison nodes src).after (k,z.val) v := by
    intro e
    refine ⟨e.1,?_⟩
    change (proposed nodes k.2).eval z.val = (actual nodes src k.1 v).eval z.val
    rw [actual_eval]
    exact e.2
  change (if ∃ v, w = some v ∧ Sumcheck.statement (atPoint nodes src)
    (advance nodes k z.val) v then (1:ℝ) else 0) ≤
      if ∃ v, w = some v ∧ (comparison nodes src).after (k,z.val) v then 1 else 0
  split_ifs <;> grind

theorem verified : Security := by
  intro H W F _ _ b nodes src
  exact (skip_sound nodes src).composeRates
    (Sumcheck.plain_sound (atPoint nodes src) (Replies nodes))

theorem knowledge : Knowledge := by
  intro H W F _ _ b nodes src Y V M accept tail cost tail_sound
  apply ((verified H W F b nodes src).compose tail_sound).knowledge
  exact fun _ _ _ w ext valid => ⟨w,ext,valid⟩

theorem skip_card (k : Request H F b) :
    Fintype.card (Answer nodes (.prior k)) = Fintype.card F - 64 := by
  let e : Replies nodes k ≃ {z : F // ¬z ∈ Set.range (lane nodes)} :=
    Equiv.subtypeEquivRight fun z => by simp [allowed, Set.mem_range, eq_comm]
  refine (Fintype.card_congr (show Answer nodes (.prior k) ≃ _ from e)).trans ?_
  have h := Fintype.card_subtype_compl (fun z => z ∈ Set.range (lane nodes))
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  exact congrArg (Fintype.card F - ·)
    ((Fintype.card_range (lane nodes)).trans (Fintype.card_fin 64))

end Drift.LaneSkip
