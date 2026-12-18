module

public import Drift.Sumcheck.Proofs.R1CSAlgebra
public import Drift.Sumcheck.Proofs.LaneSkip
import Drift.Coding.Proofs.Probes
import Drift.Coding.Proofs.Projection
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Drift.R1CS
open Binary Polynomial Finset Coding
open scoped Classical BigOperators

variable {H F : Type} [Field F] [Fintype F] {n p t : ℕ}
  (I : Instance H n p t) (fixed : H → Bits n) (nodes : LaneSkip.Nodes F)

private theorem subset {A : Type} [Fintype A] {P Q : A → Prop} {c : ℝ}
    (h : chance Q ≤ c) (imp : ∀ a, P a → Q a) : chance P ≤ c := by
  unfold chance at *
  refine le_trans (expect_le_expect fun a _ => ?_) h
  split_ifs <;> grind

private theorem impossible {A : Type} [Fintype A] {P : A → Prop} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a, ¬ P a) : chance P ≤ c := by
  simpa [chance,h] using hc

/-- Sampling the unused packet coordinates does not weaken the copy bound. -/
private theorem port_zero (d : Cube p F) (nz : d ≠ 0) :
    chance (fun y : Fin (p+t) → F => mle ((Fin.appendEquiv p t).symm y).1 d = 0) ≤
      ((p+t : ℕ) : ℝ) / Fintype.card F := by
  let P := fun y : (Fin p → F) × (Fin t → F) => mle y.1 d = 0
  have e : chance (fun y => P ((Fin.appendEquiv p t).symm y)) = chance P :=
    Fintype.expect_equiv (Fin.appendEquiv p t).symm _ _ (fun _ => rfl)
  rw [show chance _ = chance P from e, chance_prod]
  simp only [P, expect_const univ_nonempty]
  exact (cube_zero d nz).trans (div_le_div_of_nonneg_right (by simp) (by positivity))

section Packet
variable [CharP F 2]

omit [Fintype F] in
private theorem gate_zero (a b c : Bool) :
    (bit a * bit b + bit c : F) = 0 ↔ (a && b) = c := by
  cases a <;> cases b <;> cases c <;> simp [bit, CharTwo.add_self_eq_zero]

private theorem packet_bound (h : H) (w : Bits n) :
    chance (fun y : Fin (p+t) → F =>
      ¬ statement I fixed h w ∧ weighted I fixed (h,y) w) ≤
      ((p+t : ℕ) : ℝ) / Fintype.card F := by
  by_cases gatesOK : ∀ i j, (parity w (I.a i j) && parity w (I.b i j)) = parity w (I.c i j)
  · by_cases copyOK : ∀ i j, parity w (I.copy i j) = false
    · exact impossible (by positivity) fun _ bad => bad.1 ⟨bad.2.1,gatesOK,copyOK⟩
    push Not at copyOK
    obtain ⟨i,j,ne⟩ := copyOK
    let d : Cube p F := fun j => bit (parity w (I.copy i j))
    have nz : d ≠ 0 := by
      intro e
      have eq := congrFun e j
      simp [d,bit,ne] at eq
    exact subset (port_zero (t := t) d nz) fun _ bad => bad.2.2.2 i
  push Not at gatesOK
  obtain ⟨i,j,ne⟩ := gatesOK
  let a := (gates (F := F) I fixed).lanes h w i
  let d : Cube (p+t) F := fun j => a.a j * a.b j + a.c j
  have nz : d ≠ 0 := fun e => ne ((gate_zero (F := F) _ _ _).mp (congrFun e j))
  exact subset (cube_zero d nz) fun _ bad => bad.2.2.1 i

end Packet

private theorem collision {A : Type} [Fintype A] (z : A ↪ F) (u v : F[X])
    (du : u.natDegree ≤ 126) (dv : v.natDegree ≤ 126) (ne : u ≠ v) :
    chance (fun a => u.eval (z a) = v.eval (z a)) ≤ 126 / Fintype.card A := by
  have lt {f : F[X]} (h : f.natDegree ≤ 126) : f.degree < ((126+1:ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h)
  let c : Identity.Claim F (126+1) := ⟨u,v,True,fun _ => ⟨lt du,lt dv⟩⟩
  simpa [chance,c,Identity.Claim.valid,Identity.Claim.agrees,ne] using
    BoundIdentity.restrictPoints (d := 126) z c

/-- At the shared point, a false gate claim forces a collision of degree at
most 126. If all gate claims are true, use the copy polynomial instead. -/
private theorem skip_bound (k : LaneSkip.Request H F (p+t)) (w : Bits n) :
    chance (fun z : LaneSkip.Replies nodes k =>
      ¬ weighted I fixed k.1 w ∧
        Sumcheck.statement (source I fixed nodes) (advance nodes k z.val) w) ≤
      126 / Fintype.card (LaneSkip.Replies nodes k) := by
  by_cases hw : w = fixed k.1.1
  · subst w
    let src := gates (F := F) I fixed
    let z : LaneSkip.Replies nodes k ↪ F := Function.Embedding.subtype _
    let u := LaneSkip.proposed nodes k.2
    let v := LaneSkip.actual nodes src k.1 (fixed k.1.1)
    by_cases eq : u = v
    · have gatesOK (i) : (src.lanes k.1.1 (fixed k.1.1) i).sum k.1.2 = 0 := by
        rw [← LaneSkip.actual_lane nodes]
        change v.eval _ = 0
        rw [← eq]
        exact LaneSkip.proposed_zero ..
      let d := LaneSkip.extend nodes (copies I k.1.2 (fixed k.1.1))
      by_cases hd : d = 0
      · apply impossible (by positivity)
        intro a bad
        refine bad.1 ⟨⟨rfl,bad.2.1.2.1⟩,gatesOK,fun i => ?_⟩
        rw [← LaneSkip.extend_lane nodes (copies I k.1.2 (fixed k.1.1)) i]
        change d.eval _ = 0
        rw [hd,Polynomial.eval_zero]
      apply subset (collision z d 0 ((LaneSkip.extend_degree ..).trans (by decide)) (by simp) hd)
      intro a bad
      rw [Polynomial.eval_zero]
      exact bad.2.1.2.2
    have deg := LaneSkip.degrees nodes src k
    apply subset (collision z u v deg.1 deg.2 eq)
    intro a bad
    unfold v
    rw [LaneSkip.actual_eval]
    exact bad.2.2
  exact impossible (by positivity) fun _ bad => hw bad.2.1.1

private theorem affine (e : Fin 3 → F) (a : F) (ne : e ≠ 0) :
    chance (fun r : Mix F => ∑ i, r i * e i = a) ≤ 1 / Fintype.card F := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  rw [chance_eq, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast affine_bound e a i hi

section Batch
variable [CharP F 2]

private theorem mix_bound (x : Terminal H F (p+t)) (m : F × F) (w : Bits n) :
    chance (fun r : Mix F =>
      ¬ Sumcheck.holds (source I fixed nodes) x w ∧
        linear I fixed (transpose I nodes x m r) w) ≤ 1 / Fintype.card F := by
  let v := values I nodes x w
  let e : Fin 3 → F := ![v.b default - m.2,
    x.scale * v.c default - (x.target + x.scale * (m.1 * m.2)),
    copyValue I nodes x.handle.1 x.handle.2 w]
  let a := m.1 - v.a default
  have eq (r : Mix F) (ok : linear I fixed (transpose I nodes x m r) w) :
      ∑ i, r i * e i = a := by
    have h : (∑ j, (transpose I nodes x m r).coeff j * bit (w j)) = rhs x m r := ok.2
    rw [contraction] at h
    simp [Fin.sum_univ_succ,e,a,v]
    simp [lhs,rhs] at h
    linear_combination h
  by_cases ne : e = 0
  · apply impossible (by positivity)
    intro r bad
    have ha := eq r bad.2
    rw [ne] at ha
    have hA : m.1 = v.a default := sub_eq_zero.mp (by simpa [a] using ha.symm)
    have hB : v.b default = m.2 := sub_eq_zero.mp (congrFun ne 0)
    have hC : x.scale * v.c default = x.target + x.scale * (m.1 * m.2) :=
      sub_eq_zero.mp (congrFun ne 1)
    apply bad.1
    rw [Sumcheck.terminal]
    refine ⟨⟨bad.2.1.1,bad.2.1.2,congrFun ne 2⟩,?_⟩
    change x.target = x.scale * (v.a default * v.b default + v.c default)
    rw [← hA,hB,mul_add,hC,add_comm (x.scale * _),add_assoc x.target,CharTwo.add_self_eq_zero,add_zero]
  exact subset (affine e a ne) fun r bad => eq r bad.2

end Batch

/-- For each key, charge only a false-to-true transition on its fixed witness.
Extraction passes the witness supplied by the continuation back unchanged. -/
private theorem logged {Q X Y W M : Type} {O : Q → Type} [DecidableEq Q]
    [∀ q, Fintype (O q)] [∀ q, Nonempty (O q)] {P : X → W → Prop} {T : Y → W → Prop}
    (R : Reduction (O := O) (.input P W) (.input T W) M) (rate : Q → ℝ)
    (bad : ∀ q, O q → Prop)
    (avg : ∀ q, chance (bad q) ≤ rate q)
    (ext : ∀ l x m w, R.extract l x m w = some w)
    (step : ∀ l x m y, (R.reduce x m).replay l = some y →
      ∃ e ∈ l, ∀ w, ¬ P x w → T y w → bad e.input e.output) :
    Sound R (Log.weightedCount rate) := by
  apply Sound.ofQuery (fun e => if bad e.input e.output then 1 else 0)
    (by intro e; split <;> simp) avg
  intro l x m y run a
  obtain ⟨e,mem,h⟩ := step l x m y run
  refine ⟨e,mem,?_⟩
  cases a <;> simp [Boundary.input,ext] <;> split_ifs <;> grind

variable {D : Type} (later : D → Type) [∀ q, Fintype (later q)] [∀ q, Nonempty (later q)]

omit [Fintype F] [∀ q, Fintype (later q)] [∀ q, Nonempty (later q)] in
/-- The verifier never needs the ideal opening map, even to compute the
output coefficient vector. The entire query algorithm is independent of it. -/
theorem public_reduction (other : H → Bits n) :
    (protocol I fixed nodes later).reduce = (protocol I other nodes later).reduce := by
  have rounds (j : ℕ) :
      (Sumcheck.rounds (source I fixed nodes) (Replies (H := H) (b := p+t) nodes later) j).reduce =
      (Sumcheck.rounds (source I other nodes) (Replies (H := H) (b := p+t) nodes later) j).reduce := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Sumcheck.rounds, Reduction.compose, ih]
      rfl
  simp only [protocol, Sumcheck.plain, Reduction.compose, rounds]
  rfl

private def packetBad : (q : Query H F D (p+t)) → Answer nodes later q → Prop
  | .prior (.packet h), y =>
    ¬ statement I fixed h (fixed h) ∧ weighted (F := F) I fixed (h,y) (fixed h)
  | _, _ => False

private def skipBad : (q : Query H F D (p+t)) → Answer nodes later q → Prop
  | .prior (.skip k), z =>
    ¬ weighted I fixed k.1 (fixed k.1.1) ∧
      Sumcheck.statement (source I fixed nodes) (advance nodes k z.val) (fixed k.1.1)
  | _, _ => False

private def mixBad : (q : Query H F D (p+t)) → Answer nodes later q → Prop
  | .prior (.mix x m), r =>
    ¬ Sumcheck.holds (source I fixed nodes) x (fixed x.handle.1.1) ∧
      linear I fixed (transpose I nodes x m r) (fixed x.handle.1.1)
  | _, _ => False

variable [CharP F 2]

theorem packet_sound : Sound (packet I fixed nodes later) (Log.weightedCount packetRate) := by
  apply logged _ _ (packetBad I fixed nodes later) _ (by intros; rfl)
  · intro l h m x run
    simp [packet,Algo.replay,Option.bind_eq_some_iff] at run
    obtain ⟨y,hit,rfl⟩ := run
    refine ⟨_,Log.mem_of_lookup hit,fun w no ok => ?_⟩
    have e : w = fixed h := ok.1.1
    subst w
    exact ⟨no,ok⟩
  · rintro (e|⟨⟩)
    · cases e with
      | packet h => exact packet_bound (F := F) I fixed h (fixed h)
      | _ => simp [packetBad,chance,packetRate]
    · simp [packetBad,chance,packetRate]

omit [CharP F 2] in
theorem skip_sound : Sound (skip I fixed nodes later) (Log.weightedCount (skipRate nodes)) := by
  apply logged _ _ (skipBad I fixed nodes later) _ (by intros; rfl)
  · intro l x m s run
    simp [skip,Algo.replay,Option.bind_eq_some_iff] at run
    obtain ⟨z,hit,rfl⟩ := run
    refine ⟨_,Log.mem_of_lookup hit,fun w no ok => ?_⟩
    have e : w = fixed x.1 := ok.1.1
    subst w
    exact ⟨no,ok⟩
  · rintro (e|⟨⟩)
    · cases e with
      | skip k => exact skip_bound I fixed nodes k (fixed k.1.1)
      | _ => simp [skipBad,chance,skipRate]
    · simp [skipBad,chance,skipRate]

theorem batch_sound : Sound (batch I fixed nodes later) (Log.weightedCount mixRate) := by
  apply logged _ _ (mixBad I fixed nodes later) _ (by intros; rfl)
  · intro l x m d run
    simp [batch,Algo.replay,Option.bind_eq_some_iff] at run
    obtain ⟨r,hit,rfl⟩ := run
    refine ⟨_,Log.mem_of_lookup hit,fun w no ok => ?_⟩
    have e : w = fixed x.handle.1.1 := ok.1.1
    subst w
    exact ⟨no,ok⟩
  · rintro (e|⟨⟩)
    · cases e with
      | mix x m => exact mix_bound I fixed nodes x m (fixed x.handle.1.1)
      | _ => simp [mixBad,chance,mixRate]
    · simp [mixBad,chance,mixRate]

theorem verified : Security := by
  intro H F _ _ _ n p t I fixed nodes D later _ _
  exact ((packet_sound I fixed nodes later).composeRates (skip_sound I fixed nodes later)).composeRates
    ((Sumcheck.plain_sound (source I fixed nodes) (Replies nodes later)).composeRates
      (batch_sound I fixed nodes later))

theorem knowledge : Knowledge := by
  intro H F _ _ _ n p t I fixed nodes D later _ _ Y V M accept tail cost tail_sound
  apply ((verified H F n p t I fixed nodes D later).compose tail_sound).knowledge
  exact fun _ _ _ w ext valid => ⟨w,ext,valid⟩

end Drift.R1CS
