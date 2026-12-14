module

public import examples.EvalCheck
public import examples.Proofs.Identity
public import library.Challenge
import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section
namespace DriftLab.EvalCheck
open Interpolation
open scoped Classical BigOperators
variable {F : Type} [Field F] {d : ℕ}

variable {Q D : Type} {O : Q → Type} [DecidableEq Q]
    (point : D → DivRem F → Algo O (D × F))

@[simp] theorem round_reduce (u : D) (s : State F d) (m : DivRem F) :
    (round (d := d) point).reduce (u,s) m =
      (point u m).bind fun (v,c) => .done (v,.next s m c) := by
  simp [round, Reduction.repack, Reduction.compose, send, Identity.test, Algo.bind, Algo.bind_assoc]

/-- All algebraic loss comes from the one identity tested in this round. -/
theorem localBound [Fintype F] (s : State F d) (m : DivRem F) :
    (𝔼 c, if ¬ valid s ∧ valid (.next s m c) then (1 : ℝ) else 0) ≤
    ((d - 1 : ℕ) : ℝ) / Fintype.card F := by
  refine le_trans (Finset.expect_le_expect ?_) (Identity.sound (claim s m))
  intro c _
  suffices ¬ valid s ∧ valid (.next s m c) → ¬ (claim s m).valid ∧ (claim s m).agrees c by
    split_ifs <;> grind
  obtain ⟨p,axes,t,cs,ok⟩ := s
  cases axes with
  | nil => simp [valid, State.next]
  | cons a rest =>
    simp only [valid, State.next, claim, Identity.Claim.valid, Identity.Claim.agrees]
    rintro ⟨no,h,eq⟩
    exact ⟨fun ⟨_,same⟩ => no ⟨h.1,h.2.2.trans (interpolate _ _ _ a m h.2.1 same)⟩,
      h,eq.trans (eval_slice _ _ _ c).symm⟩

/-- Replay the composed reduction. No probabilistic argument depends on the round count. -/
theorem sound {l : Log O} {u v : D} {s t : State F d} {n : ℕ} {ms : Messages (DivRem F) n}
    (h : Safe point valid State.next l u s)
    (run : ((evalCheck (d := d) point n).reduce (u,s) ms).replay l = some (v,t)) :
    valid t → valid s ∧ (evalCheck (d := d) point n).extract l (u,s) ms () = some () :=
  h.iterate (round point) (round_reduce point) (fun _ _ _ => rfl) run

theorem verified : Security := by
  intro F _ _ d axes
  let init := fun ((p,as',t) : Poly F d × List (Axis F d) × F) =>
    ({ p, axes := as', t } : State F d)
  let read := Transcript.read init State.next
  let good := fun e : Entry (Transcript.Answers (Poly F d × List (Axis F d) × F) (DivRem F) F) =>
    let s := read e.input.1
    valid (s.next e.input.2 e.output) → valid s
  apply Sound.knowledge
  · apply Safe.sound (round _) (round_reduce _) (fun _ _ _ => rfl) (fun l => ∀ e ∈ l, good e)
    · intro Y q
      let rate := fun _ : Transcript (Poly F d × List (Axis F d) × F) (DivRem F) F × DivRem F =>
        ((d - 1 : ℕ) : ℝ) / Fintype.card F
      have avg (k) : (𝔼 c, if good ⟨k,c⟩ then (0 : ℝ) else 1) ≤ rate k := by
        refine le_trans (Finset.expect_le_expect ?_) (localBound (read k.1) k.2)
        intro c
        by_cases v : valid (read k.1) <;> simp [good,v]
      simpa [rate, Log.weightedCount, List.map_const', nsmul_eq_mul] using q.allEntries good avg
    · intro l h i u hu
      simp [Algo.replay] at hu
      subst u
      refine ⟨fun k s => read k = s, rfl, ?_⟩
      rintro u _ rfl m v c call
      simp [Transcript.point, Algo.replay, Option.bind_eq_some_iff] at call
      obtain ⟨hit,rfl⟩ := call
      exact ⟨rfl, h _ (Log.mem_of_lookup hit)⟩
  · exact fun _ _ _ _ _ h => ⟨(),rfl,h.2⟩

end DriftLab.EvalCheck
