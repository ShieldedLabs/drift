module

public import library.Proofs.Framework.Lemmas
public import library.Review.Framework.Invocation
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DriftLab

variable {Q : Type} {O : Q → Type} {A B C D : Boundary O} {M N K P : Type}

namespace Scope
variable (s : Scope A B C D M N K P) (r : Reduction B C N) [DecidableEq Q]

variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)] {f g : Log O → ℝ}

variable {s r}

theorem sound (outer : s.Bounds r f) (inner : Sound r g) :
    Sound (s.invoke r) (fun l => f l + g l) := by
  intro adv choose
  let p : Algo O (Trace A C D M K) := adv.bind fun (x,m) =>
    (s.enter x m).bind fun k =>
    (r.reduce (s.argument k) (s.message m)).bind fun c =>
    (s.resume k m c).bind fun d => .done (x,m,k,c,d)
  have run : (s.invoke r).run adv =
      p.bind (fun (x,m,_,_,d) => .done (x,m,d)) := by
    simp only [p, Reduction.run, invoke, Algo.bind_assoc, Algo.bind]
  have valid : ∀ l t, p.replay l = some t → s.Played r l t := by
    rintro l ⟨x,m,k,c,d⟩ h
    simp [p, Algo.replay_bind, Algo.replay, Option.bind_eq_some_iff, Prod.exists] at h
    exact h.2
  let w : Log O → Trace A C D M K → Option D.Witness :=
    fun l (x,m,_,_,d) => choose l x m d
  have inside := inner.inContext p (fun (_,m,k,c,_) => (s.argument k,s.message m,c))
    (fun l t => (w l t).bind (s.supply l t.2.2.1 t.2.1)) (fun l t h => (valid l t h).2.1)
  have both := add_le_add (outer p valid w) inside
  rw [← Algo.expect_add, ← Algo.expect_add] at both
  rw [Reduction.drift, run]
  refine le_trans (le_of_eq (Algo.expect_bind_of_replay _ _ _ _ _ ?_)) (both.trans_eq ?_)
  · rintro l ⟨x,m,k,c,d⟩ h
    have entry : (s.enter x m).replay l = some k := (valid _ _ h).1
    simp only [invoke, Algo.expect, gain, w, List.nil_append, entry, bind, Option.bind_some, Option.bind_assoc]
    ring
  · simp only [Algo.expect_bind, Algo.expect]

theorem tail_bounds {a : Reduction A B M} (h : Sound a f) (r : Reduction B C N) :
    (tail a C N).Bounds r f := by
  intro p valid choose
  let pick := fun (l : Log O) (t : Trace A C C (M × N) B.Public) =>
    (choose l t).bind (r.extract l t.2.2.1 t.2.1.2)
  have left := h.inContext p (fun (x,m,k,_,_) => (x,m.1,k)) pick (fun l t ht => (valid l t ht).1)
  refine le_trans (Algo.expect_le_of_replay p ?_) left
  rintro l ⟨x,m,k,c,d⟩ hit
  have eq : (Algo.done c : Algo O C.Public).replay l = some d := (valid _ _ hit).2.2
  change some c = some d at eq
  cases Option.some.inj eq
  simp [gain, tail, pick]

end Scope

/-- Keep the existing computation rules for clients that unfold compose.
They coincide with tail invocation on all three fields. -/
theorem Reduction.compose_eq_invoke [DecidableEq Q] (a : Reduction A B M) (b : Reduction B C N) :
    a.compose b = (Scope.tail a C N).invoke b := by
  simp only [Reduction.compose, Scope.tail, Scope.invoke, _root_.id, Algo.bind_done, Algo.bind_assoc, Algo.bind,
    bind, Option.bind_some]

end DriftLab
