module

public import library.Lemmas
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-! A caller around a single reduction. The caller accounts for both
sides of the call together. Only the actual inner drift is delegated. -/
@[expose] public section
namespace DriftLab

variable {Q : Type} {O : Q → Type} {A B C D : Boundary O} {M N K P : Type}

/-- M is the complete proof, N the inner proof. K stays with the verifier,
P stays with the honest prover. Neither is part of the inner interface. -/
structure Scope (A B C D : Boundary O) (M N K P : Type) where
  enter : A.Public → M → Algo O K
  argument : K → B.Public
  message : M → N
  resume : K → M → C.Public → Algo O D.Public
  prepare : A.Public → A.Private → Algo O (P × B.Public × B.Private)
  pack : P → N → C.Private → Algo O (M × D.Private)
  supply : Log O → K → M → D.Witness → Option C.Witness
  finish : Log O → A.Public → M → K → B.Witness → Option A.Witness

namespace Scope
variable (s : Scope A B C D M N K P) (r : Reduction B C N) [DecidableEq Q]

/-- The call uses the same oracle as its surroundings. Extraction gets
neither the private state nor an oracle, just the recorded answers. -/
def invoke : Reduction A D M where
  reduce x m := (s.enter x m).bind fun k =>
    (r.reduce (s.argument k) (s.message m)).bind (s.resume k m)
  prove x u := (s.prepare x u).bind fun (p,b,v) =>
    (r.prove b v).bind fun (n,w) => s.pack p n w
  extract l x m w := do
    let k ← (s.enter x m).replay l
    let c ← s.supply l k m w
    let b ← r.extract l (s.argument k) (s.message m) c
    s.finish l x m k b

/-- Internal results used only in the proof. -/
abbrev Trace (A C D : Boundary O) (M K : Type) := A.Public × M × K × C.Public × D.Public

def Played (l : Log O) (t : Trace A C D M K) :=
  let (x,m,k,c,d) := t
  (s.enter x m).replay l = some k ∧
  (r.reduce (s.argument k) (s.message m)).replay l = some c ∧
  (s.resume k m c).replay l = some d

/-- Entry and return may share potential. In particular neither side
needs a separate bound conditional on the outcome of the inner call. -/
noncomputable def gain (l : Log O) (t : Trace A C D M K) (w : Option D.Witness) :=
  let (x,m,k,c,d) := t
  let v := w.bind (s.supply l k m)
  let u := v.bind (r.extract l (s.argument k) (s.message m))
  (B.potential l (s.argument k) u - A.potential l x (u.bind (s.finish l x m k))) +
    (D.potential l d w - C.potential l c v)

variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)] {f g : Log O → ℝ}

/-- Obligations of the enclosing reduction. A trace may be selected by
any adaptive experiment, including one that tried other calls first. -/
def Bounds (f : Log O → ℝ) : Prop :=
  ∀ (p : Algo O (Trace A C D M K)), (∀ l t, p.replay l = some t → s.Played r l t) →
    ∀ choose : Log O → Trace A C D M K → Option D.Witness,
      p.expect [] (fun l t => s.gain r l t (choose l t)) ≤ p.expect [] (fun l _ => f l)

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

/-- Tail invocation keeps the prefix's output as the argument and
has no remaining work after the call. -/
def tail (a : Reduction A B M) (C : Boundary O) (N : Type) :
    Scope A B C C (M × N) N B.Public M where
  enter x m := a.reduce x m.1
  argument := id
  message := Prod.snd
  resume _ _ c := .done c
  prepare x u := (a.prove x u).bind fun (m,v) =>
    (a.reduce x m).bind fun b => .done (m,b,v)
  pack m n w := .done ((m,n),w)
  supply _ _ _ := some
  finish l x m _ := a.extract l x m.1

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
