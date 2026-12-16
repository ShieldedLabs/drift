module

public import library.Core
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace DriftLab
open scoped BigOperators

variable {Q : Type} {O : Q → Type} {X Y : Type}

theorem Algo.bind_done (p : Algo O X) : p.bind Algo.done = p := by
  induction p with
  | done => rfl
  | query q k ih => simp only [Algo.bind, ih]

theorem Algo.bind_assoc {Z : Type} (p : Algo O X) (f : X → Algo O Y) (g : Y → Algo O Z) :
    (p.bind f).bind g = p.bind fun x => (f x).bind g := by
  induction p with
  | done => rfl
  | query i next ih => simp only [Algo.bind, ih]

variable [DecidableEq Q]

theorem Algo.replay_bind (p : Algo O X) (f : X → Algo O Y) (l : Log O) :
    (p.bind f).replay l = (p.replay l).bind fun x => (f x).replay l := by
  induction p with
  | done => rfl
  | query i next ih => simp [bind, replay, ih, Option.bind_assoc]

theorem Log.lookup_append (l t : Log O) (i : Q) :
    Log.lookup (l ++ t) i = (Log.lookup l i).or (Log.lookup t i) :=
  List.findSome?_append

theorem Log.mem_of_lookup {l : Log O} {i : Q} {a : O i}
    (h : l.lookup i = some a) : (⟨i, a⟩ : Entry O) ∈ l := by
  obtain ⟨⟨j, b⟩, mem, hit⟩ := List.exists_of_findSome?_eq_some h
  simp at hit
  obtain ⟨rfl, rfl⟩ := hit
  exact mem

/-- Count distinct queries with a weight for each key, including abandoned attempts. -/
noncomputable def Log.weightedCount (rate : Q → ℝ) (l : Log O) : ℝ :=
  (l.map fun e => rate e.input).sum

omit [DecidableEq Q] in
@[simp] theorem Log.weightedCount_zero (O : Q → Type) :
    Log.weightedCount (O := O) (fun _ => 0) = fun _ => 0 := by
  funext l
  simp [Log.weightedCount]

/-! ## An optional drift argument -/

variable [∀ i, Fintype (O i)]

/-- Conditional on each fresh query, the expected change in φ is at most
    the expected change in f. -/
def HasDrift [∀ i, Nonempty (O i)] (φ f : Log O → ℝ) : Prop :=
  ∀ l, Log.Clean l → ∀ i, Log.lookup l i = none →
    (𝔼 a : O i,
      let t := l ++ [⟨i,a⟩]
      φ t - f t) ≤ φ l - f l

variable [∀ i, Nonempty (O i)]

/-- Induct from an arbitrary history. At the end the payoff need only be
    bounded on the transcript actually replayed. Subtract the value of f at the starting history. -/
theorem Algo.bound_from {φ g : Log O → ℝ}
    (drift : HasDrift φ g) (p : Algo O X) (l : Log O) (ok : Log.Clean l)
    (f : Log O → X → ℝ)
    (finish : ∀ t, Log.Clean (l ++ t) → ∀ x, p.replay (l ++ t) = some x → f (l ++ t) x ≤ φ (l ++ t)) :
    p.expect l f ≤ φ l + p.expect l (fun u _ => g u) - g l := by
  induction p generalizing l with
  | done x => simpa [expect] using finish [] (by simpa) x rfl
  | query i next ih =>
    simp only [expect]
    cases e : Log.lookup l i with
    | some a =>
      apply ih a l ok
      intro t ht x hx
      exact finish t ht x (by rw [replay, Log.lookup_append, e]; exact hx)
    | none =>
      have step (a : O i) := ih a _ (.fresh a ok e) (by
        intro t ht x hx
        rw [List.append_assoc] at ht hx ⊢
        apply finish _ ht x
        rw [replay, Log.lookup_append, e]
        simpa [Log.lookup, Option.or] using hx)
      have avg := Finset.expect_le_expect (s := Finset.univ) fun a _ => step a
      have bound := drift l ok i e
      simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib] at avg bound
      linarith

/-! ## Replaying part of a longer run -/

theorem Algo.expect_of_replay (p : Algo O X) (l : Log O) (x : X) (h : p.replay l = some x)
    (f : Log O → X → ℝ) : p.expect l f = f l x := by
  induction p with
  | done => simp [Algo.replay] at h; subst x; rfl
  | query i next ih =>
    simp only [Algo.replay, Option.bind_eq_some_iff] at h
    obtain ⟨a,ha,h⟩ := h
    simpa only [Algo.expect, ha] using ih a h

theorem Algo.expect_bind_of_replay (p : Algo O X) (q : X → Algo O Y) (l : Log O)
    (g : Log O → Y → ℝ) (f : Log O → X → ℝ)
    (h : ∀ t x, p.replay (l ++ t) = some x →
      (q x).expect (l ++ t) g = f (l ++ t) x) :
    (p.bind q).expect l g = p.expect l f := by
  induction p generalizing l with
  | done x => simpa [Algo.bind, Algo.expect] using h [] x rfl
  | query i next ih =>
    simp only [Algo.bind, Algo.expect]
    cases e : Log.lookup l i with
    | some a =>
      apply ih a l
      intro t x hx
      apply h
      rw [Algo.replay, Log.lookup_append, e]; exact hx
    | none =>
      dsimp only
      apply Finset.expect_congr rfl
      intro a _
      apply ih a
      intro t x hx
      rw [List.append_assoc] at hx ⊢
      apply h
      rw [Algo.replay, Log.lookup_append, e]
      simpa [Log.lookup, Option.or] using hx

/-- Condition the continuation on both the intermediate value and its query log. -/
theorem Algo.expect_bind (p : Algo O X) (k : X → Algo O Y) (l : Log O) (g : Log O → Y → ℝ) :
    (p.bind k).expect l g = p.expect l (fun t x => (k x).expect t g) := by
  apply Algo.expect_bind_of_replay
  intros
  rfl

theorem Algo.expect_add (p : Algo O X) (l : Log O) (f g : Log O → X → ℝ) :
    p.expect l (fun u x => f u x + g u x) = p.expect l f + p.expect l g := by
  induction p generalizing l with
  | done x => rfl
  | query i next ih =>
    simp only [Algo.expect]
    cases e : Log.lookup l i <;> simp [ih, Finset.expect_add_distrib]

theorem Algo.expect_mono (p : Algo O X) (l : Log O) (f g : Log O → X → ℝ) (h : ∀ u x, f u x ≤ g u x) :
    p.expect l f ≤ p.expect l g := by
  induction p generalizing l with
  | done x => exact h l x
  | query i next ih =>
    simp only [Algo.expect]
    cases e : Log.lookup l i with
    | some a => exact ih a _
    | none =>
      exact Finset.expect_le_expect fun a _ => ih a _

variable {A B : Boundary O} {M : Type} {R : Reduction A B M} {f : Log O → ℝ}

/-- A larger algorithm can choose a replayable execution of R. Running R again
    then consumes no fresh queries, so its guarantee applies on the larger log. -/
theorem Sound.inContext (c : Sound R f) (p : Algo O X)
    (pick : X → A.Public × M × B.Public) (choose : Log O → X → Option B.Witness)
    (ok : ∀ l v, p.replay l = some v →
      let (x,m,y) := pick v
      (R.reduce x m).replay l = some y) :
    p.expect [] (fun l v =>
      let (x,m,y) := pick v
      let b := choose l v
      B.potential l y b - A.potential l x (b.bind (R.extract l x m))) ≤
    p.expect [] (fun l _ => f l) := by
  let adv := p.bind fun v =>
    let (x,m,_) := pick v
    .done (x,m)
  have e (g : Log O → A.Public × M × B.Public → ℝ) (f : Log O → X → ℝ)
      (eq : ∀ l v, p.replay l = some v → g l (pick v) = f l v) :
      (R.run adv).expect [] g = p.expect [] f := by
    unfold Reduction.run adv
    rw [Algo.bind_assoc]
    apply Algo.expect_bind_of_replay
    intro t v hv
    rw [← eq _ _ hv]
    apply Algo.expect_of_replay
    specialize ok _ _ hv
    dsimp only at ok ⊢
    simp only [Algo.bind, Algo.replay_bind, ok, Option.bind_some, Algo.replay]
  have u := c adv (fun l _ _ _ => (p.replay l).bind fun v => choose l v)
  unfold Reduction.drift at u
  refine (le_of_eq (e _ _ ?_).symm).trans (u.trans (le_of_eq (e _ _ ?_)))
  · intro l v hv; simp only [hv, Option.bind_some]
  · intros; rfl

/-- Compare payoffs just on executions reachable by the given algorithm. -/
theorem Algo.expect_le_of_replay (p : Algo O X) {a b : Log O → X → ℝ}
    (h : ∀ l x, p.replay l = some x → a l x ≤ b l x) :
    p.expect [] a ≤ p.expect [] b := by
  have eq := Algo.expect_bind_of_replay p Algo.done [] a
    (fun l x => min (a l x) (b l x)) (by
      intro l x ok
      exact (min_eq_left (h l x ok)).symm)
  rw [Algo.bind_done] at eq
  exact (le_of_eq eq).trans (Algo.expect_mono _ _ _ _ (fun _ _ => min_le_right _ _))

end DriftLab
