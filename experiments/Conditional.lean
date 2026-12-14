module

public import experiments.Split
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Compare scalar drift with the earlier two-part rule, characterize Sound
by conditioning on the log, and test a second potential on Split's search.
See Conditional.md for the argument.
-/

@[expose] public section
namespace DriftLab.Conditional
noncomputable section
open scoped Classical BigOperators

variable {Q : Type} {O : Q → Type} {X Y M : Type} {A B : Boundary O}
variable [DecidableEq Q]
variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
variable {f : Log O → ℝ}
variable {R : Reduction A B M}

/-- Summing the two former components preserves every upper bound. -/
theorem signed_le_clipped (s t r u : ℝ) :
    (t + u) - (s + r) ≤ max (t - s) 0 + u - r := by
  linarith [le_max_left (t - s) (0 : ℝ)]

/-- The chooser can decline a witness separately on each history. Optimizing
    that choice clips the change above the baseline at none, exactly as before. -/
theorem sound_iff_clipped : Sound R f ↔
    ∀ (adv : Algo O (A.Public × M))
      (choose : Log O → A.Public → M → B.Public → Option B.Witness),
      (R.run adv).expect [] (fun l (x,m,y) =>
        let b := choose l x m y
        let a := b.bind (R.extract l x m)
        max ((B.potential l y b - B.potential l y none) -
             (A.potential l x a - A.potential l x none)) 0 +
          B.potential l y none - A.potential l x none) ≤
      (R.run adv).expect [] (fun l _ => f l) := by
  constructor
  · intro h adv choose
    let pick := fun l x m y =>
      let b := choose l x m y
      let a := b.bind (R.extract l x m)
      if B.potential l y b - A.potential l x a <
         B.potential l y none - A.potential l x none then none else b
    have bound := h adv pick
    unfold Reduction.drift at bound
    refine le_trans (Algo.expect_mono _ _ _ _ ?_) bound
    rintro l ⟨x,m,y⟩
    simp only [pick, max_def]
    split_ifs <;> linarith!
  · intro h adv choose
    unfold Reduction.drift
    refine le_trans (Algo.expect_mono _ _ _ _ ?_) (h adv choose)
    rintro l ⟨x,m,y⟩
    simp only [max_def]
    split_ifs <;> linarith

/-! ## How far does conditioning go for arbitrary adaptive algorithms? -/

private theorem expect_const (p : Algo O X) (l : Log O) (b : ℝ) :
    p.expect l (fun _ _ => b) = b := by
  induction p generalizing l with
  | done => rfl
  | query i next ih =>
    simp only [Algo.expect]
    cases Log.lookup l i <;> simp [ih]

/-- A uniform bound against every adaptive algorithm is equivalent to a
    single local supermartingale bound. The algorithm can stop at any history
    and choose any output. There need not be one horizon for all algorithms. -/
theorem bellman [Nonempty X] (g : Log O → X → ℝ) (b : ℝ)
    (bounded : ∃ c, ∀ l x, g l x ≤ c) :
    (∀ p : Algo O X, p.expect [] g ≤ b) ↔
    ∃ V : Log O → ℝ, V [] ≤ b ∧ HasDrift V (fun _ => 0) ∧
      ∀ l, Log.Clean l → ∀ x, g l x ≤ V l := by
  constructor
  · intro h
    let values (l : Log O) := Set.range fun p : Algo O X => p.expect l g
    let V (l : Log O) := sSup (values l)
    have ne (l) : (values l).Nonempty := ⟨_, .done (Classical.arbitrary X), rfl⟩
    have upper (l) (p : Algo O X) : p.expect l g ≤ V l := by
      obtain ⟨c, hc⟩ := bounded
      apply le_csSup _ (Set.mem_range_self p)
      refine ⟨c, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact (q.expect_mono l g (fun _ _ => c) hc).trans_eq (expect_const q l c)
    refine ⟨V, csSup_le (ne []) ?_, ?_, fun l _ x => upper l (.done x)⟩
    · rintro _ ⟨p, rfl⟩
      exact h p
    intro l _ i fresh
    simp only [sub_zero]
    let t (a : O i) := l ++ [⟨i,a⟩]
    apply le_of_forall_pos_le_add
    intro ε pos
    have approx (a : O i) : ∃ p : Algo O X,
        V (t a) ≤ p.expect (t a) g + ε := by
      obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_lt_of_lt_csSup (ne (t a)) (sub_lt_self (V (t a)) pos)
      exact ⟨p, by linarith⟩
    choose next hnext using approx
    have step := upper l (.query i next)
    simp only [Algo.expect, fresh] at step
    refine le_trans ?_ (add_le_add_left step ε)
    simpa [t, Finset.expect_add_distrib] using
      Finset.expect_le_expect (s := Finset.univ) (fun a _ => hnext a)
  · rintro ⟨V, init, drift, stop⟩ p
    have bound := Algo.bound_from drift p [] .empty g (fun _ ok x _ => stop _ ok x)
    simp only [expect_const, add_zero, sub_zero] at bound
    exact bound.trans init

/-- Optimize a choice made after seeing the entire result, including the log.
    Approximate pointwise. A maximizing witness need not exist. -/
private theorem last_choice {Z : Type} [Nonempty Z] (p : Algo O X)
    (f : Log O → X → Z → ℝ) (b : ℝ) (ub : ∀ l x z, f l x z ≤ b) :
    (∀ pick : Log O → X → Z, p.expect [] (fun l x => f l x (pick l x)) ≤ 0) ↔
    p.expect [] (fun l x => sSup (Set.range (f l x))) ≤ 0 := by
  constructor
  · intro h
    apply le_of_forall_pos_le_add
    intro ε pos
    have approx (l x) : ∃ z, sSup (Set.range (f l x)) ≤ f l x z + ε := by
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (f l x))
        (sub_lt_self _ pos)
      exact ⟨z, by linarith⟩
    choose pick hp using approx
    have e := add_le_add_left (h pick) ε
    rw [← expect_const p [] ε, ← Algo.expect_add] at e
    rw [expect_const] at e
    exact le_trans (Algo.expect_mono _ _ _ _ hp) e
  · intro h pick
    refine le_trans (Algo.expect_mono _ _ _ _ ?_) h
    intro l x
    refine le_csSup ⟨b, ?_⟩ (Set.mem_range_self _)
    rintro _ ⟨z, rfl⟩
    exact ub l x z

/-- Change in potential less f on the log, once verification has finished. -/
def net (R : Reduction A B M) (f : Log O → ℝ)
    (l : Log O) (t : A.Public × M × B.Public) (b : Option B.Witness) : ℝ :=
  let (x,m,y) := t
  B.potential l y b - A.potential l x (b.bind (R.extract l x m)) - f l

/-- After submission the verifier may still query. First run it in the same
    cache, then take the worst witness choice on the resulting log. -/
def stop (R : Reduction A B M)
    (f : Log O → ℝ) (h : Log O) (xm : A.Public × M) : ℝ :=
  let (x,m) := xm
  (R.reduce x m).expect h fun l y => sSup (Set.range (net R f l (x,m,y)))

/-- A single scalar works uniformly for all adversaries and witness choices. -/
theorem sound_iff_local [Nonempty (A.Public × M)]
    (bounded : ∃ c, ∀ l t b, net R f l t b ≤ c) :
    Sound R f ↔
    ∃ V : Log O → ℝ, V [] ≤ 0 ∧ HasDrift V (fun _ => 0) ∧
      ∀ h, Log.Clean h → ∀ xm, stop R f h xm ≤ V h := by
  obtain ⟨c, ub⟩ := bounded
  have hs : ∃ c, ∀ h xm, stop R f h xm ≤ c := by
    refine ⟨c, ?_⟩
    rintro h ⟨x,m⟩
    refine (Algo.expect_mono (R.reduce x m) h _ (fun _ _ => c) ?_).trans_eq
      (expect_const _ _ _)
    intro l y
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨b, rfl⟩
    exact ub _ _ b
  rw [← bellman _ _ hs]
  refine forall_congr' fun adv => ?_
  have eq : adv.expect [] (stop R f) =
      (R.run adv).expect [] (fun l t => sSup (Set.range (net R f l t))) := by
    unfold Reduction.run
    rw [Algo.expect_bind]
    congr 1
    funext h ⟨x,m⟩
    rw [Algo.expect_bind]
    rfl
  rw [eq, ← last_choice _ _ c ub]
  have cancel (pick : Log O → A.Public × M × B.Public → Option B.Witness) :
      (R.run adv).expect [] (fun l t => net R f l t (pick l t)) ≤ 0 ↔
      (R.run adv).expect [] (fun l t =>
        B.potential l t.2.2 (pick l t) - A.potential l t.1 ((pick l t).bind (R.extract l t.1 t.2.1))) ≤
      (R.run adv).expect [] (fun l _ => f l) := by
    rw [← add_le_add_iff_right ((R.run adv).expect [] (fun l _ => f l)) (c := 0),
      zero_add, ← Algo.expect_add]
    simp only [net, sub_add_cancel]
  simp_rw [cancel]
  exact ⟨fun h f => h (fun l x m y => f l (x,m,y)), fun h f => h (fun l t => f l t.1 t.2.1 t.2.2)⟩

/-! ## Two independently sampled bits per key, in either order -/

namespace TwoBits
open Split

variable {K : Type} [DecidableEq K] [Fintype K]

/-- Conditional probability that at least one key already tried has two true
    bits, if all its unseen bits are revealed. Untouched keys do not count. -/
def win (l : Log (bits K)) : ℝ :=
  1 - ∏ k, (1 - live (l.lookup (false,k)) (l.lookup (true,k)))

theorem win_bounds (l : Log (bits K)) : 0 ≤ win l ∧ win l ≤ 1 := by
  unfold win
  constructor
  · apply sub_nonneg.mpr
    apply Finset.prod_le_one₀ <;> intros <;> unfold live <;> split <;> norm_num
  · apply sub_le_self
    apply Finset.prod_nonneg
    intros
    unfold live
    split <;> norm_num

/-- Exact change, conditional on any history. The second bit leaves the
    mean unchanged. A new key adds one quarter of the remaining probability. -/
theorem step (l : Log (bits K)) (i : Bool) (k : K) (fresh : l.lookup (i,k) = none) :
    (𝔼 a : bits K (i,k), win (l ++ [⟨⟨i,k⟩,a⟩])) =
      win l + (1 - win l) * (if first l k = none then 1/4 else 0) := by
  let rest (s : Log (bits K)) :=
    ∏ x ∈ Finset.univ.erase k, (1 - live (s.lookup (false,x)) (s.lookup (true,x)))
  have keep (b : Bool) : rest (l ++ [⟨⟨i,k⟩,b⟩]) = rest l := by
    apply Finset.prod_congr rfl
    intro x hx
    have ne := Ne.symm (Finset.mem_erase.mp hx).1
    cases i <;> simp [Log.lookup, ne]
  have factor (s : Log (bits K)) :
      win s = 1 - rest s * (1 - live (s.lookup (false,k)) (s.lookup (true,k))) := by
    unfold win rest
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  rw [expect_bool]
  simp only [factor, keep, Log.lookup_append]
  cases i
  · have h : first l k = l.lookup (true,k) := first_fresh l false k fresh
    rw [fresh, h]
    rcases l.lookup (true,k) with _ | b
    · norm_num [Log.lookup, live, Option.or]
      linarith
    · cases b <;> norm_num [Log.lookup, live, Option.or] <;> linarith
  · have h : first l k = l.lookup (false,k) := first_fresh l true k fresh
    rw [fresh, h]
    rcases l.lookup (false,k) with _ | b
    · norm_num [Log.lookup, live, Option.or]
      linarith
    · cases b <;> norm_num [Log.lookup, live, Option.or] <;> linarith

theorem drift : HasDrift (O := bits K) win Split.quarters := by
  rintro l _ ⟨i,k⟩ fresh
  have pay (b : Bool) : Split.quarters (l ++ [⟨⟨i,k⟩,b⟩]) =
      Split.quarters l + (if first l k = none then 1/4 else 0) := by
    have eq (x : K) : fee (first (l ++ [⟨⟨i,k⟩,b⟩]) x) =
        fee (first l x) + if k = x then (if first l k = none then 1/4 else 0) else 0 := by
      by_cases e : k = x
      · subst x
        have hh : first (l ++ [⟨⟨i,k⟩,b⟩]) k = (first l k).or (some b) := by
          simp [first, List.findSome?_append]
        rw [hh]
        cases first l k <;> simp [fee]
      · simp [first, List.findSome?_append, e]
    simp [Split.quarters, eq, Finset.sum_add_distrib]
  have s := step l i k fresh
  rw [expect_bool] at s ⊢
  simp only [pay]
  split_ifs at s ⊢ <;> linarith [(win_bounds l).1]

/-- Use the same algorithms and a different middle potential. -/
abbrev middle (K : Type) [Fintype K] [DecidableEq K] : Boundary (bits K) :=
  { mid K with potential := fun l _ b => if b.isSome then win l else 0 }

abbrev beginSearch (K : Type) [Fintype K] [DecidableEq K] :
    Reduction (.input fun (_ : K) (_ : Unit) => False) (middle K) Unit :=
  ⟨(left K).reduce, (left K).prove, (left K).extract⟩

abbrev finishSearch (K : Type) [Fintype K] [DecidableEq K] :
    Reduction (middle K) (.output fun hit : Bool => hit = true) Unit :=
  ⟨(right K).reduce, (right K).prove, (right K).extract⟩

theorem left_bound : Sound (beginSearch K) Split.quarters := by
  refine Sound.ofDrift win ?_ drift ?_
  · simp [win, Split.quarters, first, fee, live, Log.lookup]
  · intro l _ x m y _ b
    cases b <;> simp [middle, Boundary.input, (win_bounds l).1]

theorem right_bound : Sound (finishSearch K) (fun _ => 0) := by
  apply Sound.ofNonincrease
  rintro l ⟨k,a⟩ m y hy w
  simp only [right, Algo.replay, Option.bind_eq_some_iff, Option.some.injEq] at hy
  obtain ⟨u,hu,v,hv,rfl⟩ := hy
  have pos := (win_bounds l).1
  have full (h : u = true) (g : v = true) : win l = 1 := by
    unfold win
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hu, hv, h, g, live]), sub_zero]
  cases a <;> cases u <;> cases v <;> cases w <;>
    simp [middle, right, Boundary.output, pos]
  grind

/-- Recover Split.soundness even with zero potential for a missing witness. -/
theorem bound (adv : Algo (bits K) (K × Unit × Unit)) :
    (((left K).compose (right K)).run adv).prob (fun _ (_,_,hit) => hit = true) ≤
    (((left K).compose (right K)).run adv).expect []
      (fun l _ => ((l.map (·.input.2)).toFinset.card : ℝ) / 4) := by
  simpa [quarters_eq, Reduction.run, Reduction.compose] using knowledgeBound _ _ (fun _ => ())
    ((left_bound (K := K)).compose right_bound) adv

end TwoBits

end
end DriftLab.Conditional
