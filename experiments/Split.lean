module

public import library.Theorems
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
## One challenge in two pieces

A prover wins by finding a key with two true bits. It can start with either
oracle, try other keys, and stop at any time. Every true first bit contributes
1/2 to the intermediate potential. Its expectation is 1/4 per key tried.
The second reduction has nonpositive drift.
-/

namespace DriftLab.Split
open scoped BigOperators
noncomputable section

abbrev bits (K : Type) (_ : Bool × K) := Bool

theorem expect_bool (f : Bool → ℝ) :
    (𝔼 b : Bool, f b) = 1/2 * f false + 1/2 * f true := by
  simp [Finset.expect_eq_sum_div_card, show (Finset.univ : Finset Bool) = {false,true} by decide,
    div_eq_inv_mul, mul_add]

variable {K : Type} [DecidableEq K]

/-- First in the actual query log, regardless of the protocol order. -/
def first (l : Log (bits K)) (k : K) : Option Bool :=
  l.findSome? fun e => if e.input.2 = k then some e.output else none

def fee (a : Option Bool) : ℝ := if a.isSome then 1/4 else 0
def carry (a : Option Bool) : ℝ := if a = some true then 1/2 else 0

/-- Conditional success probability for a started key, zero for an untouched key. -/
def live : Option Bool → Option Bool → ℝ
  | some true, some true => 1
  | some true, none | none, some true => 1/2
  | _, _ => 0

variable [Fintype K]

def quarters (l : Log (bits K)) : ℝ := ∑ k, fee (first l k)

/-- Count every attempt, including keys the prover later discards. -/
def potential (l : Log (bits K)) : ℝ := ∑ k, carry (first l k)

/-- Expected number of winners if the remaining bits of all started keys are revealed. -/
def expectedWins (l : Log (bits K)) : ℝ :=
  ∑ k, live (l.lookup (false,k)) (l.lookup (true,k))

abbrev mid (K : Type) [Fintype K] [DecidableEq K] : Boundary (bits K) where
  Public := K × Bool
  Private := Unit
  Witness := Unit
  potential l _ _ := potential l

/-- The initial claim is always false, so acceptance itself is the bad event. -/
def left (K : Type) [Fintype K] [DecidableEq K] :
    Reduction (.input fun (_ : K) (_ : Unit) => False) (mid K) Unit where
  reduce k _ := .query (false,k) fun a => .done (k,a)
  prove _ _ := .done ((),())
  extract _ _ _ _ := some ()

/-- Recheck the supplied bit because this reduction must also be sound when run
    alone. After `left`, the same query simply returns the recorded answer. -/
def right (K : Type) [Fintype K] [DecidableEq K] :
    Reduction (mid K) (.output fun hit : Bool => hit = true) Unit where
  reduce := fun (k,claimed) _ => .query (false,k) fun a =>
    .query (true,k) fun b => .done (claimed && a && b)
  prove _ _ := .done ((),())
  extract _ _ _ _ := some ()

/-! ## Soundness -/

omit [Fintype K] in
theorem first_fresh (l : Log (bits K)) (i : Bool) (k : K)
    (h : l.lookup (i,k) = none) : first l k = l.lookup ((!i),k) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨⟨j,x⟩,b⟩
    cases i <;> cases j <;> by_cases hx : x = k <;> simp [Log.lookup,first,hx] at * <;> aesop

omit [Fintype K] in
private theorem first_append (l : Log (bits K)) (i b : Bool) (k x : K) :
    first (l ++ [⟨⟨i,k⟩,b⟩]) x = (first l x).or (if k = x then some b else none) := by
  simp [first, List.findSome?_append]

/-- Sum a function of the first answer at each key, in either query order. -/
private theorem sum_first (u : Option Bool → ℝ) (zero : u none = 0) (l : Log (bits K)) :
    ∑ x, u (first l x) = l.sumFresh (fun h e =>
      if first h e.input.2 = none then u (some e.output) else 0) := by
  induction l using List.reverseRec with
  | nil => simp [Log.sumFresh, first, zero]
  | append_singleton l e ih =>
    rcases e with ⟨⟨i,k⟩,b⟩
    rw [Log.sumFresh, List.reverseRec_concat, ← Log.sumFresh, ← ih]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
        ← Finset.sum_erase_add _ (fun x => u (first l x)) (Finset.mem_univ k), add_assoc]
    congr 1
    · apply Finset.sum_congr rfl
      intro x hx
      simp [first_append, Ne.symm (Finset.mem_erase.mp hx).1]
    · rw [first_append]
      cases first l k <;> simp [zero]

/-- The first bit changes expectedWins and potential equally. The second bit may change
    the number of wins, preserving its conditional mean. -/
private theorem second_bit :
    HasDrift (O := bits K) (fun l => expectedWins l - potential l) (fun _ => 0) := by
  rintro l _ ⟨i,k⟩ fresh
  have h := first_fresh l i k fresh
  rw [expect_bool]
  simp only [potential, expectedWins,
    sub_zero, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simp only [Log.lookup_append, first_append]
  by_cases e : k = x
  · subst x
    cases i
    · change first l k = l.lookup (true,k) at h
      rw [h, fresh]
      rcases l.lookup (true,k) with _ | b
      · norm_num [Log.lookup, live, carry, Option.or]
      · cases b <;> norm_num [Log.lookup, live, carry, Option.or]
    · change first l k = l.lookup (false,k) at h
      rw [h, fresh]
      rcases l.lookup (false,k) with _ | b
      · norm_num [Log.lookup, live, carry, Option.or]
      · cases b <;> norm_num [Log.lookup, live, carry, Option.or]
  · cases i <;> simp [Log.lookup, e] <;> linarith

theorem left_sound : Sound (O := bits K) (left K) quarters := by
  refine Sound.mono (f := potential) ?_ ?_
  · intro adv choose
    apply Algo.expect_mono
    rintro l ⟨x,m,y⟩
    simp [mid, Boundary.input]
  · intro X p
    simp only [potential, quarters, sum_first carry (by simp [carry]), sum_first fee (by simp [fee])]
    rw [Algo.expect_sumFresh]
    apply Algo.expect_mono
    intro l _
    apply le_of_eq
    congr 2
    funext h ⟨⟨i,k⟩,b⟩
    dsimp only
    rw [expect_bool]
    by_cases hit : first h k = none <;> norm_num [hit, carry, fee]

private theorem nonneg (a b : Option Bool) : 0 ≤ live a b := by
  unfold live; split <;> norm_num

theorem right_sound : Sound (O := bits K) (right K) (fun _ => 0) := by
  refine Sound.ofDrift (fun l => expectedWins l - potential l) ?_ second_bit ?_
  · simp [expectedWins, potential, first, carry, live, Log.lookup]
  · rintro l _ ⟨k,a⟩ m y hy w
    simp only [right, Algo.replay, Option.bind_eq_some_iff, Option.some.injEq] at hy
    obtain ⟨u,hu,v,hv,rfl⟩ := hy
    have h : live (some u) (some v) ≤ expectedWins l := by
      have h := Finset.single_le_sum (f := fun k => live (l.lookup (false,k)) (l.lookup (true,k)))
        (fun _ _ => nonneg _ _) (Finset.mem_univ k)
      simpa [expectedWins, hu, hv] using h
    cases a <;> cases u <;> cases v <;> cases w <;>
      simp [Boundary.output, live] at h ⊢ <;> linarith

theorem sound : Sound (O := bits K) ((left K).compose (right K)) quarters := by
  simpa using (left_sound (K := K)).compose right_sound

theorem quarters_eq (l : Log (bits K)) :
    quarters l = ((l.map (·.input.2)).toFinset.card : ℝ) / 4 := by
  have seen (k : K) : (first l k).isSome = true ↔ k ∈ l.map (·.input.2) := by
    induction l with
    | nil => simp [first]
    | cons e l ih =>
      by_cases h : e.input.2 = k
      · simp [first, h]
      · simp [first, h, Ne.symm h] at ih ⊢
  have keys : Finset.univ.filter (fun k => (first l k).isSome) = (l.map (·.input.2)).toFinset := by
    ext k; simp [seen]
  simp only [quarters, fee, ← Finset.sum_filter, keys, Finset.sum_const, nsmul_eq_mul]
  simp [div_eq_mul_inv]

/-- Success means finding a key whose two bits are both true. -/
theorem soundness (adv : Algo (bits K) (K × Unit × Unit)) :
    (((left K).compose (right K)).run adv).prob (fun _ (_,_,hit) => hit = true) ≤
    (((left K).compose (right K)).run adv).expect []
      (fun l _ => ((l.map (·.input.2)).toFinset.card : ℝ) / 4) := by
  simpa [quarters_eq] using knowledgeBound _ _ (fun _ => ()) (sound (K := K)) adv

/-! ## Why the difference is signed and the full log matters -/

/-- Clipping the signed change at zero overestimates drift even for a fixed key. -/
theorem clipped :
    ((right Unit).run (.done (((),true),()))).expect []
      (fun l (_,_,hit) => max ((if hit then 1 else 0) - potential l) 0) = 1/8 := by
  norm_num [right, Reduction.run, Algo.bind, Algo.expect, Finset.expect_eq_sum_div_card, Log.lookup,
    potential, first, carry, max_def]

/-- Try both keys and prefer a winning one. Break ties in favor of a true first bit. -/
def select : Algo (bits Bool) ((Bool × Bool) × Unit) :=
  .query (false,false) fun a => .query (true,false) fun b =>
  .query (false,true) fun c => .query (true,true) fun d =>
    if a && b then .done ((false,a),())
    else if c && d then .done ((true,c),())
    else if a then .done ((false,a),()) else .done ((true,c),())

/-- Subtracting only the selected key's potential leaves an expected gain of 1/16.
    Thus it cannot justify the zero bound in `right_sound`. -/
theorem selectedOnly :
    ((right Bool).run select).expect []
      (fun l (x,_,hit) => (if hit then 1 else 0) - carry (first l x.1)) = 1/16 := by
  norm_num [right, select, Reduction.run, Algo.bind, Algo.expect, Finset.expect_eq_sum_div_card,
    Log.lookup, first, carry]

end
end DriftLab.Split
