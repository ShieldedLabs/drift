module

public import Drift.Core.Proofs.Theorems
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section
/-! Group related oracle keys under one account. Each first answer changes
only its own account, even if it is a child asked before its parent. -/
noncomputable section
namespace Drift.Adaptive
open Finset
open scoped Classical BigOperators

variable {Q : Type} {O : Q → Type} [DecidableEq Q]

theorem same (l : Log O) (i : Q) (a : O i) (miss : l.lookup i = none) :
    (l ++ [⟨i,a⟩] : Log O).lookup i = some a := by
  rw [Log.lookup_append,miss]
  simp [Log.lookup,Option.or]

theorem other (l : Log O) {i j : Q} (a : O i) (ne : i ≠ j) :
    (l ++ [⟨i,a⟩] : Log O).lookup j = l.lookup j := by
  rw [Log.lookup_append]
  simp [Log.lookup,ne]

variable (root : Q → Q) (value : Log O → Q → ℝ)

def active (l : Log O) := (l.map fun e => root e.input).toFinset

def total (l : Log O) := ∑ j ∈ active root l, value l j

theorem mem {l : Log O} {i : Q} {a : O i} (h : l.lookup i = some a) :
    root i ∈ active root l :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,Log.mem_of_lookup h,rfl⟩)

/-- A single local drift inequality for the account of the new key suffices.
No finiteness assumption on the space of keys or histories. -/
theorem drift [∀ q, Fintype (O q)] [∀ q, Nonempty (O q)] (rate : Q → ℝ)
    (empty : ∀ i, value [] i = 0)
    (stable : ∀ (l : Log O) (i : Q) (a : O i) j, root i ≠ j →
      value (l ++ [⟨i,a⟩]) j = value l j)
    (step : ∀ (l : Log O) i, l.lookup i = none →
      (𝔼 a : O i, value (l ++ [⟨i,a⟩]) (root i)) ≤ value l (root i) + rate i) :
    HasDrift (total root value) (Log.weightedCount rate) := by
  have absent (l : Log O) (j : Q) (h : j ∉ active root l) : value l j = 0 := by
    induction l using List.reverseRecOn with
    | nil => exact empty j
    | append_singleton l e ih =>
      simp [active] at h
      rw [stable l e.input e.output j (Ne.symm h.1)]
      exact ih (by simpa [active] using h.2)
  intro l _ i miss
  let S := (active root l).erase (root i)
  have old : total root value l = value l (root i) + ∑ j ∈ S, value l j := by
    by_cases h : root i ∈ active root l
    · exact (add_sum_erase _ _ h).symm
    simp [S,absent l _ h,erase_eq_of_notMem h,total]
  have add (a : O i) : total root value (l ++ [⟨i,a⟩]) =
      value (l ++ [⟨i,a⟩]) (root i) + ∑ j ∈ S, value l j := by
    have eq : active root (l ++ [⟨i,a⟩] : Log O) = insert (root i) S := by
      ext j
      simp [S,active]
    rw [total,eq,sum_insert (notMem_erase _ _)]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj => stable l i a j (mem_erase.mp hj).1.symm)
  simp only [add,old,Log.weightedCount,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,add_zero,expect_sub_distrib,expect_add_distrib,
    expect_const univ_nonempty]
  linarith [step l i miss]

end Drift.Adaptive
