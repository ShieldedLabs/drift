module

public import library.Agreement
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace DriftLab.Binary
open Finset
open scoped Classical
variable {F I : Type} [Field F] {b m n : ℕ}

private theorem two_folds {r u : F} (ne : r ≠ u) {x y : Cube (n+1) F}
    (hr : fold r x = fold r y) (hu : fold u x = fold u y) : x = y := by
  funext i
  have a := congrFun hr (Fin.tail i)
  have c := congrFun hu (Fin.tail i)
  simp only [fold, side, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at a c
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [← Fin.cons_self_tail i]
  cases i 0 with
  | false => linear_combination -u * a + r * c
  | true => linear_combination (1-u) * a - (1-r) * c

namespace View
variable [Fintype I] (v : View F I m b)

omit [Fintype I] in
/-- Projecting an encoded tuple is encoding the projected table. -/
private theorem one_step (p : Path F b (n+1)) (t : Table F m (n+1)) (r : F) (i : I) :
    v.matchesAt (p.push r) (fold r t) i ↔
      ((v.word i).map p.apply).map (fold r) = some (fold r (fun j => v.encode (t j) i)) := by
  simp only [matchesAt, Option.map_map, Function.comp_def, Path.apply]
  have eq : (fun j => v.encode (fold r t j) i) = fold r (fun j => v.encode (t j) i) := by
    funext j
    simp [fold, side]
  rw [eq]

theorem support_step (p : Path F b (n+1)) (t : Table F m (n+1)) (r : F) :
    v.support p t ⊆ v.support (p.push r) (fold r t) := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, (v.one_step p t r i).mpr ?_⟩
  exact congrArg (Option.map (fold r)) (mem_filter.mp hi).2

theorem support_path (p : Path F b n) (t : Table F m b) :
    v.support .start t ⊆ v.support p (p.apply t) := by
  induction p with
  | start => exact Subset.rfl
  | push p r ih => exact ih.trans (v.support_step p _ r)

omit [Fintype I] in
private theorem match_twice (p : Path F b (n+1)) (t : Table F m (n+1)) {r u : F}
    (ne : r ≠ u) (i : I) (a : v.matchesAt (p.push r) (fold r t) i)
    (c : v.matchesAt (p.push u) (fold u t) i) : v.matchesAt p t i := by
  rw [v.one_step] at a c
  unfold matchesAt
  cases h : (v.word i).map p.apply <;> simp [h] at a c ⊢
  exact two_folds ne a c

/-- New matches are disjoint across the whole scalar line, including for partial words. -/
theorem extra_matches [Fintype F] (p : Path F b (n+1)) (t : Table F m (n+1)) :
    ∑ r : F, ((v.support (p.push r) (fold r t)).card - (v.support p t).card) ≤
      Fintype.card I - (v.support p t).card := by
  let a := v.support p t
  let extra := fun r => v.support (p.push r) (fold r t) \ a
  have disj : (↑(univ : Finset F) : Set F).PairwiseDisjoint extra := by
    intro r _ u _ ne
    apply disjoint_left.mpr
    intro i hr hu
    obtain ⟨rmatch,miss⟩ := mem_sdiff.mp hr
    have umatch := (mem_sdiff.mp hu).1
    exact miss (mem_filter.mpr ⟨mem_univ _, v.match_twice p t ne i
      (mem_filter.mp rmatch).2 (mem_filter.mp umatch).2⟩)
  have sub : univ.biUnion extra ⊆ univ \ a := by
    intro i hi
    obtain ⟨r,_,h⟩ := mem_biUnion.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  have bound := card_le_card sub
  rw [card_biUnion disj, card_sdiff_of_subset (subset_univ _), card_univ] at bound
  simpa only [extra, a, card_sdiff_of_subset (v.support_step p t _)] using bound

end View
end DriftLab.Binary
