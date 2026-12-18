module

public import Drift.Coding.Proofs.Inherited
import Drift.Coding.Proofs.Projection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
/-! Transfer a scalar list bound to tuples of any width. A random projection
    preserves every joint match. When it adds none at available positions,
    the projected column identifies the whole tuple among the candidates. -/
noncomputable section
namespace Drift.Binary.View
open Coding Finset
open scoped Classical

private theorem count {T W : Type} [Fintype W] [Nonempty W] (S : Finset T)
    (good : T → W → Prop) {q d L : ℕ}
    (bad : ∀ t ∈ S, #{w | ¬good t w} * q ≤ d * Fintype.card W)
    (few : ∀ w, #{t ∈ S | good t w} ≤ L) :
    S.card * (q - d) ≤ L * q := by
  have each (t : T) (ht : t ∈ S) :
      Fintype.card W * (q-d) ≤ (∑ w, if good t w then 1 else 0) * q := by
    rw [sum_boole, Nat.cast_id, Nat.mul_sub]
    apply Nat.sub_le_iff_le_add.mpr
    have h := card_filter_add_card_filter_not (s := univ) (good t)
    rw [card_univ] at h
    rw [← h,add_mul,add_comm _ _,mul_comm _ d]
    simpa [h,add_comm] using Nat.add_le_add_right (bad t ht) (#{w | good t w} * q)
  have h := sum_le_sum each
  rw [sum_const, smul_eq_mul, ← sum_mul, sum_comm] at h
  simp only [sum_boole, Nat.cast_id] at h
  have cap := sum_le_sum (s := univ) fun w _ => few w
  rw [sum_const,card_univ,smul_eq_mul] at cap
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := W))
  simpa only [mul_left_comm, mul_assoc] using h.trans (Nat.mul_le_mul_right _ cap)

variable {F I : Type} [Field F] [Fintype F] [Fintype I] {b m n : ℕ}
    (v : View F I m b) (p : Path F b n)

private def combine (w : Cube n F) (t : Table F m n) : Cube m F := ∑ j, w j • t j

private def dot (w u : Cube n F) := ∑ j, w j * u j

omit [Fintype F] [Fintype I] in
private theorem projected (w : Cube n F) (t : Table F m n) (i : I) :
    v.encode (combine w t) i = dot w (fun j => v.encode (t j) i) := by
  simp [combine,dot]

private def faithful (t : Table F m n) (w : Cube n F) : Prop :=
  ∀ i u, (v.word i).map p.apply = some u →
    v.encode (combine w t) i = dot w u → v.matchesAt p t i

private theorem losses (t : Table F m n) (ht : t ∈ v.candidates p) :
    #{w | ¬v.faithful p t w} * Fintype.card F ≤
      (Fintype.card I - (v.cutoff+1)) * Fintype.card (Cube n F) := by
  let miss := univ \ v.support p t
  let bad (i : I) : Finset (Cube n F) :=
    {w | ∃ u, (v.word i).map p.apply = some u ∧ v.encode (combine w t) i = dot w u}
  have each (i : I) (hi : i ∈ miss) :
      (bad i).card * Fintype.card F ≤ Fintype.card (Cube n F) := by
    cases hu : (v.word i).map p.apply with
    | none => simp only [bad,hu]; simp
    | some u =>
      have ne : (fun j => v.encode (t j) i) ≠ u := fun eq =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,by rw [matchesAt,hu,eq]⟩)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
      refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
        (affine_bound (fun j => v.encode (t j) i - u j) 0 j (sub_ne_zero.mpr hj))
      intro w hw
      obtain ⟨u',e,h⟩ := (mem_filter.mp hw).2
      rw [hu,Option.some.injEq] at e
      subst u'
      rw [projected] at h
      exact mem_filter.mpr ⟨mem_univ _,by simp only [mul_sub,sum_sub_distrib]; exact sub_eq_zero.mpr h⟩
  have cover : ({w | ¬v.faithful p t w} : Finset (Cube n F)) ⊆ miss.biUnion bad := by
    intro w hw
    have h := (mem_filter.mp hw).2
    unfold faithful at h
    push Not at h
    obtain ⟨i,u,e,hit,fail⟩ := h
    exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,fun hi => fail (mem_filter.mp hi).2⟩,
      mem_filter.mpr ⟨mem_univ _,u,e,hit⟩⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)).trans
  rw [sum_mul]
  apply (sum_le_sum each).trans
  rw [sum_const,smul_eq_mul,show miss.card = _ from card_sdiff_of_subset (subset_univ _),card_univ]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (mem_filter.mp ht).2 _)

/-- The scalar cap applies to every completed word. The second assumption
    says that cutoff + 1 positions determine a column. No width factor. -/
theorem interleaved_bound {L : ℕ}
    (scalar : ∀ y : I → F, #{x | v.cutoff < #{i | v.encode x i = y i}} ≤ L)
    (determine : ∀ S : Finset I, v.cutoff < S.card → ∀ x y,
      (∀ i ∈ S, v.encode x i = v.encode y i) → x = y) :
    (v.candidates p).card * (Fintype.card F - (Fintype.card I - (v.cutoff+1)))
      ≤ L * Fintype.card F := by
  apply count (v.candidates p) (v.faithful p) (v.losses p)
  intro w
  let y := fun i => dot w (((v.word i).map p.apply).getD 0)
  apply le_trans _ (scalar y)
  apply card_le_card_of_injOn (combine w)
  · intro t ht
    have cand := (mem_filter.mp (mem_filter.mp ht).1).2
    refine mem_filter.mpr ⟨mem_univ _,cand.trans_le (card_le_card ?_)⟩
    intro i hi
    have eq := (mem_filter.mp hi).2
    unfold matchesAt at eq
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold y
    rw [eq,projected]
    rfl
  · intro t ht u hu eq
    have cand := (mem_filter.mp (mem_filter.mp hu).1).2
    have safe := (mem_filter.mp ht).2
    funext j
    apply determine (v.support p u) cand
    intro i hi
    have matchU := (mem_filter.mp hi).2
    have matchT := safe i _ matchU (by rw [eq,projected])
    exact congrFun (Option.some.inj (matchT.symm.trans matchU)) j

end Drift.Binary.View
