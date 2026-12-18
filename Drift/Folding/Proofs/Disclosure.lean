module

public import Drift.Folding.Disclosure
public import Drift.Binary.Proofs.Agreement
import Drift.Core.Proofs.Lemmas
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Drift.Folding
open Binary Finset
open scoped Classical BigOperators
variable {F I Q : Type} [Field F] [Fintype I] {s : Shape} {O : Q → Type}
  (v : View F I s.m s.depth) (decode : (I → Option F) → Option (Cube s.m F))

variable {d : ℕ} (dec : Corrects v decode d)
include dec

theorem recover_at_reference (x : State F s 0) (h : Table F s.m 0)
    (t : Table F s.m s.depth) (pin : x.pinned v t) (project : x.path.apply t = h)
    (enough : d + 2 * ((v.support x.path h).card - (v.support .start t).card) ≤
      (v.support x.path h).card) :
    recover v decode x h = some t := by
  subst h
  let S := v.support x.path (x.path.apply t)
  have decoded (j : Bits s.depth) :
      decode (fun i => if i ∈ S then (v.word i).map (fun a => a j) else none) = some (t j) := by
    refine dec (t j) (fun i => (v.word i).map (fun a => a j)) S _
      (v.support_path _ _) ?_ ?_ enough
    · intro i hi
      have matchAt := (mem_filter.mp hi).2
      unfold View.matchesAt at matchAt
      cases e : v.word i <;> simp_all only [Option.map_none, Option.map_some,
        Option.isSome_some, reduceCtorEq]
    · intro i hi
      have matchAt := (mem_filter.mp hi).2
      unfold View.matchesAt at matchAt
      simpa [Option.map_map, Function.comp_def, Path.apply] using
        congrArg (Option.map fun a => a j) matchAt
  have raw : v.recover decode x.path (x.path.apply t) = some t := by
    unfold View.recover
    dsimp only
    split
    · congr 1
      funext j
      apply Option.some.inj
      rw [Option.some_get]
      exact decoded j
    · rename_i fail
      exact (fail (fun j => by rw [decoded j]; rfl)).elim
  simp [recover, raw, pin]

/-- On a failed recovery the ordinary ramp of twice the width is already paid.
    There is no factor of two in the line bound itself. -/
theorem recovery_floor [Fintype F] (dim : d ≤ v.cutoff + 1) (x : State F s 0)
    (h : Table F s.m 0) (pass : x.exact h) (fail : recover v decode x h = none) :
    min 1 ((((v.support x.path h).card - v.cutoff : ℕ) : ℝ) / (2 * v.width.val)) ≤
      x.best v := by
  have le : v.score x.path (x.pinned v) h ≤ x.best v := by
    unfold State.best
    simpa only [ite_eq_left (show x.eligible h from pass)] using
      (le_sup' (fun t => if x.eligible t then v.score x.path (x.pinned v) t else 0) (mem_univ h))
  refine le_trans ?_ le
  apply min_le_min le_rfl
  have w : (0:ℝ) < v.width.val := by exact_mod_cast v.width.pos
  rw [div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ w.le
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2)]
  unfold View.baseline
  split
  · rename_i ref
    have bad : ¬d + 2 * ((v.support x.path h).card -
        (v.support .start ref.choose).card) ≤ (v.support x.path h).card := by
      intro enough
      have ok := recover_at_reference v decode dec x h _ ref.choose_spec.1 ref.choose_spec.2 enough
      rw [fail] at ok
      contradiction
    exact_mod_cast (show (v.support x.path h).card - v.cutoff ≤
      ((v.support x.path h).card - (v.support .start ref.choose).card) * 2 by omega)
  · exact_mod_cast (show (v.support x.path h).card - v.cutoff ≤
      ((v.support x.path h).card - v.cutoff) * 2 by omega)

/-- Expected remaining gain of one fresh uniform sample of distinct positions
    after fixing a disclosed column. This is a local calculation for a single key. -/
theorem sample_bound [Fintype F] (dim : d ≤ v.cutoff + 1) (x : State F s 0)
    (h : Table F s.m 0) (pass : x.exact h) (fail : recover v decode x h = none) (j : ℕ) :
    (𝔼 f : Fin j ↪ I, if ∀ i, v.matchesAt x.path h (f i) then 1 - x.best v else 0) ≤
      let a := (v.support x.path h).card
      (a.descFactorial j : ℝ) * (1 - min 1 (((a - v.cutoff : ℕ) : ℝ) / (2 * v.width.val))) /
        (Fintype.card I).descFactorial j := by
  let hit := fun f : Fin j ↪ I => ∀ i, v.matchesAt x.path h (f i)
  let S := v.support x.path h
  let restrict : { f // hit f } → (Fin j ↪ ↥S) := fun f => Function.Embedding.codRestrict (↑S : Set I)
    f.val (fun i => mem_filter.mpr ⟨mem_univ _, f.property i⟩)
  have count : #{f | hit f} ≤ S.card.descFactorial j := by
    have inj : Function.Injective restrict := by
      intro f g eq
      exact Subtype.ext (Function.Embedding.ext fun i =>
        congrArg (fun z => (z i : I)) eq)
    rw [← Fintype.card_subtype hit, ← Fintype.card_coe S]
    simpa only [Fintype.card_embedding_eq, Fintype.card_fin] using
      Fintype.card_le_of_injective restrict inj
  rw [Finset.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (recovery_floor v decode dec dim x h pass fail) 1)
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count)
      (sub_nonneg.mpr (min_le_left _ _)))

omit dec in
theorem recover_valid (x : State F s 0) (h : Table F s.m 0) {t : Table F s.m s.depth}
    (found : recover v decode x h = some t) :
    x.pinned v t ∧ x.path.apply t = h := by
  simp [recover, Option.bind_eq_some_iff] at found
  exact found.2

omit dec
variable [Fintype F] [DecidableEq Q] (draw : Draws F s O)

private theorem folds_replay {n : ℕ} {l : Log O} {x : State F s n} {m : Rounds F s n}
    {y : State F s 0} (run : ((folds v draw n).reduce x m).replay l = some y) :
    y.input = x.input ∧ ∀ t, (folds v draw n).extract l x m t = some t := by
  induction n with
  | zero =>
    change some x = some y at run
    cases run
    exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨⟨a,e,i⟩,ms⟩ := m
    rw [folds, Reduction.compose, Algo.replay_bind] at run
    obtain ⟨_,step,next⟩ := Option.bind_eq_some_iff.mp run
    simp only [round, Algo.replay_bind, Option.bind_eq_some_iff, Algo.replay] at step
    obtain ⟨p,hp,c,hc,eq⟩ := step
    cases eq
    obtain ⟨input, ext⟩ := ih next
    refine ⟨input,fun t => ?_⟩
    simp only [folds, Reduction.compose, round, Algo.replay_bind, hp, hc, Option.bind_some,
      Algo.replay]
    exact congrArg (fun z => z.bind some) (ext t)

/-- The actual composition replays exactly one path. No earlier reduction decodes
    again, even when recovery failed. -/
theorem protocol_extract {j : ℕ} (positions : State F s 0 → Table F s.m 0 → Algo O (Fin j ↪ I))
    {l : Log O} {input : Binary.Sum F s.m s.depth} {ms} {x : State F s 0}
    (run : ((stage v draw).reduce input ms).replay l = some x) (h : Table F s.m 0) :
    x.input = input ∧
    (protocol v decode positions draw).extract l input (ms,h) () = recover v decode x h := by
  have eq : x.input = input ∧ ∀ t, (stage v draw).extract l input ms t = some t := by
    rw [stage, Reduction.compose, Algo.replay_bind] at run
    obtain ⟨_,step,next⟩ := Option.bind_eq_some_iff.mp run
    simp only [entry, Algo.replay_bind, Option.bind_eq_some_iff, Algo.replay] at step
    obtain ⟨p,hp,eq⟩ := step
    cases eq
    obtain ⟨startEq,ext⟩ := folds_replay v draw next
    refine ⟨startEq,fun t => ?_⟩
    simp only [stage, Reduction.compose, entry, Algo.replay_bind, hp, Option.bind_some,
      Algo.replay]
    exact congrArg (fun z => z.bind some) (ext t)
  refine ⟨eq.1,?_⟩
  simp only [protocol, Reduction.compose, run]
  change (recover v decode x h).bind ((stage v draw).extract l input ms) = _
  cases recover v decode x h
  · rfl
  · exact eq.2 _

end Drift.Folding
