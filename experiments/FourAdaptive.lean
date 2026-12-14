module

public import experiments.FourBounds
public import library.Probe
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace DriftLab.Folding.Four
open Binary Coding Finset
open scoped Classical BigOperators
local instance : Fintype F := Fintype.ofFinite _

variable (encode : Column →ₗ[F] (Position → F)) (word : Position → Option (Cube 4 F))
  {n : ℕ}

abbrev Label (n : ℕ) := Reply F four n × Nonce four

def root : Query → Query
  | .close x a _ _ _ => .probes x a
  | i => i

def price : Query → ℝ
  | .positions .. => 0
  | _ => 1 / (q:ℝ)

def good (x : State F four (n+1)) :=
  ¬ Bad (view encode word) (fun i => (x.pins i).point)

def table (l : Log Output) (x : State F four (n+1)) (a : Packet F four)
    (p : Points F four n) (k : Label n) : Option (Coins F four n) :=
  l.lookup (.close x a p k.1 k.2)

def gainAt (x : State F four (n+1)) (a : Packet F four)
    (p : Points F four n) (k : Label n) (c : Coins F four n) :=
  increase (view encode word) x a p k.1 c

/-- Each probe and all its possible closes have one account. An ambiguous
entry is charged once at the entry key, so its probes need no account. -/
def account (l : Log Output) : Query → ℝ
  | .entry t => if ∃ z, l.lookup (.entry t) = some z ∧ Bad (view encode word) z then 1 else 0
  | .probes x a => if good encode word x then
      Probe.value (gainAt encode word x a) q (l.lookup (.probes x a)) (table l x a) else 0
  | _ => 0

theorem qpos : (0:ℝ) < q := by unfold q; positivity

theorem best_le (x : State F four n) : x.best (view encode word) ≤ 1 := by
  apply sup'_le
  intro h _
  split
  · exact min_le_left _ _
  · exact zero_le_one

theorem nonneg (l : Log Output) (i : Query) : 0 ≤ account encode word l i := by
  cases i with
  | entry => simp only [account]; split <;> simp
  | probes =>
    simp only [account]
    split
    · exact Probe.positive _ _ qpos (fun _ _ _ => le_max_left ..) _ _
    · exact le_rfl
  | _ => exact le_rfl

private theorem stable (l : Log Output) (i : Query) (a : Output i) (j : Query)
    (ne : root i ≠ j) : account encode word (l ++ [⟨i,a⟩]) j = account encode word l j := by
  cases j with
  | entry t =>
    have neq : i ≠ .entry t := fun eq => ne (congrArg root eq)
    simp only [account,Adaptive.other l a neq]
  | probes x m =>
    have neq : i ≠ .probes x m := fun eq => ne (congrArg root eq)
    have eq : table (l ++ [⟨i,a⟩]) x m = table l x m := by
      funext p k
      exact Adaptive.other l a (show i ≠ .close x m p k.1 k.2 from fun h => ne (h ▸ rfl))
    simp only [account,eq,Adaptive.other l a neq]
  | _ => rfl

private theorem size (n : ℕ) : (q:ℝ) ≤ Fintype.card (Points F four n) := by
  have card : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ (by decide)
  rw [← card]
  let f : F → Points F four n := fun z _ => (fun _ => z,fun _ => z)
  have i : Fin (four.fresh n) := ⟨0,by simp [four]; split <;> decide⟩
  exact Nat.cast_le.mpr (Fintype.card_le_of_injective f fun _ _ h =>
    congrArg (fun p : Points F four n => (p i).2 (0 : Fin 14)) h)

variable (cap : ∀ n, ∀ p : Path F 4 n, ((view encode word).candidates p).card ≤ 2^414)
include cap

private theorem update (l : Log Output) (i : Query) (miss : l.lookup i = none) :
    (𝔼 a : Output i, account encode word (l ++ [⟨i,a⟩]) (root i)) ≤
      account encode word l (root i) + price i := by
  cases i with
  | positions => simp [root,account,price]
  | entry t =>
    simp only [root,account,Adaptive.same l _ _ miss,miss,Option.some.injEq,
      exists_eq_left',reduceCtorEq,false_and,exists_false,ite_false,zero_add,price]
    refine (entry_bound _ cap).trans ?_
    have := qpos
    rw [div_le_div_iff₀ (by positivity) this]
    linarith
  | @probes n x a =>
    have eq (p : Output (.probes x a)) : table (l ++ [⟨.probes x a,p⟩]) x a = table l x a := by
      funext u k
      exact Adaptive.other l p (show Query.probes x a ≠ .close x a u k.1 k.2 by intro h; cases h)
    by_cases ok : good encode word x
    · simp only [root,account,ok,ite_true,eq,Adaptive.same l _ _ miss,miss,price]
      exact Probe.parent _ _ qpos _ (probe_bound encode word cap x a ok)
    · have := qpos
      simp only [root,account,ite_eq_right ok,price,expect_const univ_nonempty]
      positivity
  | @close n x a p e i =>
    have : Nonempty (Coins F four n) := by cases n <;> simp only [Coins, Weights] <;> infer_instance
    have coins (f : Output (.close x a p e i) → ℝ) :
        (𝔼 c ∈ @univ _ (instFintypeOutput (.close x a p e i)), f c) = (𝔼 c : Coins F four n, f c) := by
      cases n <;> rfl
    rw [coins]
    have eq (c : Output (.close x a p e i)) :
        (l ++ [⟨.close x a p e i,c⟩] : Log Output).lookup (.probes x a) =
        l.lookup (.probes x a) :=
      Adaptive.other l c (by intro h; cases h)
    by_cases ok : good encode word x
    · simp only [root,account,ok,ite_true,price]
      simp only [eq]
      let next (c : Coins F four n) := table (l ++ [⟨.close x a p e i,c⟩]) x a
      have before : table l x a p (e,i) = none := miss
      have hit (c) : next c p (e,i) = some c := Adaptive.same l (.close x a p e i) c miss
      have same (c u k) (ne : (u,k) ≠ (p,(e,i))) : next c u k = table l x a u k := by
        rcases k with ⟨v,b⟩
        exact Adaptive.other l (i := .close x a p e i) (j := .close x a u v b) c
          (by intro h; cases h; exact ne rfl)
      have le (c) : gainAt encode word x a p (e,i) c ≤ 1 :=
        max_le zero_le_one ((sub_le_self _ (best_nonneg _ _)).trans (best_le _ _ _))
      exact Probe.child (gainAt encode word x a) q qpos (l.lookup (.probes x a))
        (table l x a) p (e,i) next before hit same (size n) le
    · have := qpos
      simp only [root,account,ite_eq_right ok,price,expect_const univ_nonempty]
      positivity

theorem stage_drift :
    HasDrift (Adaptive.total root (account encode word)) (Log.weightedCount price) := by
  apply Adaptive.drift _ _ _ _ (stable _ _) (update _ _ cap)
  intro i
  cases i <;> simp [account,Log.lookup]
  intro _
  exact Probe.empty ..

omit cap
private def below (n : ℕ) : Query → Prop
  | .probes (n := j) .. => j < n
  | _ => False

/-- A replay uses one distinct probe account at each remaining dimension.
The proof never tries to reconstruct a parent from its child state. -/
private theorem path_cost (l : Log Output) {x : State F four n} {m : Rounds F four n}
    {y : State F four 0}
    (run : ((folds (view encode word) draws n).reduce x m).replay l = some y) :
    y.input = x.input ∧ (∀ t, (folds (view encode word) draws n).extract l x m t = some t) ∧
    (¬Bad (view encode word) (fun i => (x.pins i).point) →
      ∃ S ⊆ Adaptive.active root l, (∀ j ∈ S, below n j) ∧
        y.best (view encode word) ≤ x.best (view encode word) + ∑ j ∈ S, account encode word l j) := by
  induction n with
  | zero =>
    change some x = some y at run
    cases run
    exact ⟨rfl,fun _ => rfl,fun _ => ⟨∅,empty_subset _,by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨⟨a,e,i⟩,ms⟩ := m
    rw [folds.eq_2 (view encode word) draws n,Reduction.compose,Algo.replay_bind] at run
    obtain ⟨_,step,next⟩ := Option.bind_eq_some_iff.mp run
    simp only [round,Algo.replay_bind,Option.bind_eq_some_iff,Algo.replay] at step
    obtain ⟨p,hp,c,hc,eq⟩ := step
    cases eq
    obtain ⟨input,ext,rest⟩ := ih next
    refine ⟨input,fun t => ?_,fun ok => ?_⟩
    · simp only [folds,Reduction.compose,round,Algo.replay_bind,hp,hc,Option.bind_some,Algo.replay]
      exact congrArg (fun z => z.bind some) (ext t)
    obtain ⟨S,sub,small,cost⟩ := rest ok
    simp [draws,Algo.replay] at hp hc
    have mem : Query.probes x a ∈ Adaptive.active root l := Adaptive.mem root hp
    have fresh : Query.probes x a ∉ S := fun h => Nat.lt_irrefl n (small _ h)
    refine ⟨insert (.probes x a) S,insert_subset mem sub,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact Nat.lt_succ_self _
      have h' := small j h
      cases j <;> simp only [below] at h' ⊢
      omega
    rw [sum_insert fresh]
    have le : gainAt encode word x a p (e,i) c ≤ account encode word l (.probes x a) := by
      rw [account,ite_eq_left (show good encode word x from ok),hp]
      exact Probe.covers (gainAt encode word x a) _ qpos (fun _ _ _ => le_max_left ..) p (e,i) (table l x a) hc
    have delta := (le_max_right _ _).trans le
    exact cost.trans (by rw [← add_assoc]; exact add_le_add_left (sub_le_iff_le_add'.mp delta) _)

include cap in
theorem stage_sound : Sound (reduction encode word) (Log.weightedCount price) := by
  apply Sound.ofDrift (Adaptive.total root (account encode word))
    (by simp [Adaptive.total,Adaptive.active,Log.weightedCount]) (stage_drift _ _ cap)
  intro l _ input ms y run w
  unfold reduction stage at run
  rw [Reduction.compose,Algo.replay_bind] at run
  obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp run
  simp only [entry,Algo.replay_bind,Option.bind_eq_some_iff,Algo.replay] at first
  obtain ⟨p,hp,eq⟩ := first
  cases eq
  obtain ⟨inputEq,ext,reach⟩ := path_cost encode word l rest
  have ext' (t) : (reduction encode word).extract l input ms t = some t := by
    simp only [reduction,stage,Reduction.compose,entry,Algo.replay_bind,hp,Option.bind_some,
      Algo.replay]
    exact congrArg (fun z => z.bind some) (ext t)
  have paid : y.best (view encode word) ≤ Adaptive.total root (account encode word) l := by
    by_cases bad : Bad (view encode word) p
    · simp [draws,Algo.replay,Option.bind_eq_some_iff] at hp
      obtain ⟨z,hit,hz⟩ := hp
      have hp : l.lookup (.entry input) = some p := hit.trans hz
      have mem : Query.entry input ∈ Adaptive.active root l := Adaptive.mem root hp
      have full : account encode word l (.entry input) = 1 :=
        ite_eq_left (show ∃ z, l.lookup (.entry input) = some z ∧ Bad (view encode word) z from
          ⟨p,hp,bad⟩)
      exact (best_le _ _ _).trans (full.symm.le.trans (single_le_sum
        (fun i _ => nonneg encode word l i) mem))
    obtain ⟨S,sub,_,cost⟩ := reach bad
    rw [entry_zero (s := four) (view encode word),zero_add] at cost
    exact cost.trans (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nonneg _ _ l j))
  have nn := (best_nonneg _ _).trans paid
  change y.input = input at inputEq
  have back : w.bind ((reduction encode word).extract l input ms) = w := by
    cases w with
    | none => rfl
    | some t => exact ext' t
  rw [back]
  simp only [boundary,inputEq]
  split_ifs <;> linarith

end DriftLab.Folding.Four
