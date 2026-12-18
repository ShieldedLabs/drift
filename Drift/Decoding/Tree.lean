module
public import Drift.Decoding.Matrix
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-! Balanced rational interpolation. Each subtree returns a matrix of
degree at most its number of retained points. Reduce the incoming matrix
modulo the child's product so only local-size polynomials descend. -/
@[expose] public section
noncomputable section
namespace Drift.Coding.Decode
open Polynomial Finset Lagrange

structure Tree (I F : Type) [Field F] where
  poly : F[X]
  /-- Sum a local cost over the tree, indexed by the degree of each modulus. -/
  charge : (ℕ → ℕ) → ℕ
  solve : Finset I → (I → F) → Matrix F → Weights → Change F

namespace Tree
variable {I F : Type} [Field F]

def empty : Tree I F := ⟨1,fun _ => 0,fun _ _ _ w => ⟨Matrix.unit,w⟩⟩

def leaf [DecidableEq I] (i : I) (x : F) : Tree I F :=
  ⟨X - C x,fun cost => cost 1,fun keep y m w =>
    if i ∈ keep then Change.pivot x (m.test x (y i)) w else ⟨Matrix.unit,w⟩⟩

def join (a b : Tree I F) : Tree I F where
  poly := a.poly * b.poly
  charge cost := a.charge cost + b.charge cost + cost (a.poly * b.poly).natDegree
  solve keep y m w :=
    let l := a.solve keep y (m.reduce a.poly) w
    let r := b.solve keep y ((l.mat.mul (m.reduce b.poly)).reduce b.poly) l.weights
    ⟨r.mat.mul l.mat,r.weights⟩

/-- The shape and position order are fixed before seeing any symbol.
All moduli are fixed. An erasure performs the identity update. -/
def build [DecidableEq I] (x : I → F) : ℕ → List I → Tree I F
  | _, [] => empty
  | 0, i::_ => leaf i (x i)
  | n+1, is => join (build x n (is.take (2^n))) (build x n (is.drop (2^n)))

section Correctness
variable [DecidableEq I] {x : I → F} {S T : Finset I} {a b : Tree I F}

def Valid (x : I → F) (S : Finset I) (a : Tree I F) :=
  a.poly = nodal S x ∧ ∀ keep y m w,
    let r := a.solve keep y m w
    r.Valid w (S ∩ keep).card ∧ ∀ i ∈ S ∩ keep, (r.mat.mul m).test (x i) (y i) = (0,0)

theorem empty_valid : Valid x ∅ empty := by
  refine ⟨by simp [empty],fun _ _ _ w => ⟨Change.unchanged w _,?_⟩⟩
  simp

theorem leaf_valid (i : I) : Valid x {i} (leaf i (x i)) := by
  refine ⟨by simp [leaf,nodal],?_⟩
  intro keep y m w
  by_cases hi : i ∈ keep
  · obtain ⟨ok,kill⟩ := Change.pivot_valid (x i) (m.test (x i) (y i)) w
    simp only [singleton_inter_of_mem hi,leaf,ite_eq_left hi,card_singleton]
    refine ⟨ok,?_⟩
    intro j hj
    obtain rfl := mem_singleton.mp hj
    rw [Matrix.test_mul]
    exact kill
  · simp [leaf,hi,singleton_inter_of_notMem,Change.unchanged]

theorem Valid.join (ha : Valid x S a) (hb : Valid x T b) (dis : Disjoint S T) :
    Valid x (S ∪ T) (a.join b) := by
  constructor
  · simp only [Tree.join,ha.1,hb.1,nodal_eq,prod_union dis]
  intro keep y m w
  let l := a.solve keep y (m.reduce a.poly) w
  let r := b.solve keep y ((l.mat.mul (m.reduce b.poly)).reduce b.poly) l.weights
  obtain ⟨left,sl⟩ := ha.2 keep y (m.reduce a.poly) w
  obtain ⟨right,sr⟩ := hb.2 keep y ((l.mat.mul (m.reduce b.poly)).reduce b.poly) l.weights
  change l.Valid w (S ∩ keep).card at left
  change r.Valid l.weights (T ∩ keep).card at right
  change Change.Valid w _ ⟨r.mat.mul l.mat,r.weights⟩ ∧
    ∀ i ∈ (S ∪ T) ∩ keep, ((r.mat.mul l.mat).mul m).test (x i) (y i) = (0,0)
  have apart : Disjoint (S ∩ keep) (T ∩ keep) := dis.mono inter_subset_left inter_subset_left
  rw [union_inter_distrib_right,card_union_of_disjoint apart]
  refine ⟨⟨right.full.mul left.full,?_,?_,?_⟩,?_⟩
  · rw [add_comm]
    exact right.size.mul left.size
  · exact right.cost.trans ((Nat.add_le_add_right left.cost _).trans_eq (add_assoc ..))
  · intro k n hn
    simp only [Matrix.assoc]
    exact right.apply (left.apply hn)
  intro i hi
  rcases mem_union.mp hi with h | h
  · have z := sl i h
    have root : a.poly.eval (x i) = 0 := by rw [ha.1,eval_nodal_at_node (mem_inter.mp h).1]
    rw [Matrix.test_mul,Matrix.test_reduce _ _ root] at z
    rw [Matrix.assoc,Matrix.test_mul,Matrix.test_mul,show l.mat.act (x i) (m.test (x i) (y i)) = _ from z]
    simp [Matrix.act]
  · have z := sr i h
    have root : b.poly.eval (x i) = 0 := by rw [hb.1,eval_nodal_at_node (mem_inter.mp h).1]
    rw [Matrix.test_mul,Matrix.test_reduce _ _ root,Matrix.test_mul,Matrix.test_reduce _ _ root] at z
    rw [Matrix.assoc,Matrix.test_mul,Matrix.test_mul]
    exact z

theorem build_valid (x : I → F) (n : ℕ) (is : List I)
    (cap : is.length ≤ 2^n) (unique : is.Nodup) :
    Valid x is.toFinset (build x n is) := by
  induction n generalizing is with
  | zero =>
    match is with
    | [] => simp [build,empty_valid]
    | [i] => simp [build,leaf_valid]
    | _::_::_ => simp at cap
  | succ n ih =>
    cases is with
    | nil => simp [build,empty_valid]
    | cons i rest =>
      let l := i::rest
      let a := l.take (2^n)
      let b := l.drop (2^n)
      have eq : a ++ b = l := List.take_append_drop ..
      have nodup : (a ++ b).Nodup := eq.symm ▸ unique
      obtain ⟨left,right,split⟩ := List.nodup_append.mp nodup
      have dis : Disjoint a.toFinset b.toFinset := by
        exact disjoint_left.mpr fun j hj h => split j (List.mem_toFinset.mp hj) j
          (List.mem_toFinset.mp h) rfl
      have ca : a.length ≤ 2^n := by simp [a]
      have cb : b.length ≤ 2^n := by
        rw [pow_succ] at cap
        change (List.drop _ (i::rest)).length ≤ _
        rw [List.length_drop]
        omega
      have result := (ih a ca left).join (ih b cb right) dis
      rw [← List.toFinset_append,eq] at result
      exact result

end Correctness

variable [Fintype I] [LinearOrder I]

/-- Positions are fixed in increasing order. On a binary domain the
program walks consecutive indices without materializing a permutation. -/
def plan (x : I → F) :=
  build x (Nat.clog 2 (Fintype.card I)) (univ.sort (· ≤ ·))

theorem plan_fin {n : ℕ} (x : Fin (2^n) → F) :
    plan x = build x n (List.finRange (2^n)) := by
  rw [plan,Fintype.card_fin,Nat.clog_pow _ _ (by decide),Fin.sort_univ]

section Intervals
variable {N : ℕ} (x : Fin N → F)

def interval (base height : ℕ) (bound : base + 2^height ≤ N) :=
  build x height (List.ofFn fun i : Fin (2^height) => (⟨base+i.val,by omega⟩ : Fin N))

theorem plan_interval {n : ℕ} (y : Fin (2^n) → F) :
    plan y = interval y 0 n (by omega) := by
  rw [plan_fin,interval]
  apply congrArg (build y n)
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp

theorem interval_zero (base : ℕ) (bound : base + 2^0 ≤ N) :
    interval x base 0 bound = leaf (⟨base,bound⟩ : Fin N) (x ⟨base,bound⟩) := by
  rfl

theorem interval_succ (base n : ℕ) (bound : base + 2^(n+1) ≤ N) :
    interval x base (n+1) bound =
      join (interval x base n (by rw [pow_succ] at bound; omega))
        (interval x (base+2^n) n (by rw [pow_succ] at bound; omega)) := by
  have size := bound
  rw [pow_succ] at size
  let leaves := List.ofFn fun i : Fin (2^(n+1)) => (⟨base+i.val,by omega⟩ : Fin N)
  have split : build x (n+1) leaves =
      join (build x n (leaves.take (2^n))) (build x n (leaves.drop (2^n))) := by
    have len : leaves.length = 2^(n+1) := List.length_ofFn
    cases e : leaves with
    | nil =>
      rw [e,List.length_nil] at len
      exact False.elim ((Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) len.symm)
    | cons => rfl
  unfold interval
  rw [split]
  apply congrArg₂ join <;> apply congrArg (build x n) <;> apply List.ext_getElem
  · simp only [leaves,List.length_take,List.length_ofFn]; omega
  · intro i hi hj
    simp [leaves]
  · simp only [leaves,List.length_drop,List.length_ofFn]; omega
  · intro i hi hj
    simp [leaves,Nat.add_assoc]

end Intervals

theorem valid (x : I → F) : Valid x univ (plan x) := by
  simpa only [sort_toFinset,plan] using
    build_valid x (Nat.clog 2 (Fintype.card I)) (univ.sort (· ≤ ·))
      (by simpa using Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card I)) (univ.sort_nodup _)

variable {cost : ℕ → ℕ} {c : ℕ}

omit [Fintype I] in
private theorem level (x : I → F) (localCost : ∀ d, cost d ≤ c * (d + 1)^2)
    (n : ℕ) (is : List I) :
    (build x n is).poly.natDegree ≤ 2^n ∧
    (build x n is).charge cost ≤ 8 * c * (2^n)^2 := by
  induction n generalizing is with
  | zero =>
    cases is with
    | nil => simp [build,empty]
    | cons i rest =>
      simp only [build,leaf,natDegree_X_sub_C,pow_zero,le_refl,true_and]
      have := localCost 1
      simp at *
      omega
  | succ n ih =>
    cases is with
    | nil => simp [build,empty]
    | cons i rest =>
      let a := build x n ((i :: rest).take (2^n))
      let b := build x n ((i :: rest).drop (2^n))
      obtain ⟨da,ca⟩ := ih ((i :: rest).take (2^n))
      obtain ⟨db,cb⟩ := ih ((i :: rest).drop (2^n))
      have d : (a.poly * b.poly).natDegree ≤ 2^(n+1) := by
        rw [pow_succ,mul_two]
        exact natDegree_mul_le.trans (Nat.add_le_add da db)
      have h : (a.poly * b.poly).natDegree + 1 ≤ 2 * 2^(n+1) := by
        have : 0 < (2:ℕ)^(n+1) := Nat.pow_pos (by decide)
        omega
      refine ⟨d,?_⟩
      change a.charge cost + b.charge cost + cost (a.poly * b.poly).natDegree ≤ _
      refine (Nat.add_le_add (Nat.add_le_add ca cb) ((localCost _).trans
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h 2)))).trans ?_
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem quadratic_fin {n : ℕ} (x : Fin (2^n) → F)
    (localCost : ∀ d, cost d ≤ c * (d + 1)^2) :
    (plan x).charge cost ≤ 8 * c * (2^n)^2 := by
  rw [plan_fin]
  exact (level x localCost n _).2

/-- Includes setup of the modulus tree and one solve if the local
charge covers both. The cost of final division and unpacking is separate. -/
theorem quadratic (x : I → F) (localCost : ∀ d, cost d ≤ c * (d + 1)^2) :
    (plan x).charge cost ≤ 32 * c * (Fintype.card I)^2 := by
  by_cases h : Fintype.card I = 0
  · have eq : (univ : Finset I).sort (· ≤ ·) = [] := List.length_eq_zero_iff.mp (by simp [h])
    simp [plan,eq,build,empty]
  have pad : 2 ^ Nat.clog 2 (Fintype.card I) ≤ 2 * Fintype.card I := by
    cases e : Nat.clog 2 (Fintype.card I) with
    | zero => simp only [pow_zero]; omega
    | succ n =>
      have := Nat.pow_lt_of_lt_clog (show n < Nat.clog 2 (Fintype.card I) by omega)
      rw [pow_succ]
      omega
  refine (level x localCost (Nat.clog 2 (Fintype.card I)) (univ.sort (· ≤ ·))).2.trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pad 2)).trans ?_
  exact le_of_eq (by ring)

end Tree
end Drift.Coding.Decode
