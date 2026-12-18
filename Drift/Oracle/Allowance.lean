module
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Drift.Core.Proofs.Theorems
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-! Keep the local proof of soundness available after the adversary chooses
which branch to use. Each log earns a nonnegative allowance. A successful
replay spends at most that allowance, for any downstream witness. -/
@[expose] public section
noncomputable section
namespace Drift
open scoped Classical BigOperators

variable {Q : Type} {O : Q → Type} [DecidableEq Q]
    [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)] {f g : Log O → ℝ}

structure Allowance (cost : Log O → ℝ) where
  value : Log O → ℝ
  empty : value [] = 0
  nonneg : ∀ l, 0 ≤ value l
  drift : HasDrift value cost

def Allowance.add (a : Allowance f) (b : Allowance g) : Allowance (fun l => f l + g l) where
  value l := a.value l + b.value l
  empty := by rw [a.empty,b.empty,add_zero]
  nonneg l := add_nonneg (a.nonneg l) (b.nonneg l)
  drift := by
    intro l clean i miss
    have h := add_le_add (a.drift l clean i miss) (b.drift l clean i miss)
    simp only [Finset.expect_sub_distrib,Finset.expect_add_distrib] at h ⊢
    linarith

/-- A local charge can be transported to another representation of
the request, provided the response is renamed by a bijection. -/
structure Loss (O : Q → Type) [∀ i, Fintype (O i)] (rate : Q → ℝ) where
  value : Entry O → ℝ
  nonneg : ∀ e, 0 ≤ value e
  mean : ∀ i, (𝔼 a : O i, value ⟨i,a⟩) ≤ rate i

namespace Loss
variable {rate : Q → ℝ} (d : Loss O rate)

omit [DecidableEq Q] [∀ i, Nonempty (O i)] in
theorem nonnegSum (l : Log O) : ∀ v ∈ l.map d.value, 0 ≤ v := by
  simpa using fun e (_ : e ∈ l) => d.nonneg e

def account : Allowance (Log.weightedCount rate (O := O)) where
  value l := (l.map d.value).sum
  empty := rfl
  nonneg l := List.sum_nonneg (d.nonnegSum l)
  drift := by
    intro l _ i _
    have bound := d.mean i
    simp [Log.weightedCount, Finset.expect_sub_distrib, Finset.expect_add_distrib] at bound ⊢
    linarith

theorem single {l : Log O} {e} (h : e ∈ l) : d.value e ≤ d.account.value l :=
  List.single_le_sum (d.nonnegSum l) _ (List.mem_map.mpr ⟨e,h,rfl⟩)

end Loss

variable {A B C : Boundary O} {M N : Type} {r : Reduction A B M} {s : Reduction B C N}

/-- The two seam potentials cancel on the same replay, even when the
    choice of this replay is made after seeing the whole log. -/
def Covers (r : Reduction A B M) (l : Log O) (v : ℝ) :=
  ∀ x m y, (r.reduce x m).replay l = some y → ∀ w,
    B.potential l y w - A.potential l x (w.bind (r.extract l x m)) ≤ v

def Accounted (r : Reduction A B M) (cost : Log O → ℝ) : Prop :=
  ∃ a : Allowance cost, ∀ l, Covers r l (a.value l)

namespace Accounted

theorem sound (h : Accounted r f) (zero : f [] = 0) : Sound r f := by
  obtain ⟨a,cover⟩ := h
  exact Sound.ofDrift a.value (a.empty.trans zero.symm).le a.drift (fun l _ => cover l)

theorem weighted {rate : Q → ℝ} (h : Accounted r (Log.weightedCount rate)) :
    Sound r (Log.weightedCount rate) := h.sound rfl

theorem ofNonincrease (h : ∀ l, Covers r l 0) : Accounted r (fun _ => 0) :=
  ⟨⟨fun _ => 0,rfl,fun _ => le_rfl,by simp [HasDrift]⟩,h⟩

theorem ofQuery {rate : Q → ℝ} (loss : Entry O → ℝ) (pos : ∀ e, 0 ≤ loss e)
    (avg : ∀ i, (𝔼 a : O i, loss ⟨i,a⟩) ≤ rate i)
    (step : ∀ l x m y, (r.reduce x m).replay l = some y → ∀ w,
      ∃ e ∈ l, B.potential l y w - A.potential l x (w.bind (r.extract l x m)) ≤ loss e) :
    Accounted r (Log.weightedCount rate) := by
  let d : Loss O rate := ⟨loss,pos,avg⟩
  refine ⟨d.account,?_⟩
  · intro l x m y hy w
    obtain ⟨e,mem,h⟩ := step l x m y hy w
    exact h.trans (d.single mem)

theorem compose (left : Accounted r f) (right : Accounted s g) :
    Accounted (r.compose s) (fun l => f l + g l) := by
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  refine ⟨a.add b,?_⟩
  rintro l x ⟨m,n⟩ z run w
  rw [Reduction.compose,Algo.replay_bind,Option.bind_eq_some_iff] at run
  obtain ⟨y,ry,sz⟩ := run
  have both := add_le_add (ha l x m y ry (w.bind (s.extract l y n))) (hb l y n z sz w)
  simp only [Reduction.compose,ry,bind,Option.bind_some,Allowance.add]
  rw [add_comm,sub_add_sub_cancel] at both
  simpa only [Option.bind_assoc] using both

theorem composeRates {u v : Q → ℝ} (left : Accounted r (Log.weightedCount u))
    (right : Accounted s (Log.weightedCount v)) :
    Accounted (r.compose s) (Log.weightedCount (fun i => u i + v i)) := by
  convert! left.compose right using 1
  funext l
  simp [Log.weightedCount]

theorem repack {Y : Type} (h : Accounted r f) {e : M ≃ N} {pack : B.Public → Y}
    {potential : Log O → Y → Option B.Witness → ℝ}
    (ok : ∀ l y w, potential l (pack y) w ≤ B.potential l y w) :
    Accounted (r.repack e pack (potential := potential)) f := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  intro l x n z run w
  simp only [Reduction.repack,Algo.replay_bind,Algo.replay,Option.bind_eq_some_iff,
    Option.some.injEq] at run
  obtain ⟨y,ry,rfl⟩ := run
  exact (sub_le_sub (ok l y w) le_rfl).trans (ha l x _ y ry w)

end Accounted
end Drift
