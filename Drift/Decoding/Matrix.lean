module
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

/-! A two-by-two polynomial change of basis for rational interpolation.
Each row (P,Q) is tested by evaluating P − y Q at a sample point x.
An update kills both discrepancies, charging one degree to a pivot of
minimum weight among the rows with nonzero discrepancy. -/
@[expose] public section
noncomputable section
namespace Drift.Coding.Decode
open Polynomial
open scoped Classical

variable {F : Type} [Field F]

structure Matrix (F : Type) [Field F] where
  a : F[X]
  b : F[X]
  c : F[X]
  d : F[X]

abbrev Weights := ℕ × ℕ

namespace Matrix

def unit : Matrix F := ⟨1,0,0,1⟩
def mul (m n : Matrix F) : Matrix F :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d,
   m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩

def reduce (m : Matrix F) (p : F[X]) : Matrix F :=
  ⟨m.a % p,m.b % p,m.c % p,m.d % p⟩

def test (m : Matrix F) (x y : F) : F × F :=
  (m.a.eval x - y*m.b.eval x,m.c.eval x - y*m.d.eval x)

def act (m : Matrix F) (x : F) (v : F × F) :=
  (m.a.eval x * v.1 + m.b.eval x * v.2,m.c.eval x * v.1 + m.d.eval x * v.2)

theorem assoc (m n l : Matrix F) : (m.mul n).mul l = m.mul (n.mul l) := by
  simp only [mul,mk.injEq]
  repeat' first | constructor | ring

@[simp] theorem unit_mul (m : Matrix F) : unit.mul m = m := by simp [unit,mul]

@[simp] theorem mul_unit (m : Matrix F) : m.mul unit = m := by simp [unit,mul]

theorem test_mul (m n : Matrix F) (x y : F) :
    (m.mul n).test x y = m.act x (n.test x y) := by
  simp only [test,mul,act,eval_add,eval_mul,Prod.mk.injEq]
  constructor <;> ring

theorem test_reduce (m : Matrix F) {x : F} (y : F) {p : F[X]} (root : p.eval x = 0) :
    (m.reduce p).test x y = m.test x y := by
  simp [test,reduce,EuclideanDomain.mod_eq_sub_mul_div,root]

def full (m : Matrix F) := m.a*m.d - m.b*m.c ≠ 0

theorem full.mul {m n : Matrix F} (hm : m.full) (hn : n.full) : (m.mul n).full := by
  have eq : (m.mul n).a * (m.mul n).d - (m.mul n).b * (m.mul n).c =
      (m.a*m.d - m.b*m.c) * (n.a*n.d - n.b*n.c) := by simp only [Matrix.mul]; ring
  unfold full
  rw [eq]
  exact mul_ne_zero hm hn

/-- A shift of k for Q records the degree budget of the message
polynomial that will multiply it. A zero component always fits. -/
def Fits (p : F[X]) (k w : ℕ) := p = 0 ∨ p.natDegree + k ≤ w

def Bounded (m : Matrix F) (k : ℕ) (w : Weights) :=
  Fits m.a 0 w.1 ∧ Fits m.b k w.1 ∧ Fits m.c 0 w.2 ∧ Fits m.d k w.2

variable {p q : F[X]} {k u v : ℕ}
theorem Fits.mono (h : Fits p k u) (le : u ≤ v) : Fits p k v :=
  h.imp_right (fun b => b.trans le)

theorem Fits.add (a : Fits p k u) (b : Fits q k u) : Fits (p+q) k u := by
  rcases a with rfl | a
  · simpa using b
  rcases b with rfl | b
  · simpa using (show Fits p k u from Or.inr a)
  right
  have := natDegree_add_le p q
  omega

theorem Fits.product (a : Fits p 0 u) (b : Fits q k v) : Fits (p*q) k (u+v) := by
  rcases a with rfl | a
  · exact .inl (zero_mul _)
  rcases b with rfl | b
  · exact .inl (mul_zero _)
  right
  have := natDegree_mul_le (p := p) (q := q)
  omega

theorem Fits.scale (a : Fits p k u) (z : F) : Fits (C z * p) k u := by
  simpa using (Fits.product (u := 0) (.inr (by simp)) a : Fits (C z * p) k (0+u))

theorem Fits.raise (a : Fits p k u) (x : F) : Fits ((X-C x)*p) k (u+1) := by
  rw [add_comm]
  exact Fits.product (.inr (by simp)) a

theorem Bounded.mul {m n : Matrix F} (a : m.Bounded 0 (u,u)) (b : n.Bounded 0 (v,v)) :
    (m.mul n).Bounded 0 (u+v,u+v) := by
  obtain ⟨aa,ab,ac,ad⟩ := a
  obtain ⟨ba,bb,bc,bd⟩ := b
  exact ⟨(aa.product ba).add (ab.product bc), (aa.product bb).add (ab.product bd),
    (ac.product ba).add (ad.product bc),(ac.product bb).add (ad.product bd)⟩

end Matrix

structure Change (F : Type) [Field F] where
  mat : Matrix F
  weights : Weights

namespace Change
open Drift.Coding.Decode.Matrix

def pivot (x : F) (e : F × F) (w : Weights) : Change F :=
  if e.1 = 0 ∧ e.2 = 0 then ⟨unit,w⟩
  else if e.2 = 0 ∨ (e.1 ≠ 0 ∧ w.1 ≤ w.2) then
    ⟨⟨X-C x,0,C (-e.2),C e.1⟩,(w.1+1,w.2)⟩
  else ⟨⟨C e.2,C (-e.1),0,X-C x⟩,(w.1,w.2+1)⟩

structure Valid (w : Weights) (n : ℕ) (r : Change F) : Prop where
  full : r.mat.full
  size : r.mat.Bounded 0 (n,n)
  cost : r.weights.1 + r.weights.2 ≤ w.1 + w.2 + n
  apply : ∀ {k} {m : Matrix F}, m.Bounded k w → (r.mat.mul m).Bounded k r.weights

theorem unchanged (w : Weights) (n : ℕ) : Valid w n (⟨unit,w⟩ : Change F) := by
  constructor
  · simp [Matrix.full,unit]
  · simp [Bounded,unit,Fits]
  · simp
  · intro k m h
    simpa using h

theorem pivot_valid (x : F) (e : F × F) (w : Weights) :
    Valid w 1 (pivot x e w) ∧ (pivot x e w).mat.act x e = (0,0) := by
  unfold pivot
  split
  · rename_i eq
    exact ⟨unchanged w 1,by simp [unit,act,eq.1,eq.2]⟩
  rename_i ne
  split
  · rename_i h
    have nz : e.1 ≠ 0 := by tauto
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · simp [Matrix.full,X_sub_C_ne_zero,nz]
    · simp [Bounded,Fits]
    · dsimp; omega
    · intro k m b
      obtain ⟨a,b,c,d⟩ := b
      simp only [Bounded,Matrix.mul,zero_mul,add_zero]
      refine ⟨a.raise x,b.raise x,?_,?_⟩
      · rcases h with z | ⟨_,le⟩
        · simpa [z] using c.scale e.1
        exact ((a.scale _).mono le).add (c.scale _)
      · rcases h with z | ⟨_,le⟩
        · simpa [z] using d.scale e.1
        exact ((b.scale _).mono le).add (d.scale _)
    · simp [act,mul_comm]
  · rename_i h
    have nz : e.2 ≠ 0 := fun h' => h (.inl h')
    have cheap : e.1 = 0 ∨ w.2 ≤ w.1 := by
      by_cases z : e.1 = 0
      · exact Or.inl z
      exact Or.inr (le_of_not_ge (fun le => h (.inr ⟨z,le⟩)))
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · simp [Matrix.full,X_sub_C_ne_zero,nz]
    · simp [Bounded,Fits]
    · dsimp; omega
    · intro k m b
      obtain ⟨a,b,c,d⟩ := b
      simp only [Bounded,Matrix.mul,zero_mul,zero_add]
      refine ⟨?_,?_,c.raise x,d.raise x⟩
      · rcases cheap with z | le
        · simpa [z] using a.scale e.2
        exact (a.scale _).add ((c.scale _).mono le)
      · rcases cheap with z | le
        · simpa [z] using b.scale e.2
        exact (b.scale _).add ((d.scale _).mono le)
    · simp [act,mul_comm]

end Change
end Drift.Coding.Decode
