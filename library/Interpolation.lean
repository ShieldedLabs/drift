module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.List.GetD

@[expose] public section
noncomputable section
/-! Interpolation over a product of sets of roots of unity. -/
namespace DriftLab.Interpolation
open Polynomial
open scoped Classical

/-- One coordinate of the interpolation grid, and the point at which to evaluate it. -/
structure Axis (F : Type) [Field F] (d : ℕ) where
  μ : Finset F
  B : F
  nonempty : μ.Nonempty
  roots : ∀ b ∈ μ, b ^ μ.card = 1
  size : μ.card ≤ d

variable {F : Type} [Field F] {d : ℕ}

/-- Interpolate each axis in turn, for scalars or for polynomials of degree < d. -/
def grid {V : Type} [AddCommMonoid V] [Module F V] :
    List (Axis F d) → (List F → V) → V
  | [], g => g []
  | a :: tail, g => ∑ b ∈ a.μ, (Lagrange.basis a.μ id b).eval a.B •
      grid tail (fun bs => g (b :: bs))

/-- Substitute the earlier challenges, X, then the remaining grid coordinates. -/
def line (f : MvPolynomial ℕ F) (cs bs : List F) : F[X] :=
  MvPolynomial.aeval (fun i => (cs.map C ++ X :: bs.map C).getD i 0) f

structure Poly (F : Type) [Field F] (d : ℕ) where
  f : MvPolynomial ℕ F
  degree : ∀ cs bs, (line f cs bs).degree < (d : WithBot ℕ)

variable (p : Poly F d) (cs : List F) (rest : List (Axis F d))

def value : F := grid rest fun bs => MvPolynomial.eval (fun i => (cs ++ bs).getD i 0) p.f

/-- Remainder and quotient on division by the vanishing polynomial of an axis. -/
structure DivRem (F : Type) [Field F] where
  r : F[X]
  q : F[X]

variable (a : Axis F d) (m : DivRem F)

def DivRem.poly : F[X] := m.r + (X ^ a.μ.card - 1) * m.q

def DivRem.fits : Prop :=
  m.r.degree < (a.μ.card : WithBot ℕ) ∧ m.q.degree < ((d - a.μ.card : ℕ) : WithBot ℕ)

def divide (f : F[X]) : DivRem F :=
  let z := X ^ a.μ.card - 1
  ⟨f %ₘ z, f /ₘ z⟩

/-- Leave the next variable free. The weighted sum stays in the same degree space. -/
def slice : degreeLT F d :=
  grid rest fun bs => ⟨line p.f cs bs, mem_degreeLT.mpr (p.degree cs bs)⟩

/-- Evaluating at the challenge advances the claim by one coordinate. -/
theorem eval_slice (c : F) : (slice p cs rest : F[X]).eval c = value p (cs ++ [c]) rest := by
  have map (g : List F → degreeLT F d) :
      (grid rest g).val.eval c = grid rest (fun bs => (g bs : F[X]).eval c) := by
    induction rest generalizing g with
    | nil => rfl
    | cons a tail ih => simp [grid, eval_finsetSum, eval_smul, ih]
  rw [slice, map, value]
  congr 1
  funext bs
  change aeval c (MvPolynomial.aeval _ p.f) = MvPolynomial.aeval _ p.f
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  simpa [List.map_map, Function.comp_def] using
    (List.getD_map (cs.map C ++ X :: bs.map C) 0 (n := i) (aeval c)).symm

theorem DivRem.degree (h : m.fits a) : (m.poly a).degree < (d : WithBot ℕ) := by
  refine (degree_add_le _ _).trans_lt (max_lt (h.1.trans_le (WithBot.coe_le_coe.mpr a.size)) ?_)
  rw [degree_mul, ← C_1 (R := F), degree_X_pow_sub_C (Finset.card_pos.mpr a.nonempty)]
  refine (WithBot.add_lt_add_left WithBot.coe_ne_bot h.2).trans_eq ?_
  exact congrArg (fun n : ℕ => (n : WithBot ℕ)) (Nat.add_sub_of_le a.size)

/-- The quotient term vanishes at every grid node. -/
theorem interpolate (h : m.fits a) (eq : m.poly a = (slice p cs rest : F[X])) :
    m.r.eval a.B = value p cs (a :: rest) := by
  have r : m.r = Lagrange.interpolate a.μ id (fun b => value p (cs ++ [b]) rest) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ (fun _ _ _ _ e => e) h.1
    intro b hb
    rw [← eval_slice, ← eq]
    simp [DivRem.poly, a.roots b hb]
  rw [r]
  simp [Lagrange.interpolate_apply, eval_finsetSum, value, grid, mul_comm]

end DriftLab.Interpolation
