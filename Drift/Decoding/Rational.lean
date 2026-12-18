module
public import Drift.Decoding.Tree

/-! Recover the message from the lower-weight row of the interpolation
basis. Its two polynomials P and Q satisfy P = Q f at enough correct
points to imply the polynomial identity. Full rank then forces Q ≠ 0. -/
@[expose] public section
noncomputable section
namespace Drift.Coding.Decode
open Polynomial Finset
variable {F I : Type} [Field F]

theorem cancel (p : F[X]) {q : F[X]} (nz : q ≠ 0) : q * p / q = p :=
  mul_left_cancel₀ nz (EuclideanDomain.mul_div_cancel' nz (dvd_mul_right ..))

private theorem read_pair {points : I → F} (inj : Function.Injective points) {G : Finset I}
    {p q f : F[X]} {k w : ℕ} (deg : f.natDegree < k)
    (hp : Matrix.Fits p 0 w) (hq : Matrix.Fits q (k-1) w)
    (nz : ¬(p = 0 ∧ q = 0))
    (agree : ∀ i ∈ G, p.eval (points i) - f.eval (points i) * q.eval (points i) = 0)
    (low : w < G.card) : p / q = f := by
  have bp : p.natDegree ≤ w := by
    rcases hp with h | h
    · simp [h]
    · omega
  have bq : (q*f).natDegree ≤ w := by
    rcases hq with h | h
    · simp [h]
    exact natDegree_mul_le.trans (by omega)
  have eq : p = q*f := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : G => points i)
      (inj.comp Subtype.val_injective)
    · intro i
      rw [eval_mul,mul_comm]
      exact sub_eq_zero.mp (agree _ i.property)
    · rw [Fintype.card_coe]
      exact (max_le bp bq).trans_lt low
  have nonzero : q ≠ 0 := fun h => nz ⟨by rw [eq,h,zero_mul],h⟩
  rw [eq,cancel _ nonzero]

def Change.read (r : Change F) :=
  if r.weights.1 ≤ r.weights.2 then r.mat.a / r.mat.b else r.mat.c / r.mat.d

variable [LinearOrder I] [Fintype I]

def prepare (points : I → F) (S : Finset I) (k : ℕ) :=
  let tree := Tree.plan points
  fun values => (tree.solve S values Matrix.unit (0,k-1)).read

theorem prepare_eq {points : I → F} (inj : Function.Injective points)
    {S G : Finset I} (sub : G ⊆ S) {p : F[X]} {k : ℕ} (deg : p.natDegree < k)
    {values : I → F} (agree : ∀ i ∈ G, values i = p.eval (points i))
    (dist : k + 2 * (S.card - G.card) ≤ S.card) :
    prepare points S k values = p := by
  let r := (Tree.plan points).solve S values Matrix.unit (0,k-1)
  obtain ⟨ok,all⟩ := (Tree.valid points).2 S values Matrix.unit (0,k-1)
  rw [univ_inter] at ok all
  change r.Valid (0,k-1) S.card at ok
  have atGood (i : I) (hi : i ∈ G) : r.mat.test (points i) (p.eval (points i)) = (0,0) := by
    rw [← agree i hi,← Matrix.mul_unit r.mat]
    exact all i (sub hi)
  have bounds := ok.apply (k := k-1) (m := Matrix.unit) (by simp [Matrix.Bounded,Matrix.unit,Matrix.Fits])
  rw [Matrix.mul_unit] at bounds
  obtain ⟨a,b,c,d⟩ := bounds
  have cost : r.weights.1 + r.weights.2 ≤ 0 + (k-1) + S.card := ok.cost
  have nz := ok.full
  unfold Matrix.full at nz
  change r.read = _
  unfold Change.read
  split
  · refine read_pair inj deg a b ?_ (G := G) ?_ (by omega)
    · rintro ⟨ha,hb⟩
      simp [ha,hb] at nz
    · exact fun i hi => congrArg Prod.fst (atGood i hi)
  · refine read_pair inj deg c d ?_ (G := G) ?_ (by omega)
    · rintro ⟨hc,hd⟩
      simp [hc,hd] at nz
    · exact fun i hi => congrArg Prod.snd (atGood i hi)

end Drift.Coding.Decode
