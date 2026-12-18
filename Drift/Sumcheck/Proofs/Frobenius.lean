module

public import Drift.Sumcheck.Proofs.FrobeniusAlgebra
public import Drift.Core.Proofs.Theorems
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Drift.Frobenius
open Binary R1CS Finset
open scoped Classical BigOperators

variable {H F : Type} [Field F] [Fintype F] [CharP F 2] {N k : ℕ}
  (B : Basis F) (fixed : H → Bits (N*128)) (keep : H → Bits (N*128) → Prop)
  {Q : Type} {O : Q → Type} [∀ q, Fintype (O q)] [∀ q, Nonempty (O q)]
  (oracle : Oracle H F N O)

theorem enter_sound : Sound (enter (O := O) B fixed keep) (fun _ => 0) := by
  apply Sound.ofNonincrease
  intro l d m y run a
  simp [enter,Algo.replay] at run
  subst y
  cases a with
  | none => simp [enter,Boundary.input]
  | some W =>
    have back : holds B fixed keep (start B d) W → input fixed keep d (unpack B W) := by
      rintro ⟨⟨rfl,h⟩,eq⟩
      rw [entry,CharTwo.add_eq_zero] at eq
      rw [unpack_pack]
      exact ⟨⟨rfl,by rwa [unpack_pack] at h⟩,eq⟩
    simp [enter,Boundary.input]
    split_ifs <;> grind

private def collision (a : Request H F N) (r : F) : Prop :=
  let W := pack B (fixed a.state.handle)
  twisted a.state W ≠ 0 ∧ twisted (advance a.state a.message r) W = 0

/-- If two distinct challenges repaired a false claim, the affine residual's
constant and slope would both vanish, contradicting the original residual. -/
private theorem unique (a : Request H F N) {r s : F}
    (hr : collision B fixed a r) (hs : collision B fixed a s) : r = s := by
  by_contra ne
  let W := pack B (fixed a.state.handle)
  have er := hr.2
  have es := hs.2
  rw [step] at er es
  have zero : upper a.state W + a.message = 0 :=
    (mul_eq_mul_right_iff.mp (add_left_cancel (er.trans es.symm))).resolve_left ne
  apply hr.1
  rw [split, CharTwo.add_eq_zero.mp zero]
  rw [zero,mul_zero,add_zero] at er
  exact er

private theorem collision_bound (a : Request H F N) :
    (𝔼 r : F, if collision B fixed a r then (1:ℝ) else 0) ≤ 1 / Fintype.card F := by
  rw [expect_eq_sum_div_card,card_univ,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  exact card_le_one.mpr fun _ hr _ hs =>
    unique B fixed a (mem_filter.mp hr).2 (mem_filter.mp hs).2

private def bad (k : ℕ) (q : Q) (r : O q) :=
  ∃ (a : Request H F N) (h : oracle.key a = q),
    a.level = k ∧ collision B fixed a (oracle.draw a (h.symm ▸ r))

omit [∀ q, Fintype (O q)] [∀ q, Nonempty (O q)] in
private theorem atKey (k : ℕ) (a : Request H F N) (r : O (oracle.key a)) :
    bad B fixed oracle k (oracle.key a) r ↔
      a.level = k ∧ collision B fixed a (oracle.draw a r) := by
  constructor
  · rintro ⟨b,h,p⟩
    obtain rfl := oracle.key.injective h
    exact p
  · exact fun p => ⟨a,rfl,p⟩

def charge (k : ℕ) : Q → ℝ :=
  Function.extend oracle.key (fun a => if a.level = k then 1 / Fintype.card F else 0) (fun _ => 0)

private theorem indicator (P T C : Prop) [Decidable P] [Decidable T] [Decidable C]
    (gain : ¬P → T → C) :
    (if T then (1:ℝ) else 0) - (if P then 1 else 0) ≤ if C then 1 else 0 := by
  split_ifs <;> grind

theorem round_sound (k : ℕ) :
    Sound (round B fixed keep oracle k) (Log.weightedCount (charge oracle k)) := by
  apply Sound.ofQuery (fun e => if bad B fixed oracle k e.input e.output then 1 else 0)
    (by intro e; split <;> simp)
  · intro q
    by_cases h : ∃ a, oracle.key a = q
    · obtain ⟨a,rfl⟩ := h
      simp only [charge,oracle.key.injective.extend_apply,atKey]
      by_cases lev : a.level = k
      · simp only [lev,true_and,ite_true]
        exact (Fintype.expect_equiv (oracle.draw a) _ _ (fun _ => rfl)).trans_le
          (collision_bound B fixed a)
      · simp [lev]
    · have no (r : O q) : ¬bad B fixed oracle k q r := fun ⟨a,e,_⟩ => h ⟨a,e⟩
      simp [no,charge,Function.extend,h]
  · intro l x m y run w
    simp [round,Algo.replay,Option.bind_eq_some_iff] at run
    obtain ⟨r,hit,rfl⟩ := run
    refine ⟨_,Log.mem_of_lookup hit,?_⟩
    let a := Request.mk k x m
    have gain (W : Words F N) (no : ¬holds B fixed keep x W)
        (ok : holds B fixed keep (advance x m (oracle.draw a r)) W) :
        bad B fixed oracle k (oracle.key a) r := by
      have e : W = pack B (fixed x.handle) := ok.1.1
      subst W
      exact ⟨a,rfl,rfl,fun eq => no ⟨ok.1,eq⟩,ok.2⟩
    cases w with
    | none => simp [round]; split <;> simp
    | some W =>
      simp only [round,Option.bind_some,Option.some.injEq,exists_eq_left']
      exact indicator _ _ _ (gain W)


theorem rounds_sound (k : ℕ) :
    Sound (rounds B fixed keep oracle k) (Log.weightedCount (rate oracle k)) := by
  induction k with
  | zero =>
    have z : rate oracle 0 = fun _ => 0 := by
      funext q
      simp [rate,Function.extend]
    rw [z,Log.weightedCount_zero]
    exact Sound.id _
  | succ k ih =>
    have e : rate oracle (k+1) = fun q => charge oracle k q + rate oracle k q := by
      funext q
      by_cases h : ∃ a, oracle.key a = q
      · obtain ⟨a,rfl⟩ := h
        simp only [rate,charge,oracle.key.injective.extend_apply]
        split_ifs <;> first | omega | simp
      · simp [rate,charge,Function.extend,h]
    rw [e]
    exact (round_sound B fixed keep oracle k).composeRates ih

theorem verified : Security := by
  intro H F _ _ _ N B fixed keep Q O _ _ oracle
  have h := (enter_sound B fixed keep).compose (rounds_sound B fixed keep oracle 7)
  simp only [zero_add] at h
  apply h.repack
  intro l y w
  simp only [output,holds,finish,result]
  split_ifs <;> grind

end Drift.Frobenius
