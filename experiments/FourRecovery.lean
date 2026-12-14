module

public import experiments.FourAdaptive
public import examples.Proofs.Decoder
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace DriftLab.Folding.Four
open Binary Coding Finset
open scoped Classical BigOperators
local instance : Fintype F := Fintype.ofFinite _

variable (encode : Column →ₗ[F] (Position → F)) (word : Position → Option (Cube 4 F))
  {n : ℕ}

/-- Split the ramp into three intervals. Each endpoint bound below is an
integer inequality on falling factorials, checked by reduction in the kernel. -/
private theorem sample_price (a : ℕ) :
    (a.descFactorial 67 : ℝ) * (1 - min 1 (((a-17407 : ℕ) : ℝ) / 190)) /
      (Nat.descFactorial 65536 67 : ℝ) ≤ 1 / q := by
  have bucket (u r : ℕ) (hi : a ≤ u) (gap : 190 ≤ a-17407+r)
      (check : u.descFactorial 67 * r * q ≤ 190 * Nat.descFactorial 65536 67) :
      (a.descFactorial 67 : ℝ) * (1 - min 1 (((a-17407 : ℕ) : ℝ) / 190)) /
        (Nat.descFactorial 65536 67 : ℝ) ≤ 1 / q := by
    have rem : 1 - min 1 (((a-17407 : ℕ) : ℝ) / 190) ≤ (r:ℝ)/190 := by
      have h : (190:ℝ) ≤ ((a-17407 : ℕ) : ℝ) + r := by exact_mod_cast gap
      rw [sub_le_comm,le_min_iff]
      constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) r)]
    have h := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr (Nat.descFactorial_le 67 hi)) rem
      (sub_nonneg.mpr (min_le_left _ _)) (by positivity)
    refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans ?_
    have den : (0:ℝ) < Nat.descFactorial 65536 67 := by
      exact_mod_cast (show 0 < Nat.descFactorial 65536 67 by decide +kernel)
    rw [div_le_div_iff₀ den qpos,one_mul,← mul_div_assoc,div_mul_eq_mul_div,
      div_le_iff₀' (by norm_num : (0:ℝ) < 190)]
    exact_mod_cast check
  by_cases h : a ≤ 17450
  · exact bucket 17450 190 h (by omega) (by decide +kernel)
  by_cases j : a ≤ 17500
  · exact bucket 17500 147 j (by omega) (by decide +kernel)
  by_cases k : a ≤ 17597
  · exact bucket 17597 97 k (by omega) (by decide +kernel)
  have h' : (190:ℝ) ≤ ((a-17407 : ℕ) : ℝ) := by exact_mod_cast (show 190 ≤ a-17407 by omega)
  rw [min_eq_left (by linarith : (1:ℝ) ≤ ((a-17407 : ℕ) : ℝ)/190), sub_self,mul_zero,zero_div]
  exact one_div_nonneg.mpr qpos.le

variable (decode : (Position → Option F) → Option Column)

def sampleRate : Query → ℝ
  | .positions .. => 1 / (q:ℝ)
  | _ => 0

private def loss : (i : Query) → Output i → ℝ
  | .positions x h, f =>
    if x.exact h ∧ recover (view encode word) decode x h = none then
      if ∀ j, (view encode word).matchesAt x.path h (f j) then
        1 - x.best (view encode word) else 0
    else 0
  | _, _ => 0

private theorem loss_nn (i : Query) (a : Output i) : 0 ≤ loss encode word decode i a := by
  cases i with
  | positions x h =>
    simp only [loss]
    split_ifs <;> first | exact le_rfl | exact sub_nonneg.mpr (best_le ..)
  | _ => exact le_rfl

private theorem avg {d : ℕ} (dec : Corrects (s := four) (view encode word) decode d)
    (dim : d ≤ 17408) (i : Query) :
    (𝔼 a : Output i, loss encode word decode i a) ≤ sampleRate i := by
  cases i with
  | positions x h =>
    by_cases ok : x.exact h ∧ recover (view encode word) decode x h = none
    · simp only [loss,ite_eq_left ok]
      have h₁ := sample_bound (s := four) (view encode word) decode dec dim x h ok.1 ok.2 67
      refine h₁.trans ?_
      rw [Fintype.card_fin]
      change (_ : ℝ) * (1 - min 1 (_ / (2 * ((95 : ℕ) : ℝ)))) / _ ≤ _
      rw [show (2:ℝ) * ((95:ℕ) : ℝ) = 190 by norm_num]
      exact sample_price _
    · simp only [loss,ite_eq_right ok,sampleRate]
      rw [expect_eq_sum_div_card,sum_const_zero,zero_div]
      exact one_div_nonneg.mpr qpos.le
  | _ => simp [loss,sampleRate]

theorem disclose_sound {d : ℕ} (dec : Corrects (s := four) (view encode word) decode d)
    (dim : d ≤ 17408) :
    Sound (disclose (s := four) (O := Output) (view encode word) decode (j := 67)
      (fun x h => .query (.positions x h) .done)) (Log.weightedCount sampleRate) := by
  apply Sound.ofQuery (fun e => loss encode word decode e.input e.output)
    (fun e => loss_nn _ _ _ e.input e.output) (avg _ _ _ dec dim)
  intro l x h y run w
  simp [disclose,Algo.replay_bind,Algo.replay,Option.bind_eq_some_iff] at run
  obtain ⟨f,hit,eq⟩ := run
  cases propext eq
  refine ⟨_,Log.mem_of_lookup hit,?_⟩
  have nn := loss_nn encode word decode (.positions x h) f
  have b := best_nonneg (view encode word) x
  cases w with
  | none =>
    simp [boundary,Boundary.output]
    linarith
  | some u =>
    cases e : recover (view encode word) decode x h with
    | none =>
      simp [disclose,boundary,Boundary.output,e,loss]
      split_ifs <;> try linarith
      · exfalso
        apply_assumption
        exact And.right (by assumption)
      · exfalso
        apply_assumption
        exact And.left (by assumption)
    | some t =>
      have valid := (recover_valid _ _ _ _ e).1.1
      simp [disclose,boundary,Boundary.output,e,valid]
      split_ifs <;> linarith

/-- Every key is charged at exactly one stage. This includes fresh verifier
queries and abandoned attempts, regardless of their order. -/
theorem withDisclosure_sound
    (cap : ∀ n, ∀ p : Path F 4 n, ((view encode word).candidates p).card ≤ 2^414)
    {d : ℕ} (dec : Corrects (s := four) (view encode word) decode d)
    (dim : d ≤ 17408) :
    Sound (withDisclosure encode word decode) (fun l => (l.length : ℝ) / 2^128) := by
  have h := (stage_sound encode word cap).composeRates (disclose_sound encode word decode dec dim)
  have eq : Log.weightedCount (O := Output) (fun i => price i + sampleRate i) =
      fun l => (l.length : ℝ) / 2^128 := by
    have unit : (fun i => price i + sampleRate i) = fun _ => (1:ℝ) / 2^128 := by
      funext i
      cases i <;> norm_num [price,sampleRate,q]
    rw [unit]
    funext l
    simp [Log.weightedCount,div_eq_mul_inv]
  rw [eq] at h
  exact h

theorem knowledge : Knowledge := by
  intro encode word decode d scalar determine dec dim
  apply (withDisclosure_sound encode word decode
    (lists (view encode word) scalar determine) dec dim).knowledge
  exact fun _ _ _ w ext valid => ⟨w,ext,valid⟩

/-- At the information-theoretic level no extra decoder hypothesis is needed. -/
theorem knowledge_exists
    (scalar : ∀ y : Position → F,
      #{x | 17407 < #{i | encode x i = y i}} ≤ 2^413)
    (determine : ∀ S : Finset Position, 17407 < S.card → ∀ x y,
      (∀ i ∈ S, encode x i = encode y i) → x = y) :
    ∃ dec, KnowledgeSound (view encode word).valid (withDisclosure encode word dec).verify
      (fun l x m => (withDisclosure encode word dec).extract l x m ())
      (fun l => (l.length : ℝ) / 2^128) := by
  obtain ⟨dec,correct⟩ :=
    exists_decoder (s := four) (d := 17408) (view encode word) determine
  exact ⟨dec,knowledge encode word dec 17408 scalar determine correct le_rfl⟩

end DriftLab.Folding.Four
