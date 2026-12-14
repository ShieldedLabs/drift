module

public import experiments.FourFolds
public import examples.Proofs.Close
public import library.Coding.Interleaving
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
/-! Local bounds for the four-fold schedule. Here n counts remaining folds.
    All numbers are exact. No commitment or oracle scheduling hypothesis. -/
noncomputable section
namespace DriftLab.Folding.Four
open Binary Coding Finset
open scoped Classical BigOperators
local instance : Fintype F := Fintype.ofFinite _

def q : ℕ := 2^128
def B : ℝ := 48129 / 95
def C (n : ℕ) := q^(4-n) * (2^414 * (2^414-1) / 2) * (n+14)^10 * (32*q) / q^10
def K (n : ℕ) := min (q+C n) ((q + Nat.sqrt (q^2 + 8*q*C n)) / 2)

private theorem card_F : Fintype.card F = q := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card _ _ (by decide)

private theorem pair_budget (n : ℕ) (hn : n ≤ 4) :
    (q : ℝ)^(4-n) * (2^414 : ℕ).choose 2 * (((n : ℝ) + 14) / q)^10 ≤
      (C n + 1 : ℝ) / (32 * q) := by
  rw [Nat.choose_two_right, div_pow, ← mul_div_assoc, div_le_div_iff₀
    (by unfold q; positivity) (by unfold q; positivity)]
  have le : q^(4-n) * (2^414 * (2^414-1) / 2) * (n+14)^10 * (32*q) ≤ (C n + 1) * q^10 := by
    interval_cases n <;> decide +kernel
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
    (Nat.cast_le (α := ℝ)).mpr le

private theorem fresh_budget (n : ℕ) (hn : n < 4) :
    128 * ((((n : ℝ) + 14) / q)^four.fresh n * (K n : ℝ)^3) ≤ 3 * B * (B - 1) := by
  have le : 128 * ((n+14)^four.fresh n * (K n)^3) * (95*95) ≤
      3 * 48129 * 48034 * q^four.fresh n := by interval_cases n <;> decide +kernel
  have ratio : 3 * B * (B - 1) = (3 * 48129 * 48034 : ℝ) / (95*95) := by
    norm_num [B]
  rw [ratio,div_pow,div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀
    (by unfold q; positivity) (by positivity)]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using
    (Nat.cast_le (α := ℝ)).mpr le

private theorem raw_budget (n : ℕ) (hn : n < 4) :
    B + (if n = 0 then 0 else (K n : ℝ) / q) ≤ 512 := by
  split
  · norm_num [B]
  · rename_i ne
    have le : K n ≤ 2*q := by interval_cases n <;> first | contradiction | decide +kernel
    have h : (K n : ℝ) / q ≤ 2 := by
      apply (div_le_iff₀ (by unfold q; positivity : (0:ℝ) < q)).mpr
      simpa using (Nat.cast_le (α := ℝ)).mpr le
    exact (add_le_add_right h B).trans (by norm_num [B])

variable (v : View F Position 14 4)

/-- One scalar list hypothesis suffices for the entire stage. -/
theorem lists (scalar : ∀ y : Position → F,
      #{x | v.cutoff < #{i | v.encode x i = y i}} ≤ 2^413)
    (determine : ∀ S : Finset Position, v.cutoff < S.card → ∀ x y,
      (∀ i ∈ S, v.encode x i = v.encode y i) → x = y)
    (n : ℕ) (p : Path F 4 n) : (v.candidates p).card ≤ 2^414 := by
  have le := v.interleaved_bound p scalar determine
  rw [card_F, Fintype.card_fin] at le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q - 65536 by decide +kernel)
  apply le_trans _ (show 2^413 * q ≤ 2^414 * (q - 65536) by decide +kernel)
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.sub_le _ _) _)).trans le

def Bad (z : Fin 10 → Point F 14 4) := ∃ n : Fin 5, C n < v.ambiguity n z

theorem entry_bound (cap : ∀ n, ∀ p : Path F 4 n, (v.candidates p).card ≤ 2^414) :
    chance (Bad v) ≤ 5 / (32 * (q : ℝ)) := by
  have h := v.simultaneous 10 C (fun _ => 2^414) (D := 32 * q) (by unfold q; positivity)
    (fun n _ => cap n) (by
      intro n hn
      right
      rw [card_F]
      exact pair_budget n hn)
  norm_num only [Nat.cast_ofNat, Nat.cast_succ] at h
  exact h

/-- Per-key inequalities in units of 1/q. At a fresh probe, 128 is the
    number of possible nonces times the tag pass probability. Each fresh
    nonce can spend just its own share of the excess for this reply. -/
theorem local_bounds (encode : Column →ₗ[F] (Position → F)) (word : Position → Option (Cube 4 F))
    (cap : ∀ n, ∀ p : Path F 4 n, ((view encode word).candidates p).card ≤ 2^414)
    {n : ℕ} (x : State F four (n+1)) (a : Packet F four)
    (ok : ¬Bad (view encode word) (fun i => (x.pins i).point))
    (w : Weights F n (four.fresh n)) :
    128 * (𝔼 p, ∑ e, excess B (gain (view encode word) x a p e w)) ≤ 1 ∧
    ∀ p e, (𝔼 c, increase (view encode word) x a p e c) ≤
      (1 + excess B (gain (view encode word) x a p e w) / 512) / q := by
  let v := view encode word
  have hn : n < 4 := x.path.remaining
  have good (i : Fin 5) : v.ambiguity i (fun j => (x.pins j).point) ≤ C i :=
    le_of_not_gt fun h => ok ⟨i,h⟩
  have pin : v.ambiguity 4 (fun j => (x.pins j).point) = 0 :=
    Nat.eq_zero_of_le_zero ((good 4).trans (by decide +kernel))
  have bound : poolSize v x a ≤ K n := by
    obtain ⟨_,lin,sq⟩ := pool_caps (s := four) (n := n) v x a (C := C n) (L := 2^414) (good ⟨n,by omega⟩) (cap n)
    rw [card_F] at lin sq
    exact le_min lin (root_bound sq)
  have size := (Nat.cast_le (α := ℝ)).mpr bound
  constructor
  · have width : ((Fintype.card Position - v.cutoff : ℕ) : ℝ) / v.width.val ≤ B := by
      rw [Fintype.card_fin]
      norm_num [B, v, view]
    have h := fresh_bound (s := four) (n := n) v x a w (by norm_num [B] : 6 ≤ B) width pin
    rw [card_F] at h
    have hq : 0 < 3 * B * (B - 1) := by norm_num [B]
    apply le_of_mul_le_mul_left _ hq
    rw [mul_one,mul_left_comm]
    apply le_trans _ (fresh_budget n hn)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) size 3)
      (by unfold q; positivity))
  · intro p e
    have h := close_bound v x a p e w B
    rw [card_F, show (2:ℝ)^four.workBits = 512 by norm_num [four]] at h
    apply h.trans
    rw [div_right_comm, add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply add_le_add_left
    apply (div_le_one (by norm_num : (0:ℝ) < 512)).mpr
    apply le_trans _ (raw_budget n hn)
    apply add_le_add_right
    split
    · exact le_rfl
    · exact div_le_div_of_nonneg_right size (by positivity)

/-- One fresh probe can pay the expected excess above 1/q for *all*
    reply–nonce keys. Any subset costs at most this much, even if chosen
    after seeing the probe. Each close is averaged before taking its excess. -/
theorem probe_bound (encode : Column →ₗ[F] (Position → F)) (word : Position → Option (Cube 4 F))
    (cap : ∀ n, ∀ p : Path F 4 n, ((view encode word).candidates p).card ≤ 2^414)
    {n : ℕ} (x : State F four (n+1)) (a : Packet F four)
    (ok : ¬Bad (view encode word) (fun i => (x.pins i).point)) :
    (𝔼 p, ∑ k : Reply F four n × Nonce four,
      max 0 ((q : ℝ) * (𝔼 c, increase (view encode word) x a p k.1 c) - 1)) ≤ 1 := by
  obtain ⟨w⟩ : Nonempty (Weights F n (four.fresh n)) := by
    cases n <;> simp only [Weights] <;> infer_instance
  obtain ⟨fresh,close⟩ := local_bounds encode word cap x a ok w
  rw [mul_expect] at fresh
  apply le_trans _ fresh
  refine expect_le_expect fun p _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun e _ => ?_
  let E := excess B (gain (view encode word) x a p e w)
  have pos : 0 ≤ E := le_max_left _ _
  have le := (le_div_iff₀' (show (0:ℝ) < q by unfold q; positivity)).mp (close p e)
  have step : max 0 ((q : ℝ) * (𝔼 c, increase (view encode word) x a p e c) - 1) ≤ E / 512 :=
    max_le (by positivity) (sub_le_iff_le_add'.mpr le)
  apply (sum_le_sum (s := (univ : Finset (Nonce four))) fun _ _ => step).trans
  rw [sum_const, card_univ, show Fintype.card (Nonce four) = 65536 by
    rw [Fintype.card_fin]; rfl, nsmul_eq_mul]
  change (65536 : ℕ) * (E / 512) ≤ 128 * E
  norm_num
  exact le_of_eq (by ring)

end DriftLab.Folding.Four
