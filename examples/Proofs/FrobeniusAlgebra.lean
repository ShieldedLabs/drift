module

public import examples.Frobenius
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace DriftLab.Frobenius
open Binary R1CS Finset
open scoped Classical

variable {H F : Type} [Field F] [Fintype F] [CharP F 2] {N k : ℕ} (B : Basis F)

private theorem trace_sum {J : Type} [Fintype J] (v : J → F) :
    trace (∑ j, v j) = ∑ j, trace (v j) := by
  simp only [trace, map_sum]
  rw [sum_comm]

theorem coordinate (w : Bits (N*128)) (u : Fin N) (i : Fin 128) :
    trace (B.dual i * pack B w u) = bit (w (finProdFinEquiv (u,i))) := by
  have scalar (a : F) (b : Bool) : trace (a * bit b) = trace a * bit b := by
    cases b <;> simp [bit,trace]
  simp only [pack,mul_sum,← mul_assoc,trace_sum,scalar,B.pairing,ite_mul,one_mul,zero_mul]
  simp

theorem unpack_pack (w : Bits (N*128)) : unpack B (pack B w) = w := by
  funext i
  obtain ⟨⟨u,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [unpack,Equiv.symm_apply_apply,coordinate]
  cases w (finProdFinEquiv (u,j)) <;> simp [bit]

theorem pack_unpack (W : Words F N) : pack B (unpack B W) = W := by
  have bij : Function.Bijective (pack (N := N) B) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(show Function.LeftInverse (unpack B) (pack B) from unpack_pack B).injective,
       by simp [Bits,Words,B.size,pow_mul, Nat.mul_comm N 128]⟩
  obtain ⟨w,rfl⟩ := bij.surjective W
  rw [unpack_pack]

private theorem initial_dot (d : Functional H F (N*128)) (W : Words F N) :
    (∑ r : Fin 128, phi r.val (∑ u, (start B d).q r u * W u)) =
      ∑ u, ∑ j, d.coeff (finProdFinEquiv (u,j)) * trace (B.dual j * W u) := by
  simp only [start,sum_mul,map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [trace,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [map_mul,map_mul,RingEquiv.apply_symm_apply,map_mul]
  ring

theorem entry (d : Functional H F (N*128)) (w : Bits (N*128)) :
    twisted (start B d) (pack B w) = (∑ i, d.coeff i * bit (w i)) + d.value := by
  have c : (∑ r : Fin 128, phi r.val ((start B d).c r)) = d.value := by
    rw [sum_eq_single (0 : Fin 128)]
    · exact iterateFrobeniusEquiv_zero_apply F 2 _
    · intro j _ ne
      simp only [start, ite_eq_right (show j.val ≠ 0 from fun h => ne (Fin.ext h)),map_zero]
    · simp
  change (∑ r : Fin 128, phi r.val (slot (start B d) (pack B w) r)) = _
  simp only [slot,map_add,sum_add_distrib]
  rw [c,initial_dot]
  simp only [coordinate]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun v : Fin N × Fin 128 => d.coeff (finProdFinEquiv v) * bit (w (finProdFinEquiv v)))
    (fun i => d.coeff i * bit (w i)) (fun _ => rfl),Fintype.sum_prod_type]


private theorem positive (k : ℕ) : 0 < width k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [width]; omega

variable (x : State H F N (k+1)) (W : Words F N)

def lower := ∑ j : Fin (width k), phi j.val (slot x W (j.castAdd (width k)))

theorem split : twisted x W = lower x W + phi (width k) (upper x W) := by
  change (∑ j : Fin (width k + width k), phi j.val (slot x W j)) = _
  rw [Fin.sum_univ_add]
  unfold lower upper
  rw [map_sum]
  congr 1
  exact sum_congr rfl fun j _ => iterateFrobeniusEquiv_add_apply F 2 (width k) j.val _

private theorem slot_step (m r : F) (j : Fin (width k)) :
    phi j.val (slot (advance x m r) W j) =
      phi j.val (slot x W (j.castAdd (width k))) +
      r * phi j.val (slot x W (Fin.natAdd (width k) j)) +
      phi j.val (if j.val = 0 then r*m else 0) +
      phi j.val (if j.val+1 = width k then m^2 else 0) := by
  simp only [slot,advance,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  simp only [map_add,map_mul,RingEquiv.apply_symm_apply]
  ring

private theorem first_correction (m r : F) :
    (∑ j : Fin (width k), phi j.val (if j.val = 0 then r*m else 0)) = r*m := by
  rw [sum_eq_single (⟨0,positive k⟩ : Fin (width k))]
  · exact iterateFrobeniusEquiv_zero_apply F 2 _
  · intro j _ ne
    rw [ite_eq_right (show j.val ≠ 0 from fun h => ne (Fin.ext h)),map_zero]
  · simp

private theorem last_correction (m : F) :
    (∑ j : Fin (width k), phi j.val (if j.val+1 = width k then m^2 else 0)) =
      phi (width k) m := by
  have pos := positive k
  let last : Fin (width k) := ⟨width k - 1,by omega⟩
  have e : last.val + 1 = width k := by simp [last,Nat.sub_add_cancel pos]
  rw [sum_eq_single last]
  · rw [ite_eq_left e,← iterateFrobeniusEquiv_one_apply F 2 m,
      ← iterateFrobeniusEquiv_add_apply,e]
  · intro j _ ne
    rw [ite_eq_right (show j.val+1 ≠ width k from fun h => ne (Fin.ext (by omega))),map_zero]
  · simp

/-- The new residual is affine in a fresh challenge after the midpoint is fixed. -/
theorem step (m r : F) : twisted (advance x m r) W =
    (lower x W + phi (width k) m) + r * (upper x W + m) := by
  simp only [twisted,slot_step,sum_add_distrib,← mul_sum,first_correction,last_correction]
  unfold lower upper
  ring

theorem finish (y : State H F N 0) (V : Words F N) :
    twisted y V = 0 ↔ ∑ u, (result y).coeff u * V u = (result y).value := by
  change (∑ j : Fin 1, phi j.val (slot y V j)) = 0 ↔ _
  rw [Fintype.sum_unique,show (default : Fin 1).val = 0 from rfl,
    iterateFrobeniusEquiv_zero_apply]
  exact CharTwo.add_eq_zero

end DriftLab.Frobenius
