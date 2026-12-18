module

public import Drift.Data.BitPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Drift.Data.BitPath

theorem toNat_lt : {d : ℕ} → (p : BitPath d) → p.toNat < 2 ^ d
  | 0, .nil => by simp [toNat]
  | d + 1, .cons b rest => by
      have hr := rest.toNat_lt
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      cases b <;> simp only [toNat, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem toNat_ofNat : (d : ℕ) → (idx : ℕ) → idx < 2 ^ d → (ofNat d idx).toNat = idx
  | 0, idx, hlt => by
      have : idx = 0 := by simpa using hlt
      subst this; rfl
  | d + 1, idx, hlt => by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      have hmod_top : idx % 2 ^ (d + 1) = idx := Nat.mod_eq_of_lt hlt
      have hmod_lt : idx % 2 ^ d < 2 ^ d := Nat.mod_lt _ (by positivity)
      simp only [ofNat, toNat, hmod_top, toNat_ofNat d (idx % 2 ^ d) hmod_lt]
      by_cases hge : 2 ^ d ≤ idx
      · simp only [decide_eq_true hge, ↓reduceIte]
        have hlt2 : idx - 2 ^ d < 2 ^ d := by omega
        have hmod2 : idx % 2 ^ d = idx - 2 ^ d := by
          have h1 : idx = (idx - 2 ^ d) + 2 ^ d := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        omega
      · have hlt' : idx < 2 ^ d := by omega
        simp [decide_eq_false hge, Nat.mod_eq_of_lt hlt']

theorem ofNat_toNat : {d : ℕ} → (p : BitPath d) → ofNat d p.toNat = p
  | 0, .nil => rfl
  | d + 1, .cons b rest => by
      have hr := rest.toNat_lt
      have hlt : (BitPath.cons b rest).toNat < 2 ^ (d + 1) := (BitPath.cons b rest).toNat_lt
      simp only [ofNat, Nat.mod_eq_of_lt hlt]
      cases b
      · simp only [toNat, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hnot : ¬ (2 ^ d ≤ rest.toNat) := by omega
        simp [decide_eq_false hnot, Nat.mod_eq_of_lt hr, ofNat_toNat rest]
      · simp only [toNat, ↓reduceIte]
        have hge : 2 ^ d ≤ 2 ^ d + rest.toNat := Nat.le_add_right _ _
        have hmod : (2 ^ d + rest.toNat) % 2 ^ d = rest.toNat := by
          rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        simp [hmod, ofNat_toNat rest]

end Drift.Data.BitPath
