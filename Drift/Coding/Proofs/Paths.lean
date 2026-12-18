module

public import Drift.Binary.Agreement
public import Drift.Coding.Proofs.Probes
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Prod

@[expose] public section
/-! A path consumes one coordinate per scalar. Its suffix is uniform for every
    fixed path, even though different paths use the same entry points. -/
noncomputable section
namespace Drift.Binary.Path
open Coding Finset
open scoped Classical BigOperators
variable {F : Type} {b m n : ℕ}

theorem remaining (p : Path F b n) : n ≤ b := by
  induction p with
  | start => exact le_rfl
  | push _ _ ih => omega

private theorem first (p : Path F b n) (e : n = b) : HEq p (start (F := F) (b := b)) := by
  cases p with
  | start => rfl
  | push p _ => have := p.remaining; omega

private theorem last (p : Path F b n) (h : n < b) : ∃ q r, p = push q r := by
  cases p with
  | start => omega
  | push q r => exact ⟨q,r,rfl⟩

variable [Fintype F]

theorem enumerate (p : Path F b n) :
    ∃ S : Finset (Path F b n), (∀ q, q ∈ S) ∧ S.card ≤ Fintype.card F ^ (b-n) := by
  induction p with
  | start =>
    refine ⟨{start}, fun q => mem_singleton.mpr (eq_of_heq (q.first rfl)), by simp⟩
  | @push n p r ih =>
    obtain ⟨S,all,le⟩ := ih
    have h := p.remaining
    refine ⟨(S ×ˢ univ).image (fun z => z.1.push z.2),?_,card_image_le.trans ?_⟩
    · intro q
      obtain ⟨q,u,rfl⟩ := q.last (by omega)
      exact mem_image.mpr ⟨(q,u), mem_product.mpr ⟨all q,mem_univ _⟩,rfl⟩
    · rw [card_product, card_univ, show b-n = b-(n+1)+1 by omega, pow_succ]
      exact Nat.mul_le_mul_right _ le

instance : Fintype (Path F b n) := by
  by_cases h : Nonempty (Path F b n)
  · exact ⟨(enumerate h.some).choose, (enumerate h.some).choose_spec.1⟩
  · exact ⟨∅, fun q => (h ⟨q⟩).elim⟩

theorem card_paths : Fintype.card (Path F b n) ≤ Fintype.card F ^ (b-n) := by
  by_cases h : Nonempty (Path F b n)
  · obtain ⟨S,all,le⟩ := enumerate h.some
    rw [← card_univ]
    exact (card_le_card (show univ ⊆ S from fun q _ => all q)).trans le
  · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)]
    exact Nat.zero_le _

theorem uniform [Nonempty F] (p : Path F b n) (P : Point F m n → Prop) :
    chance (fun z => P (p.project z)) = chance P := by
  induction p with
  | start => rfl
  | @push n p r ih =>
    let Q := fun z : Point F m (n+1) => P (Fin.tail z.1,z.2)
    let e : F × Point F m n ≃ Point F m (n+1) :=
      (Equiv.prodAssoc _ _ _).symm.trans
        ((Fin.consEquiv fun _ => F).prodCongr (Equiv.refl _))
    refine (ih Q).trans ?_
    have eq : chance Q = chance (fun z : F × Point F m n => P z.2) := by
      symm
      apply Fintype.expect_equiv e
      intro z
      simp [Q, e]
    rw [eq, chance_prod]
    unfold chance
    exact expect_congr rfl fun z _ =>
      expect_const (univ_nonempty (α := F)) (if P z then (1 : ℝ) else 0)

theorem probe_collision [Field F] (p : Path F b n) (k : ℕ)
    (x y : Table F m n) (ne : x ≠ y) :
    chance (fun z : Fin k → Point F m b =>
      probe (p.project ∘ z) x = probe (p.project ∘ z) y) ≤
      (((n : ℝ) + m) / Fintype.card F)^k := by
  have eq (z : Fin k → Point F m b) :
      probe (p.project ∘ z) x = probe (p.project ∘ z) y ↔
      ∀ i, eval (p.project (z i)) (x-y) = 0 := by
    rw [← sub_eq_zero, ← map_sub]
    exact funext_iff
  simp_rw [eq]
  rw [independent (fun z => eval (p.project z) (x-y) = 0), uniform p (fun z => eval z (x-y) = 0)]
  exact pow_le_pow_left₀ (by unfold chance; exact expect_nonneg fun _ _ => by split <;> simp)
    (eval_zero _ (sub_ne_zero.mpr ne)) _

end Drift.Binary.Path
