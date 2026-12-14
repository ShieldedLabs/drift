module

public import library.Coding.Sampling
public import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace DriftLab.Coding
open Finset
open scoped Classical
variable {J F : Type} [Fintype J] [DecidableEq J] [Field F] [Fintype F]

/-- Translating a nonzero coordinate injects (passing weights × F) into all weights. -/
theorem affine_bound (e : J → F) (b : F) (i : J) (ne : e i ≠ 0) :
    #{w : J → F | ∑ j, w j * e j = b} * Fintype.card F ≤ Fintype.card (J → F) := by
  let φ := fun z : {w : J → F // ∑ j, w j * e j = b} × F =>
    z.1.val + Pi.single i z.2
  suffices Function.Injective φ by
    simpa [Fintype.card_prod, Fintype.card_subtype] using Fintype.card_le_of_injective φ this
  rintro ⟨⟨w,hw⟩,u⟩ ⟨⟨w',hw'⟩,u'⟩ same
  have dot (y : J → F) (hy : ∑ j, y j * e j = b) (d : F) :
      ∑ j, (y + (Pi.single i d : J → F)) j * e j = b + d * e i := by
    simp [Pi.single_apply, add_mul, sum_add_distrib, ite_mul, hy]
  change w + (Pi.single i u : J → F) = w' + (Pi.single i u' : J → F) at same
  have eq := dot w hw u
  rw [same, dot w' hw'] at eq
  have d := mul_right_cancel₀ ne (add_left_cancel eq)
  subst u'
  simp [add_right_cancel same]

end DriftLab.Coding
