module

public import library.Review.Library.Binary

@[expose] public section
/-! Binary tables. The first n coordinates select a column, the last m a value in it. -/
noncomputable section
namespace DriftLab.Binary
open scoped Classical

variable {F : Type} [Field F] {m n : ℕ}

def slope (a : Evaluation F m (n+1)) (t : Table F m (n+1)) :=
  eval (suffix a) (side true t) - eval (suffix a) (side false t)

namespace Sum
variable (s : Sum F m (n+1))

/-- Honest coefficients, expanded one summand at a time. -/
def message (t : Table F m (n+1)) : Cubic F :=
  let q := side false s.quadratic
  let l := side false s.linear
  let x := side false t
  let y := side true t
  let δ := y - x
  let dq := side true s.quadratic - q
  let dl := side true s.linear - l
  ⟨(Sum.mk q l 0).value x,
   ∑ i, ∑ j, δ i j * (dl i j + q i j * δ i j + dq i j * (x i j + y i j)),
   ∑ i, ∑ j, dq i j * δ i j ^ 2⟩

end Sum
end DriftLab.Binary
