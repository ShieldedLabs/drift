module

public import examples.EvalCheck
public import library.FiatShamir.Blake3

/-! Optional application of the library's block oracle to EvalCheck. -/
@[expose] public section
noncomputable section
namespace DriftLab.ChainedEvalCheck
open FiatShamir FiatShamir.Blake3 EvalCheck Interpolation
open scoped Classical

variable {F : Type} [Field F] (bits : F ≃ Word)

/-- Two coefficients from each polynomial per block. Polynomial coefficients
    beyond the degree are zero. At least one block is always present. -/
def block (m : DivRem F) (i : ℕ) : Block :=
  ((bits (m.r.coeff (2*i)), bits (m.r.coeff (2*i+1))),
   (bits (m.q.coeff (2*i)), bits (m.q.coeff (2*i+1))))

def last (m : DivRem F) := max m.r.natDegree m.q.natDegree / 2

def blocks (m : DivRem F) : List Block × Block :=
  ((List.range (last m)).map (block bits m), block bits m (last m))

/-- The adversary may choose the statement after querying the raw oracle. -/
def Security : Prop :=
  ∀ (F I : Type) [Field F] [Fintype F] (d : ℕ) (bits : F ≃ Word)
    (axes : List (Axis F d)) (seed : Digest) (wire : I ↪ List Block)
    (statement : I → Poly F d × F),
    KnowledgeSound (O := Answer)
      (fun i _ => (statement i).2 = value (statement i).1 [] axes)
      (protocol (Blake3.point bits (blocks bits)) axes statement (start bits wire seed)).verify
      (fun _ _ _ => some ())
      (Blake3.bound (((d - 1 : ℕ) : ℝ) / Fintype.card F))

end DriftLab.ChainedEvalCheck
