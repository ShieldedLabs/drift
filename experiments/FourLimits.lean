module

public import experiments.FourFolds

@[expose] public section
/-! Two distinctions for the outer boundary. A fixed batch can cancel a
false equation. Agreement with a fixed partial word need not be unique. -/
noncomputable section
namespace DriftLab.Folding
open Binary Finset
open scoped Classical

/-- For any fixed batch weights, a zero table and a single false evaluation
can pass the batch. This is an example about the batch, not a forgery of
a complete transcript. -/
theorem fixed_batch {K : Type} [Field K] {m n k : ℕ} (w : Fin k → K) (i : Fin k)
    (p : Fin k → Point K m n) :
    ∃ (s : Binary.Sum K m n) (a : Fin k → Evaluation K m n),
      (∀ j, (a j).point = p j) ∧ ¬(a i).holds 0 ∧ (s.batch a w).holds 0 := by
  let a := fun j => Evaluation.mk (p j) (if j = i then 1 else 0)
  refine ⟨⟨0,0,-w i⟩,a,fun _ => rfl,?_,?_⟩
  · simp [Evaluation.holds,eval,a]
  · simp [Binary.Sum.holds,Binary.Sum.value,Binary.Sum.batch,a]

namespace Four

private def pos (j : Fin 17408) : Position := ⟨j.val,by omega⟩
private def high (j : Fin 17408) : Position := ⟨17408 + j.val,by omega⟩

/-- Even for a code satisfying the list and decoding hypotheses, the fixed
word relation can admit any two chosen tables for the zero functional. -/
theorem two_valid (encode : Column →ₗ[F] (Position → F)) (t u : Table F 14 4) :
    ∃ word : Position → Option (Cube 4 F),
      (view encode word).valid ⟨0,0,0⟩ t ∧ (view encode word).valid ⟨0,0,0⟩ u := by
  let word : Position → Option (Cube 4 F) :=
    fun i => some (fun j => encode (if i.val < 17408 then t j else u j) i)
  have enough (a : Table F 14 4) (f : Fin 17408 → Position)
      (inj : Function.Injective f) (hit : ∀ j, (view encode word).matchesAt .start a (f j)) :
      (view encode word).valid ⟨0,0,0⟩ a := by
    refine ⟨by simp [Binary.Sum.holds,Binary.Sum.value],?_⟩
    have sub : univ.image f ⊆ (view encode word).support .start a := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _,hit j⟩
    have size := card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at size
    exact size
  refine ⟨word,enough t pos (fun _ _ eq => Fin.ext (congrArg (Fin.val (n := 65536)) eq)) ?_,
    enough u high (fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg (Fin.val (n := 65536)) eq))) ?_⟩
  · intro j
    simp [View.matchesAt,view,word,pos,Path.apply]
  · intro j
    simp [View.matchesAt,view,word,high,Path.apply]

end Four
end DriftLab.Folding
