module

public import library.FiatShamir.Blake3
public import library.FiatShamir.Frame
import Mathlib.Data.BitVec

@[expose] public section
noncomputable section
namespace DriftLab.FiatShamir.Blake3
open scoped Classical

variable {F : Type} (bits : F ≃ Word)

theorem uniform [Fintype F] : Uniform (challenge bits) :=
  ((Uniform.equiv bits.symm).comp Uniform.fst).comp Uniform.fst

theorem stateSize : Fintype.card Digest = 2^256 := by
  have word : Fintype.card Word = 2^128 :=
    (Fintype.card_congr (BitVec.equivFin (m := 128)).toEquiv).trans (Fintype.card_fin _)
  rw [Fintype.card_prod, word, ← pow_add]

theorem hash_eq (u : Digest) (b : Input) (bs : List Input) :
    ((Chain.absorb (E := Digest) u bs).bind fun v =>
      .query (v,b) fun a => .done (a.1, challenge bits a)) = hash bits u b bs := by
  induction bs generalizing u with
  | nil => rfl
  | cons a as ih => simp only [Chain.absorb, Algo.bind, hash, ih]

variable {M I : Type} (blocks : M ↪ List Block × Block) (wire : I ↪ List Block)

theorem pack_injective : Function.Injective (pack blocks) := by
  intro x y h
  apply blocks.injective
  have inj : Function.Injective (fun b : Block => ((b,0,64,16) : Input)) :=
    fun _ _ e => (Prod.mk.inj e).1
  exact Prod.ext (List.map_injective_iff.mpr inj (Prod.mk.inj h).1)
    (Prod.mk.inj (Prod.mk.inj h).2).1

def frame : Chain.Frame M Input where
  encode := ⟨pack blocks, pack_injective blocks⟩
  final b := b.2.2.2 == 24
  more m b h := by
    change b ∈ (pack blocks m).1 at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rfl
  last _ := rfl

def packet : I ⊕ M → List Input × Input
  | .inl i => ((wire i).map header, (((0,0),(0,0)),1,0,24))
  | .inr m => pack blocks m

def withStatement : Chain.Frame (I ⊕ M) Input where
  encode := ⟨packet blocks wire, by
    rintro (i | m) (j | k) eq
    · have h := (Prod.mk.inj eq).1
      have inj : Function.Injective header := fun _ _ e => (Prod.mk.inj e).1
      exact congrArg Sum.inl (wire.injective (List.map_injective_iff.mpr inj h))
    · exact absurd (congrArg (fun z => z.2.2.1) eq) (by change (1 : BitVec 64) ≠ 0; decide)
    · exact absurd (congrArg (fun z => z.2.2.1) eq) (by change (0 : BitVec 64) ≠ 1; decide)
    · exact congrArg Sum.inr (pack_injective blocks eq)⟩
  final b := b.2.2.2 == 24
  more := by
    rintro (i | m) b h
    · change b ∈ (wire i).map header at h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      rfl
    · exact (frame blocks).more m b h
  last := by rintro (i | m) <;> rfl

theorem cost_eq (l : Log Answer) (r : ℝ) :
    Log.weightedCount (fun (_,_,counter,_,flags) =>
      if flags == 24 then if counter == 0 then r else 0 else 0) l =
      (l.filter fun e =>
        let (_,_,counter,_,flags) := e.input
        flags == 24 && counter == 0).length * r := by
  induction l with
  | nil => simp [Log.weightedCount]
  | cons e l ih =>
    unfold Log.weightedCount at *
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases e.input.2.2.2.2 == 24 <;> cases e.input.2.2.1 == 0 <;> simp [add_mul, add_comm]

theorem calls (u : Digest) (m : I ⊕ M) :
    Chain.call (withStatement blocks wire) (challenge bits) u m =
    hash bits u (packet blocks wire m).2 (packet blocks wire m).1 :=
  hash_eq bits _ _ _

end DriftLab.FiatShamir.Blake3
