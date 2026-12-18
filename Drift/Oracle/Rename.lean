module

public import Drift.Oracle.Join
public import Mathlib.Logic.Equiv.List
public import Drift.Core.Preservation

/-! Transport a reduction across a bijective renaming of a complete oracle.
The adversary can ask about any component in any order. Renaming preserves
the history entry for entry, including prequeries and abandoned attempts. -/
@[expose] public section
noncomputable section
namespace Drift
open scoped Classical BigOperators

structure Rename {Q R : Type} (O : Q → Type) (P : R → Type) where
  key : Q ≃ R
  answer : ∀ i, O i ≃ P (key i)

namespace Rename
variable {Q R S X : Type} {O : Q → Type} {P : R → Type} {U : S → Type}
    (e : Rename O P)

def trans (f : Rename P U) : Rename O U :=
  ⟨e.key.trans f.key,fun i => (e.answer i).trans (f.answer _)⟩

def entry : Entry O ≃ Entry P :=
  Equiv.ofBijective (fun z => ⟨e.key z.input,e.answer z.input z.output⟩) (by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      have same : i = j := e.key.injective (congrArg Entry.input h)
      subst j
      have ab : e.answer i a = e.answer i b := eq_of_heq (Entry.mk.inj h).2
      rw [(e.answer i).injective ab]
    · rintro ⟨k,b⟩
      obtain ⟨i,rfl⟩ := e.key.surjective k
      exact ⟨⟨i,(e.answer i).symm b⟩,by simp⟩)

def log : Log O ≃ Log P := Equiv.listEquivOfEquiv e.entry

def algo : Algo O X → Algo P X
  | .done x => .done x
  | .query i next => .query (e.key i) fun b => algo (next ((e.answer i).symm b))

variable [DecidableEq Q] [DecidableEq R]

abbrev boundary (A : Boundary O) : Boundary P :=
  ⟨A.Public,A.Private,A.Witness,fun l => A.potential (e.log.symm l)⟩

variable {A B : Boundary O} {M : Type} (r : Reduction A B M)

def move : Reduction (e.boundary A) (e.boundary B) M where
  reduce x m := e.algo (r.reduce x m)
  prove x t := e.algo (r.prove x t)
  extract l := r.extract (e.log.symm l)

end Rename

namespace Rename
variable {Q R S : Type} (O : Q → Type) (P : R → Type) (U : S → Type)

/-- Move a component past the first family without touching the rest. -/
def swap : Rename (Join O (Join P U)) (Join P (Join O U)) where
  key :=
    { toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)
      invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)
      left_inv := by rintro (i | i | i) <;> rfl
      right_inv := by rintro (i | i | i) <;> rfl }
  answer := by rintro (i | i | i) <;> exact Equiv.refl _

def right (e : Rename P U) : Rename (Join O P) (Join O U) where
  key := Equiv.sumCongr (Equiv.refl _) e.key
  answer := by
    rintro (i | i)
    · exact Equiv.refl _
    · exact e.answer i

end Rename

end Drift
