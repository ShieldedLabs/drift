module
public import Drift.Oracle.Join
public import Mathlib.Logic.Equiv.List
public import Drift.Core.Proofs.Preservation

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

theorem onto (p : Algo P X) : ∃ a, e.algo a = p := by
  induction p with
  | done x => exact ⟨.done x,rfl⟩
  | query k next ih =>
    obtain ⟨i,rfl⟩ := e.key.surjective k
    choose f hf using ih
    refine ⟨.query i (fun a => f (e.answer i a)),?_⟩
    simp only [algo,Equiv.apply_symm_apply,hf]

theorem bind {Y : Type} (p : Algo O X) (f : X → Algo O Y) :
    e.algo (p.bind f) = (e.algo p).bind fun x => e.algo (f x) := by
  induction p with
  | done => rfl
  | query i next ih => simp only [Algo.bind,algo,ih]

variable [DecidableEq Q] [DecidableEq R]

theorem lookup (l : Log O) (i : Q) :
    (e.log l).lookup (e.key i) = (l.lookup i).map (e.answer i) := by
  change Log.lookup (l.map e.entry) (e.key i) = _
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨j,b⟩ := z
    change Log.lookup (⟨e.key j,e.answer j b⟩ :: l.map e.entry) _ = _
    by_cases h : j = i
    · subst j
      simp [Log.lookup]
    · have ne := e.key.injective.ne h
      simpa [Log.lookup,h,ne] using ih

theorem replay (p : Algo O X) (l : Log O) :
    (e.algo p).replay (e.log l) = p.replay l := by
  induction p with
  | done => rfl
  | query i next ih =>
    simp only [algo,Algo.replay,e.lookup]
    cases l.lookup i <;> simp [ih]

abbrev boundary (A : Boundary O) : Boundary P :=
  ⟨A.Public,A.Private,A.Witness,fun l => A.potential (e.log.symm l)⟩

variable {A B : Boundary O} {M : Type} (r : Reduction A B M)

def move : Reduction (e.boundary A) (e.boundary B) M where
  reduce x m := e.algo (r.reduce x m)
  prove x t := e.algo (r.prove x t)
  extract l := r.extract (e.log.symm l)

theorem preserves {H G} (ok : Preserves r H G) : Preserves (e.move r) H G := by
  intro l x h m u valid run
  obtain ⟨l,rfl⟩ := e.log.surjective l
  unfold move at run ⊢
  simp only [replay] at run ⊢
  exact ok l x h m u valid run

variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
    [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]

theorem expect (p : Algo O X) (l : Log O) (f : Log P → X → ℝ) :
    (e.algo p).expect (e.log l) f = p.expect l (fun t => f (e.log t)) := by
  induction p generalizing l with
  | done => rfl
  | query i next ih =>
    simp only [algo,Algo.expect,e.lookup]
    cases l.lookup i with
    | some a => simp [ih]
    | none =>
      symm
      apply Fintype.expect_equiv (e.answer i)
      intro a
      rw [Equiv.symm_apply_apply,← ih]
      have eq : e.log (l ++ [⟨i,a⟩]) = e.log l ++ [⟨e.key i,e.answer i a⟩] := by
        simp only [log,Equiv.listEquivOfEquiv,Equiv.coe_fn_mk,List.map_append,List.map_cons,List.map_nil]
        rfl
      rw [eq]

theorem sound {fee : Q → ℝ} {rate : R → ℝ}
    (ok : Sound r (Log.weightedCount fee)) (prices : ∀ i, rate (e.key i) = fee i) :
    Sound (e.move r) (Log.weightedCount rate) := by
  intro adv choose
  obtain ⟨a,rfl⟩ := e.onto adv
  have run : (e.move r).run (e.algo a) = e.algo (r.run a) := by
    simp only [Reduction.run,move,e.bind,algo]
  have cost (l : Log O) : Log.weightedCount rate (e.log l) = Log.weightedCount fee l := by
    unfold Log.weightedCount
    change ((l.map e.entry).map _).sum = _
    rw [List.map_map]
    change (l.map (fun z => rate (e.key z.input))).sum = _
    simp only [prices]
  have avg (f : Log P → _ → ℝ) := e.expect (r.run a) [] f
  simp only [show e.log [] = [] from rfl] at avg
  unfold Reduction.drift
  rw [run]
  erw [avg,avg]
  simp only [boundary,move,Equiv.symm_apply_apply,cost]
  exact ok a (fun l => choose (e.log l))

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
