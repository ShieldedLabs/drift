module

public import examples.Proofs.EvalCheck
import Mathlib.Algebra.Order.BigOperators.Expect

/-! One parent, two proofs, and unrestricted queries to both sites and an
    unrelated Boolean oracle. Here the full prefix identifies the round. -/
@[expose] public section
noncomputable section
namespace DriftLab.EvalCheck.Composition
open Interpolation
open scoped Classical BigOperators

variable {F : Type} [Field F] {d : ℕ}

inductive Site where | left | right

abbrev History (F : Type) [Field F] (d : ℕ) := Transcript (State F d) (DivRem F) F

def read (s : History F d) := s.read id State.next

inductive Query (F : Type) [Field F] (d : ℕ) where
  | flag (n : ℕ)
  | eval (site : Site) (s : History F d) (m : DivRem F)

abbrev Answer (F : Type) [Field F] (d : ℕ) : Query F d → Type
  | .flag _ => Bool
  | .eval .. => F

instance [Fintype F] (q : Query F d) : Fintype (Answer F d q) := by cases q <;> infer_instance
instance (q : Query F d) : Nonempty (Answer F d q) := by cases q <;> infer_instance

def point (site : Site) (s : History F d) (m : DivRem F) : Algo (Answer F d) (History F d × F) :=
  .query (.eval site s m) fun c => .done (.next s m c,c)

variable (site : Site) (n : ℕ)

/-- Both proofs start at the same statement. The second can reuse the first site. -/
def trial (x : State F d) (m k : Messages (DivRem F) n) :=
  ((evalCheck (point .left) n).reduce (.start x,x) m).bind fun y =>
  ((evalCheck (point site) n).reduce (.start x,x) k).bind fun z => .done (y.2,z.2)

def ok : Entry (Answer F d) → Prop
  | ⟨.flag _,_⟩ => True
  | ⟨.eval i s m,c⟩ => (i = .left ∨ i = site) → valid ((read s).next m c) → valid (read s)

theorem guard {l : Log (Answer F d)} (h : ∀ e ∈ l, ok site e)
    (i : Site) (use : i = .left ∨ i = site) (s : State F d) :
    Safe (point i) valid State.next l (.start s) s := by
  refine ⟨fun k x => read k = x, rfl, ?_⟩
  rintro u _ rfl m v c call
  simp [point, Algo.replay, Option.bind_eq_some_iff] at call
  obtain ⟨hit,rfl⟩ := call
  exact ⟨rfl, h _ (Log.mem_of_lookup hit) use⟩

variable [Fintype F]

def price : Query F d → ℝ
  | .flag _ => 0
  | .eval i _ _ =>
    if i = .left ∨ i = site then ((d - 1 : ℕ) : ℝ) / Fintype.card F else 0

/-- Both attempts may win. Every participating key contributes at most once. -/
theorem knowledge :
    KnowledgeSound (O := Answer F d) (fun x (_ : Unit) => valid x)
      (fun x (m,k) => (trial site n x m k).bind fun (y,z) => .done (valid y ∨ valid z))
      (fun _ _ _ => some ()) (Log.weightedCount (price site)) := by
  intro adv
  refine le_trans (Algo.prob_le_of_replay _ ?_) (Algo.allEntries _ (ok site) ?_)
  · rintro l ⟨x,⟨m,k⟩,yes⟩ h ⟨accept,no⟩ all
    simp [trial, Algo.replay_bind, Algo.replay, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨_,_,⟨y,z,⟨⟨_,r⟩,_,t⟩,hn⟩,ha⟩ := h
    simp at no
    rcases (hn.trans ha).mpr accept with hy | hz
    · exact no (sound _ (guard site all .left (.inl rfl) x) r hy).1
    · exact no (sound _ (guard site all site (.inr rfl) x) t hz).1
  · rintro (k | ⟨i,s,m⟩)
    · simp [ok,price]
    · by_cases h : i = .left ∨ i = site
      · simp only [price,h,ite_true]
        refine le_trans (Finset.expect_le_expect ?_) (localBound (read s) m)
        intro c _
        by_cases v : valid (read s) <;> simp [ok,h,v]
      · simp [ok,price,h]

variable (x : State F d) (m : DivRem F) (g : State F d → State F d → ℕ → ℝ)

theorem shared :
    (trial .left 1 x (m,()) (m,())).expect [] (fun l (y,z) => g y z l.length) =
    𝔼 c, g (.next x m c) (.next x m c) 1 := by
  simp [trial, evalCheck, Reduction.iterate, Reduction.compose, Reduction.id, point,
    Algo.bind, Algo.expect, Log.lookup]

theorem independent (k : DivRem F) (fresh : site ≠ .left ∨ m ≠ k) :
    (trial site 1 x (m,()) (k,())).expect [] (fun l (y,z) => g y z l.length) =
    𝔼 c, 𝔼 e, g (.next x m c) (.next x k e) 2 := by
  cases site <;> simp at fresh <;>
    simp [trial, evalCheck, Reduction.iterate, Reduction.compose, Reduction.id, point,
      Algo.bind, Algo.expect, Log.lookup, *]

end DriftLab.EvalCheck.Composition
