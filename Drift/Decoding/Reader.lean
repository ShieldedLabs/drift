module
public import Drift.Decoding.Rational
public import Drift.Folding.Disclosure

/-! Decode any code whose scaled symbols are evaluations of a
low-degree polynomial with a known left inverse. Missing positions
are excluded before interpolation, even when a zero symbol is valid. -/
@[expose] public section
noncomputable section
namespace Drift.Coding.Decode
open Polynomial Drift.Binary Drift.Folding Finset
open scoped Classical

variable {F I : Type} [Field F] [Fintype I] {m : ℕ}

abbrev Reader (F I : Type) (m : ℕ) := Finset I → (I → F) → Cube m F

/-- The position set is shared by every lane. Values outside it can be
arbitrary. G records a guarantee for the proof, never an input to read. -/
def Correct (encode : Cube m F →ₗ[F] (I → F)) (read : Reader F I m) (d : ℕ) : Prop :=
  ∀ t (w : I → F) (S G : Finset I), G ⊆ S → (∀ i ∈ G, w i = encode t i) →
    d + 2 * (S.card - G.card) ≤ S.card → read S w = t

variable {d : ℕ}

section Ordered
variable [LinearOrder I]

/-- Outside the correction radius the result is unspecified. -/
def column (points weight : I → F) (k : ℕ) (restore : F[X] → Cube m F) : Reader F I m :=
  fun S =>
    let recover := prepare points S k
    fun w => restore (recover fun i => weight i * w i)

variable {enc : Cube m F →ₗ[F] (I → F)}

theorem column_correct {points weight : I → F} {k : ℕ} {restore : F[X] → Cube m F}
    (inj : Function.Injective points) (size : k ≤ d)
    (rep : ∀ t, ∃ p : F[X], p.natDegree < k ∧ restore p = t ∧
      ∀ i, weight i * enc t i = p.eval (points i)) :
    Correct enc (column points weight k restore) d := by
  intro t w S G sub agree dist
  obtain ⟨p,deg,inv,law⟩ := rep t
  refine (congrArg restore (prepare_eq inj sub deg ?_ (by omega))).trans inv
  intro i hi
  rw [agree i hi,law]

end Ordered

section Shared
variable {s : Shape} (v : View F I s.m s.depth) (read : Reader F I s.m)

def single (w : I → Option F) :=
  some (read (univ.filter fun i => (w i).isSome) fun i => (w i).getD 0)

theorem disclosure (ok : Correct v.encode read d) :
    Corrects (s := s) v (single read) d := by
  intro t w S G sub present agree dist
  have eq : univ.filter (fun i => (if i ∈ S then w i else none).isSome) = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi,present]
  unfold single
  rw [eq]
  apply congrArg some
  exact ok t _ S G sub (fun i hi => by simp [sub hi,agree i hi]) dist

/-- Select support once, then prepare one decoder for all lanes.
The default symbol only occurs outside the selected set. -/
def batch (p : Path F s.depth 0) (h : Table F s.m 0) :=
  let keep := v.support p h
  let solve := read keep
  fun j => solve fun i => (if i ∈ keep then (v.word i).map (fun x => x j) else none).getD 0

theorem batch_eq (p : Path F s.depth 0) (h : Table F s.m 0) :
    v.recover (single read) p h = some (batch (s := s) v read p h) := by
  have eq (j : Bits s.depth) : univ.filter (fun i =>
      (if i ∈ v.support p h then (v.word i).map (fun x => x j) else none).isSome) =
      v.support p h := by
    ext i
    by_cases hi : i ∈ v.support p h
    · have present := (mem_filter.mp hi).2
      unfold View.matchesAt at present
      cases avail : v.word i with
      | none => simp [avail] at present
      | some x => simp [hi,avail]
    · simp [hi]
  simp only [View.recover,single,eq,batch,Option.isSome_some,implies_true,
    ↓reduceDIte,Option.get_some]

end Shared
end Drift.Coding.Decode
