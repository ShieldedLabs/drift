module

public import examples.Folding

@[expose] public section
/-! Optional consumer for a single stage. The caller supplies the position draw and
    access to a fixed partial word. No authentication mechanism is assumed here. -/
noncomputable section
namespace DriftLab.Folding
open Binary
open scoped Classical

variable {F I Q : Type} [Field F] [Fintype I] {s : Shape} {O : Q → Type}
    (v : View F I s.m s.depth) (decode : (I → Option F) → Option (Cube s.m F))

/-- A single-column decoder contract. Require success on every puncturing S,
    with correct positions G and at most |S| - |G| errors. -/
def Corrects (d : ℕ) :=
  ∀ (t : Cube s.m F) (w : I → Option F) (S G : Finset I), G ⊆ S →
    (∀ i ∈ S, (w i).isSome) → (∀ i ∈ G, w i = some (v.encode t i)) →
    d + 2 * (S.card - G.card) ≤ S.card →
    decode (fun i => if i ∈ S then w i else none) = some t

/-- One scan of all available positions, then validate the proposed entry table. -/
def recover (x : State F s 0) (h : Table F s.m 0) : Option (Table F s.m s.depth) := do
  let t ← v.recover decode x.path h
  if x.pinned v t ∧ x.path.apply t = h then some t else none

variable [Fintype F] {j : ℕ}
    (positions : State F s 0 → Table F s.m 0 → Algo O (Fin j ↪ I))

/-- Fix the exit column before the sample. Check every equation against that one column. -/
def disclose : Reduction (O := O) (boundary (s := s) v 0) (.output id) (Table F s.m 0) where
  reduce x h := (positions x h).bind fun sample =>
    .done (x.exact h ∧ ∀ i, v.matchesAt x.path h (sample i))
  prove _ h := .done (h,())
  extract _ x h _ := recover v decode x h

def protocol [DecidableEq Q] (draw : Draws F s O) :=
  (stage v draw).compose (disclose v decode positions)

end DriftLab.Folding
