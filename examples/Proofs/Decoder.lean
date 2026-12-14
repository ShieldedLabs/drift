module

public import examples.Disclosure

@[expose] public section
noncomputable section
namespace DriftLab.Folding
open Binary Finset
open scoped Classical

variable {F I : Type} [Field F] [Fintype I] {s : Shape} {d : ℕ}
  (v : View F I s.m s.depth)

/-- The determination hypothesis already implies existence of a mathematical
decoder. This result makes no claim about running time. The folding theorem accepts
any supplied decoder meeting this contract. -/
theorem exists_decoder
    (determine : ∀ S : Finset I, d ≤ S.card → ∀ x y,
      (∀ i ∈ S, v.encode x i = v.encode y i) → x = y) :
    ∃ decode, Corrects v decode d := by
  let support := fun w : I → Option F => univ.filter fun i => (w i).isSome
  let fits := fun w t => ∃ G ⊆ support w, (∀ i ∈ G, w i = some (v.encode t i)) ∧
    d + 2 * ((support w).card - G.card) ≤ (support w).card
  have unique (w x y) (hx : fits w x) (hy : fits w y) : x = y := by
    obtain ⟨A,ha,ax,na⟩ := hx
    obtain ⟨B,hb,by',nb⟩ := hy
    have small := card_le_card (union_subset ha hb)
    have card := card_union_add_card_inter A B
    apply determine (A ∩ B) (by omega)
    intro i hi
    obtain ⟨ia,ib⟩ := mem_inter.mp hi
    exact Option.some.inj ((ax i ia).symm.trans (by' i ib))
  refine ⟨fun w => if h : ∃ t, fits w t then some h.choose else none,?_⟩
  intro t w S G sub pres correct dist
  let y := fun i => if i ∈ S then w i else none
  have eq : support y = S := by
    ext i
    by_cases hi : i ∈ S
    · simp [support,y,hi,pres i hi]
    · simp [support,y,hi]
  have ok : fits y t := by
    unfold fits
    rw [eq]
    exact ⟨G,sub,fun i hi => (ite_eq_left (sub hi)).trans (correct i hi),dist⟩
  have ex : ∃ t, fits y t := ⟨t,ok⟩
  change (if h : ∃ t, fits y t then some h.choose else none) = some t
  rw [dite_eq_left ex,unique y _ _ ex.choose_spec ok]

end DriftLab.Folding
