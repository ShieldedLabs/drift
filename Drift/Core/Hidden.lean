import Drift.Core.Sim

/-!
# Replacing private oracle calls by independent samples

`Hides B K real sim` tracks the keys K used by one part of a computation.
B contains all private keys in the whole experiment. On both sides we
return the same answer and agree on the public oracle. The real log can
also contain calls at K. The simulator never needs to know B or K.
-/

namespace Drift.Core
open Finset
open scoped Classical
noncomputable section
variable {O : Oracles} {α β : Type} {B K L : Finset (Oracles.Key O)}

/-- E reserves fresh keys for the rest of the computation. -/
def Hides (B K : Finset (Oracles.Key O)) (p q : SimAlgo O α) : Prop :=
  ∀ E ⊆ B, Disjoint K E → ∀ l r : Log O,
    Log.AgreeOutside B l r → Disjoint B (Log.keysOf r) →
    Disjoint (K ∪ E) (Log.keysOf l) →
    ∀ f g cost : Log O → α → ℝ,
      (∀ l' r' a, Log.AgreeOutside B l' r' → Disjoint B (Log.keysOf r') →
        Disjoint E (Log.keysOf l') → |f l' a - g r' a| ≤ cost r' a) →
      |evalSimMean p l f - evalSimMean q r g| ≤ evalSimMean q r cost

namespace Hides

theorem bind {p q : SimAlgo O α} {u v : α → SimAlgo O β}
    (hp : Hides B K p q) (hu : ∀ a, Hides B L (u a) (v a))
    (sub : L ⊆ B) (sep : Disjoint K L) :
    Hides B (K ∪ L) (p >>= u) (q >>= v) := by
  intro E he hd l r ha hr hl f g c hc
  simp only [evalSimMean.bind_eq]
  rw [disjoint_union_left] at hd
  rw [union_assoc] at hl
  exact hp _ (union_subset sub he) (disjoint_union_right.mpr ⟨sep, hd.1⟩)
    l r ha hr hl _ _ _ fun l' r' a a' r0 l0 => hu a E he hd.2 l' r' a' r0 l0 f g c hc

theorem pure (a : α) : Hides B ∅ (Pure.pure a) (Pure.pure a) := by
  intro E _ _ l r ha hr hl f g c hc
  exact hc l r a ha hr (by simpa using hl)

private theorem fresh {i : O.Idx} {x : O.In i} {l : Log O} (y : O.Out i)
    (hx : (⟨i, x⟩ : Oracles.Key O) ∉ B) (hl : Disjoint B (Log.keysOf l)) :
    Disjoint B (Log.keysOf (Log.snoc l i x y)) := by
  rw [Log.keysOf_snoc, disjoint_insert_right]
  exact ⟨hx, hl⟩

theorem query {i : O.Idx} {x : O.In i} (hx : (⟨i, x⟩ : Oracles.Key O) ∉ B) :
    Hides B ∅ (SimAlgo.query i x Pure.pure) (SimAlgo.query i x Pure.pure) := by
  intro E he _ l r ha hr hl f g c hc
  rw [empty_union] at hl
  simp only [evalSimMean, ha i x hx]
  cases h : Log.lookup r i x with
  | some y => exact hc l r y ha hr hl
  | none =>
    rw [← Draw.mean_sub]
    exact (Draw.abs_mean_le _ _).trans (Draw.mean_mono _ fun y _ =>
      hc _ _ y (Log.agreeOutside_snoc ha hx h y) (fresh y hx hr)
        (fresh y (mt (@he _) hx) hl))

theorem publicStep {p : SimAlgo O α} {I : O.Idx → Prop}
    (h : p.OnlyIdx I) (safe : ∀ k ∈ B, ¬ I k.1) : Hides B ∅ p p := by
  induction p with
  | pure a => exact .pure a
  | query i x k ih =>
    have hx : (⟨i, x⟩ : Oracles.Key O) ∉ B := fun m => safe _ m h.1
    have hh := (query hx).bind (u := k) (v := k) (fun y => ih y (h.2 y))
      (empty_subset _) (disjoint_empty_right _)
    rw [empty_union] at hh
    exact hh
  | sample d k ih =>
    intro E he hd l r ha hr hl f g c hc
    simp only [evalSimMean]
    rw [← d.mean_sub]
    exact (d.abs_mean_le _).trans (d.mean_mono fun y _ =>
      ih y (h y) E he hd l r ha hr hl f g c hc)
  | program i x y k ih =>
    have hx : (⟨i, x⟩ : Oracles.Key O) ∉ B := fun m => safe _ m h.1
    intro E he hd l r ha hr hl f g c hc
    simp only [evalSimMean, ha i x hx]
    cases hq : Log.lookup r i x with
    | some z => exact ih h.2 E he hd l r ha hr hl f g c hc
    | none =>
      rw [empty_union] at hl
      exact ih h.2 E he hd _ _ (Log.agreeOutside_snoc ha hx hq y) (fresh y hx hr)
        (by rw [empty_union]; exact fresh y (mt (@he _) hx) hl) f g c hc

/-- The one step where the two programs differ. -/
theorem secret {i : O.Idx} {x : O.In i} (hx : (⟨i, x⟩ : Oracles.Key O) ∈ B)
    (out : O.Out i → α) (d : Draw α)
    (law : ∀ f, (O.dist i x).mean (fun y => f (out y)) = d.mean f) :
    Hides B {⟨i, x⟩} (SimAlgo.query i x fun y => Pure.pure (out y))
      (SimAlgo.sample d Pure.pure) := by
  intro E _ hd l r ha hr hl f g c hc
  rw [disjoint_union_left, disjoint_singleton_left] at hl
  rw [disjoint_singleton_left] at hd
  have h := (Log.lookup_eq_none_iff_not_mem_keys l i x).mpr hl.1
  simp only [evalSimMean, h]
  rw [← law, ← law, ← Draw.mean_sub]
  apply (Draw.abs_mean_le _ _).trans
  refine Draw.mean_mono _ fun y _ => hc _ _ _ ?_ hr (fresh y hd hl.2)
  intro j z hz
  rw [Log.lookup_snoc_ne (show (⟨i,x⟩ : Oracles.Key O) ≠ ⟨j,z⟩ by
    intro e; exact hz (e ▸ hx))]
  exact ha j z hz

/-- Charge only guesses in the prior log or in the adaptive observer. -/
theorem observe {p q : SimAlgo O α} (h : Hides B B p q)
    (l : Log O) (D : α → SimAlgo O Bool) :
    |evalSimProb (p >>= D) l (fun _ b => b = true) -
     evalSimProb (q >>= D) l (fun _ b => b = true)| ≤
      hitCount B l + evalSimMean q l (fun r a =>
        evalSimMean (D a) r (fun t _ => hitCount B t - hitCount B r)) := by
  by_cases hd : Disjoint B (Log.keysOf l)
  · rw [evalSimProb_bind, evalSimProb_bind]
    apply le_add_of_nonneg_of_le (hitCount_nonneg _ _)
    exact h ∅ (empty_subset _) (disjoint_empty_right _) l l (fun _ _ _ => rfl) hd
      (by simpa) _ _ _ fun _ _ a ha hr _ => evalSimProb_sub_le_hitCount (D a) B ha hr (· = true)
  · apply (abs_evalSimProb_sub_le_one _ _ _ _ _ _).trans
    apply le_add_of_le_of_nonneg (by simpa [hd] using not_disjoint_le_hitCount B l)
    rw [← evalSimMean.const q l 0]
    apply evalSimMean.mono
    intro r a
    rw [← evalSimMean.const (D a) r 0]
    apply evalSimMean.mono_suffix
    intro s _
    rw [hitCount_append]
    simpa using hitCount_nonneg B s

/-- Average over the private randomness. No union bound over hidden calls is
needed if the query itself identifies a unique position. -/
theorem average {Ω : Type} (d : Draw Ω) (keys : Ω → Finset (Oracles.Key O))
    (p : Ω → SimAlgo O α) (q : SimAlgo O α)
    (h : ∀ u ∈ d.support, Hides (keys u) (keys u) (p u) q)
    (rate : O.Idx → ℝ)
    (guess : ∀ i x, d.prob (fun u => (⟨i,x⟩ : Oracles.Key O) ∈ keys u) ≤ rate i)
    (l : Log O) (D : α → SimAlgo O Bool) :
    |d.mean (fun u => evalSimProb (p u >>= D) l (fun _ b => b = true)) -
      evalSimProb (q >>= D) l (fun _ b => b = true)| ≤
    totalWork rate l + evalSimMean q l (fun r a =>
      evalSimMean (D a) r (fun t _ => totalWork rate t - totalWork rate r)) := by
  rw [← d.mean_const (evalSimProb _ _ _), ← d.mean_sub]
  apply (d.abs_mean_le _).trans
  apply (d.mean_mono fun u hu => (h u hu).observe l D).trans
  rw [d.mean_add, draw_mean_evalSimMean_comm]
  apply add_le_add (draw_mean_hitCount_le d keys rate guess l)
  refine evalSimMean.mono _ _ fun r a => ?_
  rw [draw_mean_evalSimMean_comm]
  refine evalSimMean.mono_suffix _ _ fun s _ => ?_
  simp only [hitCount_append, add_sub_cancel_left, totalWork_sub_append]
  exact draw_mean_hitCount_le d keys rate guess s

end Hides

abbrev HidesP (B K : Finset (Oracles.Key O)) (p q : PAlgo O α) :=
  Hides B K (SimAlgo.ofPAlgo p) (SimAlgo.ofPAlgo q)

theorem HidesP.bind {p q : PAlgo O α} {u v : α → PAlgo O β}
    (hp : HidesP B K p q) (hu : ∀ a, HidesP B L (u a) (v a))
    (sub : L ⊆ B) (sep : Disjoint K L) :
    HidesP B (K ∪ L) (p >>= u) (q >>= v) := by
  unfold HidesP
  rw [SimAlgo.ofPAlgo_bind, SimAlgo.ofPAlgo_bind]
  exact Hides.bind (u := fun a => SimAlgo.ofPAlgo (u a)) (v := fun a => SimAlgo.ofPAlgo (v a)) hp hu sub sep

theorem HidesP.map {p q : PAlgo O α} (hp : HidesP B K p q) (f : α → β) :
    HidesP B K (p >>= fun x => pure (f x)) (q >>= fun x => pure (f x)) := by
  rw [← union_empty K]
  exact HidesP.bind hp (fun a => Hides.pure (f a)) (empty_subset _) (disjoint_empty_right _)

end
end Drift.Core
