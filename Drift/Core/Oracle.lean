import Drift.Core.Draw

/-!
# Oracle Monad, Query-Log, and Expectation Lemmas (`Drift.Core.Oracle`)

Core algebraic properties of `VAlgo`, `PAlgo`, `Log`, `evalMean`, `evalProb`, and `EveryLeaf`.
-/

namespace Drift.Core

open Finset
open scoped BigOperators Classical

namespace VAlgo

variable {O : Oracles}

instance : LawfulMonad (VAlgo O) := LawfulMonad.mk'
  (id_map := by
    intro α x
    induction x with
    | pure _ => rfl
    | query i x _ ih => exact congrArg (VAlgo.query i x) (funext ih))
  (pure_bind := by intros; rfl)
  (bind_assoc := by
    intro α β γ x f g
    induction x with
    | pure _ => rfl
    | query i x _ ih => exact congrArg (VAlgo.query i x) (funext ih))

end VAlgo

namespace PAlgo

variable {O : Oracles}

instance : LawfulMonad (PAlgo O) := LawfulMonad.mk'
  (id_map := by
    intro α x
    induction x with
    | pure _ => rfl
    | query i x _ ih => exact congrArg (PAlgo.query i x) (funext ih)
    | sample d _ ih => exact congrArg (PAlgo.sample d) (funext ih))
  (pure_bind := by intros; rfl)
  (bind_assoc := by
    intro α β γ x f g
    induction x with
    | pure _ => rfl
    | query i x _ ih => exact congrArg (PAlgo.query i x) (funext ih)
    | sample d _ ih => exact congrArg (PAlgo.sample d) (funext ih))

end PAlgo

/-! ## Query-log (`Log`) lookup, freshness, and replay lemmas -/

namespace Log

variable {O : Oracles}

theorem nodupKeys_nil : NodupKeys ([] : Log O) := List.nodup_nil

theorem nodupKeys_unique {ℓ : Log O} (hnd : NodupKeys ℓ) {e₁ e₂ : Entry O}
    (h₁ : e₁ ∈ ℓ) (h₂ : e₂ ∈ ℓ) (hk : entryKey e₁ = entryKey e₂) : e₁ = e₂ := by
  induction ℓ with
  | nil => cases h₁
  | cons _ rest ih =>
      simp only [NodupKeys, List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h₁ with rfl | h₁' <;>
        rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exfalso; exact hnd.1 (by rw [hk]; exact List.mem_map_of_mem h₂')
      · exfalso; exact hnd.1 (by rw [← hk]; exact List.mem_map_of_mem h₁')
      · exact ih hnd.2 h₁' h₂'

theorem lookup_eq_none_iff_not_mem_keys (ℓ : Log O) (i : O.Idx) (x : O.In i) :
    lookup ℓ i x = none ↔ (⟨i, x⟩ : Oracles.Key O) ∉ keysOf ℓ := by
  induction ℓ with
  | nil => simp [lookup, keysOf]
  | cons e rest ih =>
      rcases e with ⟨j, x', y⟩
      have hkeys : ((⟨i, x⟩ : Oracles.Key O) ∉ keysOf (Entry.mk j x' y :: rest)) ↔
          (⟨i, x⟩ : Oracles.Key O) ≠ ⟨j, x'⟩ ∧ (⟨i, x⟩ : Oracles.Key O) ∉ keysOf rest := by
        simp [keysOf, entryKey]
      rw [hkeys]
      simp only [lookup]
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceDIte, ne_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        by_cases hx : x' = x
        · subst hx; simp
        · have hx' : x ≠ x' := Ne.symm hx
          simp only [hx, ↓reduceIte, hx', not_false_eq_true, true_and]
          exact ih
      · have hj' : i ≠ j := Ne.symm hj
        simp only [hj, ↓reduceDIte, ne_eq, Sigma.mk.inj_iff, hj', false_and,
          not_false_eq_true, true_and]
        exact ih

theorem lookup_eq_some_mem {ℓ : Log O} {i : O.Idx} {x : O.In i} {y : O.Out i}
    (h : lookup ℓ i x = some y) : Entry.mk i x y ∈ ℓ := by
  induction ℓ with
  | nil => simp [lookup] at h
  | cons e rest ih =>
      rcases e with ⟨j, x', y'⟩
      simp only [lookup] at h
      split_ifs at h with hj hx
      · subst hj; subst hx
        simp only [Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
      · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_eq_some_iff_mem {ℓ : Log O} (hnd : NodupKeys ℓ)
    {i : O.Idx} {x : O.In i} {y : O.Out i} :
    lookup ℓ i x = some y ↔ Entry.mk i x y ∈ ℓ := by
  constructor
  · exact lookup_eq_some_mem
  · intro hmem
    induction ℓ with
    | nil => cases hmem
    | cons e rest ih =>
        rcases e with ⟨j, x', y'⟩
        simp only [NodupKeys, List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hmem with heq | hrest
        · cases heq; simp [lookup]
        · have hne : (⟨j, x'⟩ : Oracles.Key O) ≠ ⟨i, x⟩ := by
            intro hk
            exact hnd.1 (by rw [show entryKey (Entry.mk j x' y') = ⟨i, x⟩ from hk]; exact List.mem_map_of_mem hrest)
          simp only [lookup]
          by_cases hj : j = i
          · subst hj
            have hx : x' ≠ x := fun h => hne (by subst h; rfl)
            simp [hx, ih hnd.2 hrest]
          · simp [hj, ih hnd.2 hrest]

theorem lookup_eq_none_iff {ℓ : Log O} {i : O.Idx} {x : O.In i} :
    lookup ℓ i x = none ↔ ∀ y : O.Out i, Entry.mk i x y ∉ ℓ := by
  rw [lookup_eq_none_iff_not_mem_keys]
  simp only [keysOf, List.mem_toFinset, List.mem_map, not_exists, not_and]
  constructor
  · intro h y hy; exact h (Entry.mk i x y) hy rfl
  · rintro h ⟨j, x', y'⟩ hmem hk
    simp only [entryKey, Sigma.mk.inj_iff] at hk
    rcases hk with ⟨rfl, hx⟩
    cases eq_of_heq hx
    exact h y' hmem

theorem lookup_snoc_ne {ℓ : Log O} {i j : O.Idx} {x : O.In i} {k : O.In j} {y : O.Out i}
    (hne : (⟨i, x⟩ : Oracles.Key O) ≠ ⟨j, k⟩) :
    lookup (snoc ℓ i x y) j k = lookup ℓ j k := by
  induction ℓ with
  | nil =>
      simp only [snoc, List.nil_append, lookup]
      by_cases hij : i = j
      · subst hij
        have hx : x ≠ k := fun h => hne (by subst h; rfl)
        simp [hx]
      · simp [hij]
  | cons e _ ih =>
      rcases e with ⟨j', x', y'⟩
      simp only [snoc, List.cons_append, lookup]
      split_ifs
      · rfl
      · exact ih
      · exact ih

theorem nodupKeys_snoc_fresh {ℓ : Log O} {i : O.Idx} {x : O.In i} (y : O.Out i)
    (hnd : NodupKeys ℓ) (hfresh : lookup ℓ i x = none) :
    NodupKeys (snoc ℓ i x y) := by
  rw [lookup_eq_none_iff_not_mem_keys] at hfresh
  simp only [NodupKeys, snoc, List.map_append, List.map_singleton, List.nodup_append,
    List.nodup_singleton, true_and, List.mem_singleton, forall_eq]
  refine ⟨hnd, fun a ha heq => hfresh ?_⟩
  simp only [keysOf, List.mem_toFinset]
  simpa [heq, entryKey] using ha

theorem freshCount_nil (i : O.Idx) : freshCount i ([] : Log O) = 0 := rfl

theorem freshCount_cons_eq (i : O.Idx) (x : O.In i) (y : O.Out i) (rest : Log O) :
    freshCount i (Entry.mk i x y :: rest) = freshCount i rest + 1 := by
  simp [freshCount]

theorem freshCount_cons_ne {i j : O.Idx} (hne : i ≠ j) (x : O.In i) (y : O.Out i) (rest : Log O) :
    freshCount j (Entry.mk i x y :: rest) = freshCount j rest := by
  simp [freshCount, hne]

theorem freshCount_snoc (i j : O.Idx) (ℓ : Log O) (x : O.In j) (y : O.Out j) :
    freshCount i (snoc ℓ j x y) = freshCount i ℓ + (if j = i then 1 else 0) := by
  unfold freshCount snoc
  rw [List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : j = i <;> simp [h]

theorem freshCount_append (i : O.Idx) (ℓ₁ ℓ₂ : Log O) :
    freshCount i (ℓ₁ ++ ℓ₂) = freshCount i ℓ₁ + freshCount i ℓ₂ := by
  unfold freshCount
  rw [List.filter_append, List.length_append]

theorem lookup_append_of_some {ℓ₁ ℓ₂ : Log O} {i : O.Idx} {x : O.In i} {y : O.Out i}
    (h : lookup ℓ₁ i x = some y) : lookup (ℓ₁ ++ ℓ₂) i x = some y := by
  induction ℓ₁ with
  | nil => simp [lookup] at h
  | cons e _ ih =>
      rcases e with ⟨j, x', y'⟩
      simp only [List.cons_append, lookup] at h ⊢
      split_ifs at h ⊢ with hj hx
      · exact h
      · exact ih h
      · exact ih h

theorem lookup_snoc_of_none {ℓ : Log O} {i : O.Idx} {x : O.In i} (y : O.Out i)
    (h : lookup ℓ i x = none) : lookup (snoc ℓ i x y) i x = some y := by
  induction ℓ with
  | nil => simp [snoc, lookup]
  | cons e _ ih =>
      rcases e with ⟨j, x', y'⟩
      simp only [snoc, List.cons_append, lookup] at h ⊢
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceDIte] at h ⊢
        by_cases hx : x' = x
        · simp [hx] at h
        · simp only [hx, ↓reduceIte] at h ⊢
          exact ih h
      · simp only [hj, ↓reduceDIte] at h ⊢
        exact ih h

theorem runOnLog_bind {α β : Type} (ℓ : Log O) (p : VAlgo O α) (f : α → VAlgo O β) :
    runOnLog ℓ (p >>= f) = (runOnLog ℓ p).bind (fun a => runOnLog ℓ (f a)) := by
  induction p with
  | pure _ => rfl
  | query i x _ ih =>
      simp only [Bind.bind, VAlgo.bind, runOnLog]
      cases lookup ℓ i x with
      | none => rfl
      | some y => exact ih y

theorem runOnLog_append_of_some {α : Type} {ℓ₁ ℓ₂ : Log O} {p : VAlgo O α} {a : α}
    (h : runOnLog ℓ₁ p = some a) : runOnLog (ℓ₁ ++ ℓ₂) p = some a := by
  induction p with
  | pure _ => simpa [runOnLog] using h
  | query i x _ ih =>
      simp only [runOnLog] at h ⊢
      cases hlook : lookup ℓ₁ i x with
      | none => simp [hlook] at h
      | some y =>
          rw [hlook] at h
          rw [lookup_append_of_some hlook]
          exact ih y h

/-- Project entries from the left summand of `O₁ ⊕ₒ O₂`. -/
def projInl {O₁ O₂ : Oracles} : Log (O₁ ⊕ₒ O₂) → Log O₁
  | [] => []
  | Entry.mk (.inl i) x y :: rest => Entry.mk i x y :: projInl rest
  | Entry.mk (.inr _) _ _ :: rest => projInl rest

theorem projInl_append {O₁ O₂ : Oracles} (ℓ₁ ℓ₂ : Log (O₁ ⊕ₒ O₂)) :
    projInl (ℓ₁ ++ ℓ₂) = projInl ℓ₁ ++ projInl ℓ₂ := by
  induction ℓ₁ with
  | nil => rfl
  | cons e _ ih =>
      rcases e with ⟨i | j, x, y⟩ <;> simp [projInl, ih]

theorem lookup_projInl {O₁ O₂ : Oracles} (ℓ : Log (O₁ ⊕ₒ O₂)) (i : O₁.Idx) (x : O₁.In i) :
    lookup (projInl ℓ) i x = lookup ℓ (.inl i) x := by
  induction ℓ with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨j | j, x', y'⟩
      · change lookup (Entry.mk j x' y' :: projInl rest) i x =
            lookup ((Entry.mk (Sum.inl j) x' y' : Entry (O₁ ⊕ₒ O₂)) :: rest) (Sum.inl i) x
        simp only [lookup]
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceDIte]
          let x'' : O₁.In j := x'
          change (if x'' = x then some y' else lookup (projInl rest) j x) =
            (if x'' = x then some y' else lookup rest (Sum.inl j) x)
          by_cases hx : x'' = x
          · simp [hx]
          · simp only [hx, ↓reduceIte]; exact ih
        · have hj' : (Sum.inl j : O₁.Idx ⊕ O₂.Idx) ≠ Sum.inl i := fun h => hj (Sum.inl.inj h)
          simp only [hj, hj', ↓reduceDIte]
          exact ih
      · change lookup (projInl rest) i x =
            lookup ((Entry.mk (Sum.inr j) x' y' : Entry (O₁ ⊕ₒ O₂)) :: rest) (Sum.inl i) x
        have hj' : (Sum.inr j : O₁.Idx ⊕ O₂.Idx) ≠ Sum.inl i := by rintro ⟨⟩
        simp only [lookup, hj', ↓reduceDIte]
        exact ih

theorem mem_projInl {O₁ O₂ : Oracles} {ℓ : Log (O₁ ⊕ₒ O₂)} {e : Entry O₁}
    (h : e ∈ projInl ℓ) : (Entry.mk (.inl e.idx) e.input e.output : Entry (O₁ ⊕ₒ O₂)) ∈ ℓ := by
  induction ℓ with
  | nil => cases h
  | cons f _ ih =>
      rcases f with ⟨i | j, x, y⟩
      · rcases List.mem_cons.mp h with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hr)
      · exact List.mem_cons_of_mem _ (ih h)

theorem nodupKeys_projInl {O₁ O₂ : Oracles} {ℓ : Log (O₁ ⊕ₒ O₂)} (hnd : NodupKeys ℓ) :
    NodupKeys (projInl ℓ) := by
  induction ℓ with
  | nil => exact nodupKeys_nil
  | cons e _ ih =>
      simp only [NodupKeys, List.map_cons, List.nodup_cons] at hnd
      rcases e with ⟨i | j, x, y⟩
      · simp only [projInl, NodupKeys, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨e', he', hk⟩
        apply hnd.1
        refine List.mem_map.mpr ⟨⟨.inl e'.idx, e'.input, e'.output⟩, mem_projInl he', ?_⟩
        rcases e' with ⟨i', x', y'⟩
        simp only [entryKey] at hk ⊢
        rcases Sigma.mk.inj_iff.mp hk with ⟨rfl, hx⟩
        cases eq_of_heq hx
        rfl
      · exact ih hnd.2

theorem runOnLog_lift_inl {O₁ O₂ : Oracles} {α : Type} (ℓ : Log (O₁ ⊕ₒ O₂)) (v : VAlgo O₁ α) :
    runOnLog ℓ (v.lift (Oracles.inl O₁ O₂)) = runOnLog (projInl ℓ) v := by
  induction v with
  | pure _ => rfl
  | query i x _ ih =>
      unfold VAlgo.lift Oracles.inl runOnLog
      dsimp only
      rw [← lookup_projInl]
      cases lookup (projInl ℓ) i x with
      | none => rfl
      | some y => exact ih y

end Log

/-! ## Lazy-caching expectation (`evalMean`), probability (`evalProb`), and `EveryLeaf` -/

noncomputable section

namespace evalMean

variable {O : Oracles} {α β : Type}

@[simp] theorem pure_eq (a : α) (ℓ : Log O) (f : Log O → α → ℝ) :
    evalMean (pure a) ℓ f = f ℓ a := rfl

theorem const (p : PAlgo O α) (ℓ : Log O) (c : ℝ) :
    evalMean p ℓ (fun _ _ => c) = c := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [evalMean]
      rw [d.mean_congr (fun b _ => ih b ℓ), d.mean_const]
  | query i x _ ih =>
      simp only [evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => rw [(O.dist i x).mean_congr (fun y _ => ih y _), (O.dist i x).mean_const]

theorem add (p : PAlgo O α) (ℓ : Log O) (f g : Log O → α → ℝ) :
    evalMean p ℓ (fun ℓ' a => f ℓ' a + g ℓ' a) = evalMean p ℓ f + evalMean p ℓ g := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [evalMean]
      rw [d.mean_congr (fun b _ => ih b ℓ), d.mean_add]
  | query i x _ ih =>
      simp only [evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => rw [(O.dist i x).mean_congr (fun y _ => ih y _), (O.dist i x).mean_add]

theorem sub (p : PAlgo O α) (ℓ : Log O) (f g : Log O → α → ℝ) :
    evalMean p ℓ (fun ℓ' a => f ℓ' a - g ℓ' a) = evalMean p ℓ f - evalMean p ℓ g := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [evalMean]
      rw [d.mean_congr (fun b _ => ih b ℓ), d.mean_sub]
  | query i x _ ih =>
      simp only [evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => rw [(O.dist i x).mean_congr (fun y _ => ih y _), (O.dist i x).mean_sub]

theorem scale (p : PAlgo O α) (ℓ : Log O) (c : ℝ) (f : Log O → α → ℝ) :
    evalMean p ℓ (fun ℓ' a => c * f ℓ' a) = c * evalMean p ℓ f := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [evalMean]
      rw [d.mean_congr (fun b _ => ih b ℓ), d.mean_scale]
  | query i x _ ih =>
      simp only [evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => rw [(O.dist i x).mean_congr (fun y _ => ih y _), (O.dist i x).mean_scale]

theorem mono (p : PAlgo O α) (ℓ : Log O) {f g : Log O → α → ℝ}
    (h : ∀ ℓ' a, f ℓ' a ≤ g ℓ' a) :
    evalMean p ℓ f ≤ evalMean p ℓ g := by
  induction p generalizing ℓ with
  | pure a => exact h ℓ a
  | sample d _ ih => exact d.mean_mono fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact (O.dist i x).mean_mono fun y _ => ih y _

theorem congr (p : PAlgo O α) (ℓ : Log O) {f g : Log O → α → ℝ}
    (h : ∀ ℓ' a, f ℓ' a = g ℓ' a) :
    evalMean p ℓ f = evalMean p ℓ g :=
  le_antisymm (mono p ℓ fun ℓ' a => (h ℓ' a).le) (mono p ℓ fun ℓ' a => (h ℓ' a).ge)

theorem nonneg (p : PAlgo O α) (ℓ : Log O) {f : Log O → α → ℝ}
    (h : ∀ ℓ' a, 0 ≤ f ℓ' a) :
    0 ≤ evalMean p ℓ f := by
  rw [← const p ℓ 0]
  exact mono p ℓ h

theorem abs_le (p : PAlgo O α) (ℓ : Log O) (f : Log O → α → ℝ) :
    |evalMean p ℓ f| ≤ evalMean p ℓ (fun ℓ' a => |f ℓ' a|) := by
  induction p generalizing ℓ with
  | pure _ => exact le_rfl
  | sample d _ ih =>
      simp only [evalMean]
      exact (d.abs_mean_le _).trans (d.mean_mono fun b _ => ih b ℓ)
  | query i x _ ih =>
      simp only [evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact ((O.dist i x).abs_mean_le _).trans ((O.dist i x).mean_mono fun y _ => ih y _)

theorem bind_eq (p : PAlgo O α) (q : α → PAlgo O β) (ℓ : Log O)
    (f : Log O → β → ℝ) :
    evalMean (p >>= q) ℓ f = evalMean p ℓ (fun ℓ' a => evalMean (q a) ℓ' f) := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [Bind.bind, PAlgo.bind, evalMean]
      exact d.mean_congr fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [Bind.bind, PAlgo.bind, evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact (O.dist i x).mean_congr fun y _ => ih y _

/-- Every execution of `p` from duplicate-free log `ℓ` only appends fresh entries to `ℓ`,
keeping `ℓ` as a prefix and preserving `NodupKeys`. -/
theorem mono_ext (p : PAlgo O α) (ℓ : Log O) (hnd : Log.NodupKeys ℓ)
    {f g : Log O → α → ℝ}
    (h : ∀ ℓ' a, (∃ suf, ℓ' = ℓ ++ suf) → Log.NodupKeys ℓ' → f ℓ' a ≤ g ℓ' a) :
    evalMean p ℓ f ≤ evalMean p ℓ g := by
  induction p generalizing ℓ with
  | pure a => exact h ℓ a ⟨[], (List.append_nil ℓ).symm⟩ hnd
  | sample d _ ih =>
      simp only [evalMean]
      exact d.mean_mono fun b _ => ih b ℓ hnd h
  | query i x _ ih =>
      simp only [evalMean]
      cases hlook : Log.lookup ℓ i x with
      | some y => exact ih y ℓ hnd h
      | none =>
          apply (O.dist i x).mean_mono
          intro y _
          apply ih y (Log.snoc ℓ i x y) (Log.nodupKeys_snoc_fresh y hnd hlook)
          intro ℓ' a ⟨suf, hsuf⟩ hnd'
          exact h ℓ' a ⟨Entry.mk i x y :: suf, by simpa [Log.snoc, List.append_assoc] using hsuf⟩ hnd'

end evalMean

theorem evalProb_nonneg {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : 0 ≤ evalProb p ℓ P :=
  evalMean.nonneg p ℓ fun _ _ => by split_ifs <;> norm_num

theorem evalProb_le_one {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : evalProb p ℓ P ≤ 1 := by
  unfold evalProb
  calc
    evalMean p ℓ (fun ℓ' a => if P ℓ' a then 1 else 0)
        ≤ evalMean p ℓ (fun _ _ => 1) := evalMean.mono p ℓ fun _ _ => by split_ifs <;> norm_num
    _ = 1 := evalMean.const p ℓ 1

theorem evalProb_mono {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    {P Q : Log O → α → Prop} (h : ∀ ℓ' a, P ℓ' a → Q ℓ' a) :
    evalProb p ℓ P ≤ evalProb p ℓ Q := by
  refine evalMean.mono p ℓ fun ℓ' a => ?_
  by_cases hp : P ℓ' a
  · simp [hp, h ℓ' a hp]
  · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num

theorem evalProb_or_le {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (P Q : Log O → α → Prop) :
    evalProb p ℓ (fun ℓ' a => P ℓ' a ∨ Q ℓ' a) ≤ evalProb p ℓ P + evalProb p ℓ Q := by
  unfold evalProb
  rw [← evalMean.add]
  refine evalMean.mono p ℓ fun ℓ' a => ?_
  by_cases hp : P ℓ' a <;> by_cases hq : Q ℓ' a <;> simp [hp, hq]

theorem evalProb_not {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) :
    evalProb p ℓ (fun ℓ' a => ¬ P ℓ' a) = 1 - evalProb p ℓ P := by
  have h : evalProb p ℓ (fun ℓ' a => ¬ P ℓ' a) + evalProb p ℓ P = 1 := by
    unfold evalProb
    rw [← evalMean.add]
    refine (evalMean.congr p ℓ fun ℓ' a => ?_).trans (evalMean.const p ℓ 1)
    by_cases hp : P ℓ' a <;> simp [hp]
  linarith

namespace EveryLeaf

theorem mono {O : Oracles} {α : Type} {p : PAlgo O α} {ℓ : Log O} {P Q : Log O → α → Prop}
    (hPQ : ∀ ℓ' a, P ℓ' a → Q ℓ' a) (hp : EveryLeaf p ℓ P) : EveryLeaf p ℓ Q := by
  induction p generalizing ℓ with
  | pure a => exact hPQ ℓ a hp
  | sample _ _ ih => exact fun b hb => ih b (hp b hb)
  | query i x _ ih =>
      simp only [EveryLeaf] at hp ⊢
      cases hlook : Log.lookup ℓ i x with
      | some y => rw [hlook] at hp; exact ih y hp
      | none => rw [hlook] at hp; exact fun y hy => ih y (hp y hy)

theorem bind {O : Oracles} {α β : Type} {p : PAlgo O α} {f : α → PAlgo O β}
    {ℓ : Log O} {P : Log O → α → Prop} {Q : Log O → β → Prop}
    (hp : EveryLeaf p ℓ P) (hf : ∀ ℓ₁ a, P ℓ₁ a → EveryLeaf (f a) ℓ₁ Q) :
    EveryLeaf (p >>= f) ℓ Q := by
  induction p generalizing ℓ with
  | pure a => exact hf ℓ a hp
  | sample _ _ ih => intro b hb; exact ih b (hp b hb)
  | query i x _ ih =>
      simp only [Bind.bind, PAlgo.bind, EveryLeaf] at hp ⊢
      cases hlook : Log.lookup ℓ i x with
      | some y => simp only [hlook] at hp; exact ih y hp
      | none => simp only [hlook] at hp; intro y hy; exact ih y (hp y hy)

theorem and {O : Oracles} {α : Type} {p : PAlgo O α} {ℓ : Log O} {P Q : Log O → α → Prop}
    (hp : EveryLeaf p ℓ P) (hq : EveryLeaf p ℓ Q) :
    EveryLeaf p ℓ (fun ℓ' a => P ℓ' a ∧ Q ℓ' a) := by
  induction p generalizing ℓ with
  | pure _ => exact ⟨hp, hq⟩
  | sample _ _ ih => intro b hb; exact ih b (hp b hb) (hq b hb)
  | query i x _ ih =>
      simp only [EveryLeaf] at hp hq ⊢
      cases hlook : Log.lookup ℓ i x with
      | some y => simp only [hlook] at hp hq; exact ih y hp hq
      | none => simp only [hlook] at hp hq; intro y hy; exact ih y (hp y hy) (hq y hy)

theorem nodupKeys {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O) (hnd : Log.NodupKeys ℓ) :
    EveryLeaf p ℓ (fun ℓ' _ => Log.NodupKeys ℓ') := by
  induction p generalizing ℓ with
  | pure _ => exact hnd
  | sample _ _ ih => intro b _; exact ih b ℓ hnd
  | query i x _ ih =>
      simp only [EveryLeaf]
      cases hlook : Log.lookup ℓ i x with
      | some y => exact ih y ℓ hnd
      | none => intro y _; exact ih y _ (Log.nodupKeys_snoc_fresh y hnd hlook)

theorem prefixOf {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O) :
    EveryLeaf p ℓ (fun ℓ' _ => ∃ suf, ℓ' = ℓ ++ suf) := by
  induction p generalizing ℓ with
  | pure _ => exact ⟨[], (List.append_nil ℓ).symm⟩
  | sample _ _ ih => intro b _; exact ih b ℓ
  | query i x _ ih =>
      simp only [EveryLeaf]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none =>
          intro y _
          refine mono (fun ℓ' _ ⟨suf, hsuf⟩ => ?_) (ih y (Log.snoc ℓ i x y))
          exact ⟨Entry.mk i x y :: suf, by simpa [Log.snoc, List.append_assoc] using hsuf⟩

theorem evalMean_mono {O : Oracles} {α : Type} {p : PAlgo O α} {ℓ : Log O}
    {P : Log O → α → Prop} {f g : Log O → α → ℝ}
    (hp : EveryLeaf p ℓ P) (hfg : ∀ ℓ' a, P ℓ' a → f ℓ' a ≤ g ℓ' a) :
    evalMean p ℓ f ≤ evalMean p ℓ g := by
  induction p generalizing ℓ with
  | pure a => exact hfg ℓ a hp
  | sample d _ ih => exact d.mean_mono fun b hb => ih b (hp b hb)
  | query i x _ ih =>
      simp only [EveryLeaf] at hp
      simp only [evalMean]
      cases hlook : Log.lookup ℓ i x with
      | some y => simp only [hlook] at hp; exact ih y hp
      | none => simp only [hlook] at hp; exact (O.dist i x).mean_mono fun y hy => ih y (hp y hy)

theorem evalProb_mono {O : Oracles} {α : Type} {p : PAlgo O α} {ℓ : Log O}
    {Inv P Q : Log O → α → Prop}
    (hInv : EveryLeaf p ℓ Inv) (hPQ : ∀ ℓ' a, Inv ℓ' a → P ℓ' a → Q ℓ' a) :
    evalProb p ℓ P ≤ evalProb p ℓ Q := by
  refine hInv.evalMean_mono fun ℓ' a hi => ?_
  by_cases hp : P ℓ' a
  · simp [hp, hPQ ℓ' a hi hp]
  · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num

end EveryLeaf

end
end Drift.Core
