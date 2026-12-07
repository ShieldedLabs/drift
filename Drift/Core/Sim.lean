import Drift.Core.Spec.ZK
import Drift.Core.Oracle

/-!
# Programmable-ROM Simulators, Hidden-Log Erasure, and ZK Game Hopping (`Drift.Core.Sim`)

Unified foundation for programmable-ROM zero knowledge:
1. **`SimAlgo` & `evalSimMean`:** `LawfulMonad`, linearity, monotonicity, `ofPAlgo` embedding,
   Fubini (`draw_mean_evalSimMean_comm`, `evalMean_comm`), and `evalDraw`.
2. **Identical-Until-Bad Hidden-Log Erasure & Commutation:**
   `Log.AgreeOutside`, `hitCount`, `evalSimProb_sub_le_hitCount`, `evalProb_sub_le_hitCount`,
   `hiddenLog_erasure_le`, `evalSimMean_commute_hidden`, `evalMean_commute_hidden`,
   `evalProb_bind_decouple`, and `SimAlgo.OnlyIdx` zero-error commutation.
3. **Fiat–Shamir Programming & Exact Zero-Error PoW Grinding Simulation:**
   `evalSimProb_query_sub_sample_program_le`, `draw_key_mem_log_le`,
   `fs_query_to_program_le`, `fs_query_to_program_indep_le`,
   `grindRealFrom`, `grindSimFrom`, `grindReal_eq_grindSim_of_fresh`, and `grindReal_vs_grindSim_le`.
4. **Composable `ZeroKnowledgeFrom` / `ZeroKnowledge` Combinators:**
   `zeroKnowledge_of_zeroKnowledgeFrom`, `zeroKnowledgeFrom_trans`, `zeroKnowledge_trans`,
   and `m`-proof hybrid composition `zeroKnowledgeFrom_batch`.
-/

namespace Drift.Core
open Finset
open scoped BigOperators Classical

/-! ## 1. `SimAlgo` LawfulMonad & `Log.AgreeOutside` -/

namespace SimAlgo

variable {O : Oracles}

instance : LawfulMonad (SimAlgo O) := LawfulMonad.mk'
  (id_map := by
    intro α s
    induction s with
    | pure _ => rfl
    | query i x _ ih => exact congrArg (SimAlgo.query i x) (funext ih)
    | sample d _ ih => exact congrArg (SimAlgo.sample d) (funext ih)
    | program i x y _ ih => exact congrArg (SimAlgo.program i x y) ih)
  (pure_bind := by intros; rfl)
  (bind_assoc := by
    intro α β γ s f g
    induction s with
    | pure _ => rfl
    | query i x _ ih => exact congrArg (SimAlgo.query i x) (funext ih)
    | sample d _ ih => exact congrArg (SimAlgo.sample d) (funext ih)
    | program i x y _ ih => exact congrArg (SimAlgo.program i x y) ih)

theorem ofPAlgo_bind {α β : Type} (p : PAlgo O α) (f : α → PAlgo O β) :
    ofPAlgo (p >>= f) = (ofPAlgo p >>= fun a => ofPAlgo (f a)) := by
  induction p with
  | pure _ => rfl
  | query i x _ ih => exact congrArg (SimAlgo.query i x) (funext ih)
  | sample d _ ih => exact congrArg (SimAlgo.sample d) (funext ih)

/-- `SimAlgo.OnlyIdx P s` means every query or patch in `s` targets an oracle index satisfying `P`. -/
def OnlyIdx {α : Type} (P : O.Idx → Prop) : SimAlgo O α → Prop
  | .pure _ => True
  | .sample _ k => ∀ b, OnlyIdx P (k b)
  | .query i _ k => P i ∧ ∀ y, OnlyIdx P (k y)
  | .program i _ _ k => P i ∧ OnlyIdx P k

theorem OnlyIdx.bind {α β : Type} {P : O.Idx → Prop}
    {s : SimAlgo O α} {f : α → SimAlgo O β}
    (hs : s.OnlyIdx P) (hf : ∀ a, (f a).OnlyIdx P) : (s >>= f).OnlyIdx P := by
  induction s with
  | pure a => exact hf a
  | sample _ _ ih => intro b; exact ih b (hs b)
  | query _ _ _ ih => exact ⟨hs.1, fun y => ih y (hs.2 y)⟩
  | program _ _ _ _ ih => exact ⟨hs.1, ih hs.2⟩

end SimAlgo

namespace Log

variable {O : Oracles}

/-- Logs `ℓ₁` and `ℓ₂` agree on every oracle key outside `B`. -/
def AgreeOutside (B : Finset (Oracles.Key O)) (ℓ₁ ℓ₂ : Log O) : Prop :=
  ∀ (i : O.Idx) (x : O.In i), (⟨i, x⟩ : Oracles.Key O) ∉ B →
    lookup ℓ₁ i x = lookup ℓ₂ i x

theorem keysOf_append (ℓ₁ ℓ₂ : Log O) :
    keysOf (ℓ₁ ++ ℓ₂) = keysOf ℓ₁ ∪ keysOf ℓ₂ := by
  simp [keysOf]

theorem keysOf_snoc (ℓ : Log O) (i : O.Idx) (x : O.In i) (y : O.Out i) :
    keysOf (snoc ℓ i x y) = insert ⟨i, x⟩ (keysOf ℓ) := by
  ext k
  simp [keysOf, snoc, entryKey]

theorem agreeOutside_append_sdiff (ℓ_pub ℓ_hid : Log O) :
    AgreeOutside (keysOf ℓ_hid \ keysOf ℓ_pub) (ℓ_pub ++ ℓ_hid) ℓ_pub := by
  intro i x hx
  cases hlook : lookup ℓ_pub i x with
  | some _ => exact lookup_append_of_some hlook
  | none =>
      have hnotPub : (⟨i, x⟩ : Oracles.Key O) ∉ keysOf ℓ_pub :=
        (lookup_eq_none_iff_not_mem_keys ℓ_pub i x).mp hlook
      have hnotHid : (⟨i, x⟩ : Oracles.Key O) ∉ keysOf ℓ_hid := fun h =>
        hx (Finset.mem_sdiff.mpr ⟨h, hnotPub⟩)
      exact (lookup_eq_none_iff_not_mem_keys (ℓ_pub ++ ℓ_hid) i x).mpr (by
        rw [keysOf_append]; simp [hnotPub, hnotHid])

theorem agreeOutside_snoc {B : Finset (Oracles.Key O)} {ℓ₁ ℓ₂ : Log O}
    (hagree : AgreeOutside B ℓ₁ ℓ₂)
    {i : O.Idx} {x : O.In i} (hx : (⟨i, x⟩ : Oracles.Key O) ∉ B)
    (hfresh₂ : lookup ℓ₂ i x = none) (y : O.Out i) :
    AgreeOutside B (snoc ℓ₁ i x y) (snoc ℓ₂ i x y) := by
  intro j k hjk
  by_cases heq : (⟨i, x⟩ : Oracles.Key O) = ⟨j, k⟩
  · cases heq
    have hfresh₁ : lookup ℓ₁ i x = none := (hagree i x hx).trans hfresh₂
    rw [lookup_snoc_of_none y hfresh₁, lookup_snoc_of_none y hfresh₂]
  · rw [lookup_snoc_ne heq, lookup_snoc_ne heq]
    exact hagree j k hjk

theorem lookup_append_of_not_mem {ℓ₁ ℓ₂ : Log O}
    {i : O.Idx} {x : O.In i} (h : (⟨i, x⟩ : Oracles.Key O) ∉ keysOf ℓ₁) :
    lookup (ℓ₁ ++ ℓ₂) i x = lookup ℓ₂ i x := by
  induction ℓ₁ with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨j, x', y'⟩
      have hne : (⟨i, x⟩ : Oracles.Key O) ≠ ⟨j, x'⟩ := fun heq =>
        h (by simp [keysOf, entryKey, heq])
      have hrest : (⟨i, x⟩ : Oracles.Key O) ∉ keysOf rest := fun hr => by
        simp only [keysOf, List.map_cons, List.toFinset_cons, Finset.mem_insert] at h
        exact h (Or.inr hr)
      simp only [List.cons_append, lookup]
      by_cases hj : j = i
      · subst hj
        have hx : x' ≠ x := fun heq => hne (by subst heq; rfl)
        simp [hx, ih hrest]
      · simp [hj, ih hrest]

theorem lookup_snoc_append_ne (ℓ₁ ℓ₂ : Log O)
    {i j : O.Idx} {x : O.In i} {k : O.In j} {y : O.Out i}
    (hne : (⟨i, x⟩ : Oracles.Key O) ≠ ⟨j, k⟩) :
    lookup (snoc ℓ₁ i x y ++ ℓ₂) j k = lookup (ℓ₁ ++ ℓ₂) j k := by
  induction ℓ₁ with
  | nil =>
      simp only [snoc, List.nil_append, List.cons_append, lookup]
      by_cases hij : i = j
      · subst hij
        have hx : x ≠ k := fun heq => hne (by subst heq; rfl)
        simp [hx]
      · simp [hij]
  | cons e _ ih =>
      rcases e with ⟨j', x', y'⟩
      simp only [snoc, List.cons_append, lookup] at ih ⊢
      split_ifs <;> [rfl; exact ih; exact ih]

theorem agreeOutside_empty_append_right {ℓ₁ ℓ₂ : Log O}
    (h : AgreeOutside ∅ ℓ₁ ℓ₂) (ℓ_suf : Log O) :
    AgreeOutside ∅ (ℓ₁ ++ ℓ_suf) (ℓ₂ ++ ℓ_suf) := by
  intro i x _
  have heq := h i x (by simp)
  cases h1 : lookup ℓ₁ i x with
  | some _ =>
      rw [lookup_append_of_some h1, lookup_append_of_some (heq.symm.trans h1)]
  | none =>
      have h2 : lookup ℓ₂ i x = none := heq.symm.trans h1
      rw [lookup_append_of_not_mem ((lookup_eq_none_iff_not_mem_keys ℓ₁ i x).mp h1),
          lookup_append_of_not_mem ((lookup_eq_none_iff_not_mem_keys ℓ₂ i x).mp h2)]

theorem agreeOutside_empty_snoc_append {ℓ_a ℓ_b ℓ_hid : Log O}
    (hcat : AgreeOutside ∅ ℓ_a (ℓ_b ++ ℓ_hid))
    {i : O.Idx} {x : O.In i} (hlook_a : lookup ℓ_a i x = none)
    (hlook_b : lookup ℓ_b i x = none) (y : O.Out i) :
    AgreeOutside ∅ (snoc ℓ_a i x y) (snoc ℓ_b i x y ++ ℓ_hid) := by
  intro j k _
  by_cases heq : (⟨i, x⟩ : Oracles.Key O) = ⟨j, k⟩
  · cases heq
    rw [lookup_snoc_of_none y hlook_a, lookup_append_of_some (lookup_snoc_of_none y hlook_b)]
  · rw [lookup_snoc_ne heq, lookup_snoc_append_ne ℓ_b ℓ_hid heq]
    exact hcat j k (by simp)

end Log

/-! ## 2. `evalSimMean` / `evalSimProb`, Fubini, and `evalDraw` -/

noncomputable section

namespace evalSimMean

variable {O : Oracles} {α β : Type}

@[simp] theorem pure_eq (a : α) (ℓ : Log O) (f : Log O → α → ℝ) :
    evalSimMean (pure a) ℓ f = f ℓ a := rfl

theorem const (s : SimAlgo O α) (ℓ : Log O) (c : ℝ) :
    evalSimMean s ℓ (fun _ _ => c) = c := by
  induction s generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [evalSimMean]
      rw [d.mean_congr (fun b _ => ih b ℓ), d.mean_const]
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => rw [(O.dist i x).mean_congr (fun y _ => ih y _), (O.dist i x).mean_const]
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih (Log.snoc ℓ i x y)

theorem add (s : SimAlgo O α) (ℓ : Log O) (f g : Log O → α → ℝ) :
    evalSimMean s ℓ (fun ℓ' a => f ℓ' a + g ℓ' a) = evalSimMean s ℓ f + evalSimMean s ℓ g := by
  induction s generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [evalSimMean]
      rw [d.mean_congr (fun b _ => ih b ℓ), d.mean_add]
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => rw [(O.dist i x).mean_congr (fun y _ => ih y _), (O.dist i x).mean_add]
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih (Log.snoc ℓ i x y)

theorem sub (s : SimAlgo O α) (ℓ : Log O) (f g : Log O → α → ℝ) :
    evalSimMean s ℓ (fun ℓ' a => f ℓ' a - g ℓ' a) = evalSimMean s ℓ f - evalSimMean s ℓ g := by
  induction s generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [evalSimMean]
      rw [d.mean_congr (fun b _ => ih b ℓ), d.mean_sub]
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => rw [(O.dist i x).mean_congr (fun y _ => ih y _), (O.dist i x).mean_sub]
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih (Log.snoc ℓ i x y)

theorem scale (s : SimAlgo O α) (ℓ : Log O) (c : ℝ) (f : Log O → α → ℝ) :
    evalSimMean s ℓ (fun ℓ' a => c * f ℓ' a) = c * evalSimMean s ℓ f := by
  induction s generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [evalSimMean]
      rw [d.mean_congr (fun b _ => ih b ℓ), d.mean_scale]
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => rw [(O.dist i x).mean_congr (fun y _ => ih y _), (O.dist i x).mean_scale]
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih (Log.snoc ℓ i x y)

theorem mono (s : SimAlgo O α) (ℓ : Log O) {f g : Log O → α → ℝ}
    (h : ∀ ℓ' a, f ℓ' a ≤ g ℓ' a) :
    evalSimMean s ℓ f ≤ evalSimMean s ℓ g := by
  induction s generalizing ℓ with
  | pure a => exact h ℓ a
  | sample d _ ih => exact d.mean_mono fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact (O.dist i x).mean_mono fun y _ => ih y _
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih (Log.snoc ℓ i x y)

theorem congr (s : SimAlgo O α) (ℓ : Log O) {f g : Log O → α → ℝ}
    (h : ∀ ℓ' a, f ℓ' a = g ℓ' a) :
    evalSimMean s ℓ f = evalSimMean s ℓ g :=
  le_antisymm (mono s ℓ fun ℓ' a => (h ℓ' a).le) (mono s ℓ fun ℓ' a => (h ℓ' a).ge)

theorem bind_eq (s : SimAlgo O α) (q : α → SimAlgo O β) (ℓ : Log O)
    (f : Log O → β → ℝ) :
    evalSimMean (s >>= q) ℓ f = evalSimMean s ℓ (fun ℓ' a => evalSimMean (q a) ℓ' f) := by
  induction s generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [Bind.bind, SimAlgo.bind, evalSimMean]
      exact d.mean_congr fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [Bind.bind, SimAlgo.bind, evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact (O.dist i x).mean_congr fun y _ => ih y _
  | program i x y _ ih =>
      simp only [Bind.bind, SimAlgo.bind, evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih (Log.snoc ℓ i x y)

theorem ofPAlgo_eq (p : PAlgo O α) (ℓ : Log O) (f : Log O → α → ℝ) :
    evalSimMean (SimAlgo.ofPAlgo p) ℓ f = evalMean p ℓ f := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [SimAlgo.ofPAlgo, evalSimMean, evalMean]
      exact d.mean_congr fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [SimAlgo.ofPAlgo, evalSimMean, evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact (O.dist i x).mean_congr fun y _ => ih y _

theorem mono_ext (s : SimAlgo O α) (ℓ : Log O) (hnd : Log.NodupKeys ℓ)
    {f g : Log O → α → ℝ}
    (h : ∀ ℓ' a, (∃ suf, ℓ' = ℓ ++ suf) → Log.NodupKeys ℓ' → f ℓ' a ≤ g ℓ' a) :
    evalSimMean s ℓ f ≤ evalSimMean s ℓ g := by
  induction s generalizing ℓ with
  | pure a => exact h ℓ a ⟨[], (List.append_nil ℓ).symm⟩ hnd
  | sample d _ ih => exact d.mean_mono fun b _ => ih b ℓ hnd h
  | query i x _ ih =>
      simp only [evalSimMean]
      cases hlook : Log.lookup ℓ i x with
      | some y => exact ih y ℓ hnd h
      | none =>
          apply (O.dist i x).mean_mono
          intro y _
          apply ih y (Log.snoc ℓ i x y) (Log.nodupKeys_snoc_fresh y hnd hlook)
          intro ℓ' a ⟨suf, hsuf⟩ hnd'
          exact h ℓ' a ⟨Entry.mk i x y :: suf, by simpa [Log.snoc, List.append_assoc] using hsuf⟩ hnd'
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases hlook : Log.lookup ℓ i x with
      | some _ => exact ih ℓ hnd h
      | none =>
          apply ih (Log.snoc ℓ i x y) (Log.nodupKeys_snoc_fresh y hnd hlook)
          intro ℓ' a ⟨suf, hsuf⟩ hnd'
          exact h ℓ' a ⟨Entry.mk i x y :: suf, by simpa [Log.snoc, List.append_assoc] using hsuf⟩ hnd'

theorem abs_le_mean_abs (s : SimAlgo O α) (ℓ : Log O) (f : Log O → α → ℝ) :
    |evalSimMean s ℓ f| ≤ evalSimMean s ℓ (fun ℓ' a => |f ℓ' a|) := by
  induction s generalizing ℓ with
  | pure _ => exact le_rfl
  | sample d _ ih =>
      simp only [evalSimMean]
      exact (d.abs_mean_le _).trans (d.mean_mono fun b _ => ih b ℓ)
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none =>
          exact ((O.dist i x).abs_mean_le _).trans
            ((O.dist i x).mean_mono fun y _ => ih y _)
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih _

theorem mono_suffix (s : SimAlgo O α) (ℓ : Log O)
    {f g : Log O → α → ℝ} (h : ∀ suf a, f (ℓ ++ suf) a ≤ g (ℓ ++ suf) a) :
    evalSimMean s ℓ f ≤ evalSimMean s ℓ g := by
  induction s generalizing ℓ with
  | pure a => simpa [evalSimMean] using h [] a
  | sample d _ ih =>
      simp only [evalSimMean]
      exact d.mean_mono fun b _ => ih b ℓ h
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ h
      | none =>
          exact (O.dist i x).mean_mono fun y _ => ih y (Log.snoc ℓ i x y) fun suf a => by
            simpa [Log.snoc, List.append_assoc] using h ([Entry.mk i x y] ++ suf) a
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ h
      | none =>
          exact ih (Log.snoc ℓ i x y) fun suf a => by
            simpa [Log.snoc, List.append_assoc] using h ([Entry.mk i x y] ++ suf) a

end evalSimMean

theorem evalMean.mono_suffix {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    {f g : Log O → α → ℝ}
    (h : ∀ suf a, f (ℓ ++ suf) a ≤ g (ℓ ++ suf) a) :
    evalMean p ℓ f ≤ evalMean p ℓ g := by
  simpa only [evalSimMean.ofPAlgo_eq] using evalSimMean.mono_suffix (SimAlgo.ofPAlgo p) ℓ h

theorem evalProb_bind {O : Oracles} {α β : Type} (p : PAlgo O α) (q : α → PAlgo O β)
    (ℓ : Log O) (P : Log O → β → Prop) :
    evalProb (p >>= q) ℓ P = evalMean p ℓ (fun ℓ' a => evalProb (q a) ℓ' P) :=
  evalMean.bind_eq p q ℓ _

theorem evalSimProb_bind {O : Oracles} {α β : Type} (s : SimAlgo O α) (q : α → SimAlgo O β)
    (ℓ : Log O) (P : Log O → β → Prop) :
    evalSimProb (s >>= q) ℓ P = evalSimMean s ℓ (fun ℓ' a => evalSimProb (q a) ℓ' P) :=
  evalSimMean.bind_eq s q ℓ _

theorem evalSimProb_ofPAlgo {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) :
    evalSimProb (SimAlgo.ofPAlgo p) ℓ P = evalProb p ℓ P :=
  evalSimMean.ofPAlgo_eq p ℓ _

theorem evalSimProb_nonneg {O : Oracles} {α : Type} (s : SimAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : 0 ≤ evalSimProb s ℓ P := by
  calc
    (0 : ℝ) = evalSimMean s ℓ (fun _ _ => 0) := (evalSimMean.const s ℓ 0).symm
    _ ≤ _ := evalSimMean.mono s ℓ fun _ _ => by split_ifs <;> norm_num

theorem evalSimProb_le_one {O : Oracles} {α : Type} (s : SimAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : evalSimProb s ℓ P ≤ 1 := by
  calc
    evalSimProb s ℓ P ≤ evalSimMean s ℓ (fun _ _ => 1) :=
        evalSimMean.mono s ℓ fun _ _ => by split_ifs <;> norm_num
    _ = 1 := evalSimMean.const s ℓ 1

theorem abs_evalSimProb_sub_le_one {O : Oracles} {α β : Type}
    (s₁ : SimAlgo O α) (s₂ : SimAlgo O β) (ℓ₁ ℓ₂ : Log O)
    (P₁ : Log O → α → Prop) (P₂ : Log O → β → Prop) :
    |evalSimProb s₁ ℓ₁ P₁ - evalSimProb s₂ ℓ₂ P₂| ≤ 1 := by
  have h10 := evalSimProb_nonneg s₁ ℓ₁ P₁
  have h11 := evalSimProb_le_one s₁ ℓ₁ P₁
  have h20 := evalSimProb_nonneg s₂ ℓ₂ P₂
  have h21 := evalSimProb_le_one s₂ ℓ₂ P₂
  rw [abs_le]; constructor <;> linarith

/-- Fubini between a `Draw` and a `SimAlgo` expectation. -/
theorem draw_mean_evalSimMean_comm {O : Oracles} {Ω α : Type}
    (d : Draw Ω) (s : SimAlgo O α) (ℓ : Log O) (f : Ω → Log O → α → ℝ) :
    d.mean (fun u => evalSimMean s ℓ (f u)) =
      evalSimMean s ℓ (fun ℓ' a => d.mean (fun u => f u ℓ' a)) := by
  induction s generalizing ℓ with
  | pure _ => rfl
  | sample d' _ ih =>
      simp only [evalSimMean]
      rw [Draw.mean_comm]
      exact d'.mean_congr fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none =>
          rw [Draw.mean_comm]
          exact (O.dist i x).mean_congr fun y _ => ih y _
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih ℓ
      | none => exact ih _

/-- Fubini theorem: private sampling commutes with adaptive ROM execution. -/
theorem draw_mean_evalMean_comm {O : Oracles} {Ω α : Type}
    (d : Draw Ω) (p : PAlgo O α) (ℓ : Log O) (f : Ω → Log O → α → ℝ) :
    d.mean (fun u => evalMean p ℓ (f u)) =
      evalMean p ℓ (fun ℓ' a => d.mean (fun u => f u ℓ' a)) := by
  simpa only [evalSimMean.ofPAlgo_eq] using draw_mean_evalSimMean_comm d (SimAlgo.ofPAlgo p) ℓ f

/-- Fubini theorem between two independent `PAlgo` executions. -/
theorem evalMean_comm {O : Oracles} {α β : Type}
    (p : PAlgo O α) (ℓ₁ : Log O) (q : PAlgo O β) (ℓ₂ : Log O)
    (f : Log O → α → Log O → β → ℝ) :
    evalMean p ℓ₁ (fun ℓ₁' a => evalMean q ℓ₂ (fun ℓ₂' b => f ℓ₁' a ℓ₂' b)) =
      evalMean q ℓ₂ (fun ℓ₂' b => evalMean p ℓ₁ (fun ℓ₁' a => f ℓ₁' a ℓ₂' b)) := by
  induction p generalizing ℓ₁ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [evalMean]
      rw [d.mean_congr (fun c _ => ih c ℓ₁), draw_mean_evalMean_comm]
  | query i x _ ih =>
      simp only [evalMean]
      cases Log.lookup ℓ₁ i x with
      | some y => exact ih y ℓ₁
      | none =>
          rw [(O.dist i x).mean_congr (fun y _ => ih y _), draw_mean_evalMean_comm]

/-- Exact joint distribution `(ℓ', a)` produced by running `p : PAlgo O α` from log `ℓ`. -/
def evalDraw {O : Oracles} {α : Type} : PAlgo O α → Log O → Draw (Log O × α)
  | .pure a, ℓ => Draw.pure (ℓ, a)
  | .sample d k, ℓ => d.bind (fun b => evalDraw (k b) ℓ)
  | .query i x k, ℓ =>
      match Log.lookup ℓ i x with
      | some y => evalDraw (k y) ℓ
      | none => (O.dist i x).bind (fun y => evalDraw (k y) (Log.snoc ℓ i x y))

@[simp] theorem evalMean_map {O : Oracles} {α β : Type} (g : α → β) (p : PAlgo O α)
    (ℓ : Log O) (f : Log O → β → ℝ) :
    evalMean (g <$> p) ℓ f = evalMean p ℓ (fun ℓ' a => f ℓ' (g a)) := by
  change evalMean (p >>= fun a => pure (g a)) ℓ f = _
  rw [evalMean.bind_eq]; rfl

@[simp] theorem evalDraw_mean {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (f : Log O × α → ℝ) :
    (evalDraw p ℓ).mean f = evalMean p ℓ (fun ℓ' a => f (ℓ', a)) := by
  induction p generalizing ℓ with
  | pure _ => simp [evalDraw, evalMean]
  | sample d _ ih =>
      simp only [evalDraw, Draw.mean_bind, evalMean]
      exact d.mean_congr fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [evalDraw, evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none =>
          simp only [Draw.mean_bind]
          exact (O.dist i x).mean_congr fun y _ => ih y _

theorem evalDraw_prob {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) :
    (evalDraw p ℓ).prob (fun x => P x.1 x.2) = evalProb p ℓ P := by
  unfold Draw.prob evalProb
  rw [evalDraw_mean]

/-! ## 3. Total-Work Additivity & Nonnegativity Helpers -/

theorem totalWork_append {O : Oracles} (work : O.Idx → ℝ) (ℓ₁ ℓ₂ : Log O) :
    totalWork work (ℓ₁ ++ ℓ₂) = totalWork work ℓ₁ + totalWork work ℓ₂ := by
  simp [totalWork, List.map_append, List.sum_append]

theorem totalWork_snoc {O : Oracles} (work : O.Idx → ℝ) (ℓ : Log O)
    (i : O.Idx) (x : O.In i) (y : O.Out i) :
    totalWork work (Log.snoc ℓ i x y) = totalWork work ℓ + work i := by
  simp [Log.snoc, totalWork]

theorem totalWork_nonneg {O : Oracles} {work : O.Idx → ℝ}
    (hw : ∀ i, 0 ≤ work i) (ℓ : Log O) : 0 ≤ totalWork work ℓ := by
  induction ℓ with
  | nil => simp [totalWork]
  | cons e _ ih =>
      simp only [totalWork, List.map_cons, List.sum_cons] at ih ⊢
      linarith [hw e.idx]

theorem totalWork_sub_append {O : Oracles} (work : O.Idx → ℝ) (ℓ₁ suf : Log O) :
    totalWork work (ℓ₁ ++ suf) - totalWork work ℓ₁ = totalWork work suf := by
  rw [totalWork_append]; ring

theorem totalWork_indicator_eq_freshCount {O : Oracles} (i : O.Idx) (c : ℝ) (ℓ : Log O) :
    totalWork (fun j => if j = i then c else 0) ℓ = (Log.freshCount i ℓ : ℝ) * c := by
  induction ℓ with
  | nil => simp [totalWork, Log.freshCount]
  | cons e _ ih =>
      simp only [totalWork, List.map_cons, List.sum_cons, Log.freshCount, List.filter_cons] at ih ⊢
      by_cases h : e.idx = i
      · subst h
        simp only [↓reduceIte, decide_true, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
      · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true]
        linarith

/-! ## 4. Identical-Until-Bad Hitting Count, Erasure, Commutation, and Decoupling -/

def hitCount {O : Oracles} (B : Finset (Oracles.Key O)) (ℓ : Log O) : ℝ :=
  (ℓ.map (fun e => if Log.entryKey e ∈ B then (1 : ℝ) else 0)).sum

theorem hitCount_append {O : Oracles} (B : Finset (Oracles.Key O)) (ℓ₁ ℓ₂ : Log O) :
    hitCount B (ℓ₁ ++ ℓ₂) = hitCount B ℓ₁ + hitCount B ℓ₂ := by
  simp [hitCount]

theorem hitCount_snoc {O : Oracles} (B : Finset (Oracles.Key O)) (ℓ : Log O)
    (i : O.Idx) (x : O.In i) (y : O.Out i) :
    hitCount B (Log.snoc ℓ i x y) =
      hitCount B ℓ + if (⟨i, x⟩ : Oracles.Key O) ∈ B then 1 else 0 := by
  simp only [hitCount, Log.snoc, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton, Log.entryKey]
  congr 1

theorem hitCount_nonneg {O : Oracles} (B : Finset (Oracles.Key O)) (ℓ : Log O) :
    0 ≤ hitCount B ℓ := by
  induction ℓ with
  | nil => simp [hitCount]
  | cons _ _ ih =>
      simp only [hitCount, List.map_cons, List.sum_cons] at ih ⊢
      split_ifs <;> linarith

theorem hitCount_empty {O : Oracles} (ℓ : Log O) : hitCount (∅ : Finset (Oracles.Key O)) ℓ = 0 := by
  induction ℓ with
  | nil => simp [hitCount]
  | cons _ _ _ => simp [hitCount]

theorem not_disjoint_le_hitCount {O : Oracles} (B : Finset (Oracles.Key O)) (ℓ : Log O) :
    (if ¬ Disjoint B (Log.keysOf ℓ) then (1 : ℝ) else 0) ≤ hitCount B ℓ := by
  by_cases h : Disjoint B (Log.keysOf ℓ)
  · simp only [h, not_true_eq_false, ↓reduceIte]; exact hitCount_nonneg B ℓ
  · simp only [h, not_false_eq_true, ↓reduceIte]
    rw [Finset.not_disjoint_iff] at h
    rcases h with ⟨k, hkB, hkℓ⟩
    simp only [Log.keysOf, List.mem_toFinset, List.mem_map] at hkℓ
    rcases hkℓ with ⟨e₀, he₀, rfl⟩
    induction ℓ with
    | nil => cases he₀
    | cons e rest ih =>
        have hcons : hitCount B (e :: rest) =
            (if Log.entryKey e ∈ B then (1 : ℝ) else 0) + hitCount B rest := by
          simp [hitCount]
        rw [hcons]
        rcases List.mem_cons.mp he₀ with rfl | hrest
        · simp only [hkB, ↓reduceIte]; linarith [hitCount_nonneg B rest]
        · have := ih hrest
          split_ifs <;> linarith

private theorem abs_sub_le_one_of_unit {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : |a - b| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith

private theorem evalSimMean_unit_bounds {O : Oracles} {α : Type}
    (s : SimAlgo O α) (ℓ : Log O) {g : Log O → α → ℝ}
    (hg0 : ∀ ℓ' a, 0 ≤ g ℓ' a) (hg1 : ∀ ℓ' a, g ℓ' a ≤ 1) :
    0 ≤ evalSimMean s ℓ g ∧ evalSimMean s ℓ g ≤ 1 :=
  ⟨(evalSimMean.const s ℓ 0).symm.trans_le (evalSimMean.mono s ℓ fun _ _ => hg0 _ _),
   (evalSimMean.mono s ℓ fun _ _ => hg1 _ _).trans (evalSimMean.const s ℓ 1).le⟩

private theorem one_le_evalSimMean_hitCount_snoc {O : Oracles} {α : Type}
    (k : SimAlgo O α) (B : Finset (Oracles.Key O)) (ℓ : Log O)
    {i : O.Idx} {x : O.In i} (hmem : (⟨i, x⟩ : Oracles.Key O) ∈ B) (y : O.Out i) :
    (1 : ℝ) ≤ evalSimMean k (Log.snoc ℓ i x y) (fun ℓ' _ => hitCount B ℓ' - hitCount B ℓ) :=
  (evalSimMean.const k _ 1).symm.trans_le <|
    evalSimMean.mono_suffix k (Log.snoc ℓ i x y) fun suf _ => by
      rw [hitCount_append, hitCount_snoc]
      simp only [hmem, ↓reduceIte]
      linarith [hitCount_nonneg B suf]

/-- **Master Identical-Until-Bad Coupling Theorem (`SimAlgo`).** -/
private theorem evalSimMean_identical_until_bad {O : Oracles} {α : Type}
    (q : SimAlgo O α) (B : Finset (Oracles.Key O))
    (g₁ g₂ : Log O → α → ℝ)
    (hg₁0 : ∀ ℓ a, 0 ≤ g₁ ℓ a) (hg₁1 : ∀ ℓ a, g₁ ℓ a ≤ 1)
    (hg₂0 : ∀ ℓ a, 0 ≤ g₂ ℓ a) (hg₂1 : ∀ ℓ a, g₂ ℓ a ≤ 1)
    (Inv : Log O → Log O → Prop)
    (hInv_end : ∀ ℓ₁ ℓ₂ a, Inv ℓ₁ ℓ₂ → g₁ ℓ₁ a = g₂ ℓ₂ a)
    (hInv_snoc : ∀ ℓ₁ ℓ₂ i x y, Inv ℓ₁ ℓ₂ →
      Log.lookup ℓ₁ i x = none → Log.lookup ℓ₂ i x = none →
      Inv (Log.snoc ℓ₁ i x y) (Log.snoc ℓ₂ i x y))
    {ℓ₁ ℓ₂ : Log O} (hagree : Log.AgreeOutside B ℓ₁ ℓ₂)
    (hdisj : Disjoint B (Log.keysOf ℓ₂)) (hinv : Inv ℓ₁ ℓ₂) :
    |evalSimMean q ℓ₁ g₁ - evalSimMean q ℓ₂ g₂| ≤
      evalSimMean q ℓ₂ (fun ℓ₂' _ => hitCount B ℓ₂' - hitCount B ℓ₂) := by
  induction q generalizing ℓ₁ ℓ₂ with
  | pure a =>
      simp only [evalSimMean, hInv_end ℓ₁ ℓ₂ a hinv, sub_self, abs_zero, le_rfl]
  | sample d _ ih =>
      simp only [evalSimMean]
      rw [← d.mean_sub]
      exact (d.abs_mean_le _).trans (d.mean_mono fun b _ => ih b hagree hdisj hinv)
  | query i x k ih =>
      by_cases hmem : (⟨i, x⟩ : Oracles.Key O) ∈ B
      · have hfresh₂ : Log.lookup ℓ₂ i x = none :=
          (Log.lookup_eq_none_iff_not_mem_keys ℓ₂ i x).mpr (Finset.disjoint_left.mp hdisj hmem)
        have ⟨h1, h2⟩ := evalSimMean_unit_bounds (.query i x k) ℓ₁ hg₁0 hg₁1
        have ⟨h3, h4⟩ := evalSimMean_unit_bounds (.query i x k) ℓ₂ hg₂0 hg₂1
        have hbound := abs_sub_le_one_of_unit h1 h2 h3 h4
        have hrhs : (1 : ℝ) ≤ evalSimMean (.query i x k) ℓ₂
            (fun ℓ₂' _ => hitCount B ℓ₂' - hitCount B ℓ₂) := by
          simp only [evalSimMean, hfresh₂]
          exact ((O.dist i x).mean_const 1).symm.trans_le
            ((O.dist i x).mean_mono fun y _ => one_le_evalSimMean_hitCount_snoc (k y) B ℓ₂ hmem y)
        linarith
      · have hlook_eq := hagree i x hmem
        cases hlook₂ : Log.lookup ℓ₂ i x with
        | some y =>
            have hlook₁ : Log.lookup ℓ₁ i x = some y := hlook_eq.trans hlook₂
            simp only [evalSimMean, hlook₁, hlook₂]
            exact ih y hagree hdisj hinv
        | none =>
            have hlook₁ : Log.lookup ℓ₁ i x = none := hlook_eq.trans hlook₂
            have hhit_eq : ∀ y, hitCount B (Log.snoc ℓ₂ i x y) = hitCount B ℓ₂ := fun y => by
              rw [hitCount_snoc]; simp [hmem]
            simp only [evalSimMean, hlook₁, hlook₂]
            rw [← (O.dist i x).mean_sub]
            refine ((O.dist i x).abs_mean_le _).trans ((O.dist i x).mean_mono fun y _ => ?_)
            have hdisj' : Disjoint B (Log.keysOf (Log.snoc ℓ₂ i x y)) := by
              rw [Log.keysOf_snoc]; exact Finset.disjoint_insert_right.mpr ⟨hmem, hdisj⟩
            simpa only [hhit_eq y] using
              ih y (Log.agreeOutside_snoc hagree hmem hlook₂ y) hdisj'
                (hInv_snoc ℓ₁ ℓ₂ i x y hinv hlook₁ hlook₂)
  | program i x y k ih =>
      by_cases hmem : (⟨i, x⟩ : Oracles.Key O) ∈ B
      · have hfresh₂ : Log.lookup ℓ₂ i x = none :=
          (Log.lookup_eq_none_iff_not_mem_keys ℓ₂ i x).mpr (Finset.disjoint_left.mp hdisj hmem)
        have ⟨h1, h2⟩ := evalSimMean_unit_bounds (.program i x y k) ℓ₁ hg₁0 hg₁1
        have ⟨h3, h4⟩ := evalSimMean_unit_bounds (.program i x y k) ℓ₂ hg₂0 hg₂1
        have hbound := abs_sub_le_one_of_unit h1 h2 h3 h4
        have hrhs : (1 : ℝ) ≤ evalSimMean (.program i x y k) ℓ₂
            (fun ℓ₂' _ => hitCount B ℓ₂' - hitCount B ℓ₂) := by
          simp only [evalSimMean, hfresh₂]
          exact one_le_evalSimMean_hitCount_snoc k B ℓ₂ hmem y
        linarith
      · have hlook_eq := hagree i x hmem
        cases hlook₂ : Log.lookup ℓ₂ i x with
        | some _ =>
            simp only [evalSimMean, hlook_eq, hlook₂]
            exact ih hagree hdisj hinv
        | none =>
            have hlook₁ : Log.lookup ℓ₁ i x = none := hlook_eq.trans hlook₂
            have hhit_eq : hitCount B (Log.snoc ℓ₂ i x y) = hitCount B ℓ₂ := by
              rw [hitCount_snoc]; simp [hmem]
            simp only [evalSimMean, hlook₁, hlook₂]
            have hdisj' : Disjoint B (Log.keysOf (Log.snoc ℓ₂ i x y)) := by
              rw [Log.keysOf_snoc]; exact Finset.disjoint_insert_right.mpr ⟨hmem, hdisj⟩
            simpa only [hhit_eq] using
              ih (Log.agreeOutside_snoc hagree hmem hlook₂ y) hdisj'
                (hInv_snoc ℓ₁ ℓ₂ i x y hinv hlook₁ hlook₂)

/-- **Identical-Until-Bad Hidden-Log Bound (`SimAlgo`):** -/
theorem evalSimProb_sub_le_hitCount {O : Oracles} {α : Type}
    (D : SimAlgo O α) (B : Finset (Oracles.Key O)) {ℓ₁ ℓ₂ : Log O}
    (hagree : Log.AgreeOutside B ℓ₁ ℓ₂) (hdisj : Disjoint B (Log.keysOf ℓ₂))
    (P : α → Prop) :
    |evalSimProb D ℓ₁ (fun _ a => P a) - evalSimProb D ℓ₂ (fun _ a => P a)| ≤
      evalSimMean D ℓ₂ (fun ℓ₂' _ => hitCount B ℓ₂' - hitCount B ℓ₂) :=
  evalSimMean_identical_until_bad D B
    (fun _ a => if P a then 1 else 0) (fun _ a => if P a then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
    (fun _ _ => True) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => trivial)
    hagree hdisj trivial

/-- **Identical-Until-Bad Hidden-Log Bound (`PAlgo`):** -/
theorem evalProb_sub_le_hitCount {O : Oracles} {α : Type}
    (D : PAlgo O α) (B : Finset (Oracles.Key O)) {ℓ₁ ℓ₂ : Log O}
    (hagree : Log.AgreeOutside B ℓ₁ ℓ₂) (hdisj : Disjoint B (Log.keysOf ℓ₂))
    (P : α → Prop) :
    |evalProb D ℓ₁ (fun _ a => P a) - evalProb D ℓ₂ (fun _ a => P a)| ≤
      evalMean D ℓ₂ (fun ℓ₂' _ => hitCount B ℓ₂' - hitCount B ℓ₂) := by
  simpa only [evalSimProb_ofPAlgo, evalSimMean.ofPAlgo_eq] using
    evalSimProb_sub_le_hitCount (SimAlgo.ofPAlgo D) B hagree hdisj P

theorem evalSimMean_agreeOutside_empty {O : Oracles} {α : Type}
    (D : SimAlgo O α) {ℓ₁ ℓ₂ : Log O} (hagree : Log.AgreeOutside ∅ ℓ₁ ℓ₂)
    (g : Log O → α → ℝ) (hginv : ∀ ℓa ℓb a, Log.AgreeOutside ∅ ℓa ℓb → g ℓa a = g ℓb a) :
    evalSimMean D ℓ₁ g = evalSimMean D ℓ₂ g := by
  induction D generalizing ℓ₁ ℓ₂ with
  | pure a => exact hginv ℓ₁ ℓ₂ a hagree
  | sample d _ ih => exact d.mean_congr fun b _ => ih b hagree
  | query i x _ ih =>
      have hl := hagree i x (by simp)
      cases h2 : Log.lookup ℓ₂ i x with
      | some y =>
          simp only [evalSimMean, hl.trans h2, h2]
          exact ih y hagree
      | none =>
          simp only [evalSimMean, hl.trans h2, h2]
          exact (O.dist i x).mean_congr fun y _ => ih y (Log.agreeOutside_snoc hagree (by simp) h2 y)
  | program i x y _ ih =>
      have hl := hagree i x (by simp)
      cases h2 : Log.lookup ℓ₂ i x with
      | some _ => simp only [evalSimMean, hl, h2]; exact ih hagree
      | none =>
          simp only [evalSimMean, hl.trans h2, h2]
          exact ih (Log.agreeOutside_snoc hagree (by simp) h2 y)

theorem evalSimProb_agreeOutside_empty {O : Oracles} {α : Type}
    (D : SimAlgo O α) {ℓ₁ ℓ₂ : Log O} (hagree : Log.AgreeOutside ∅ ℓ₁ ℓ₂) (P : α → Prop) :
    evalSimProb D ℓ₁ (fun _ a => P a) = evalSimProb D ℓ₂ (fun _ a => P a) :=
  evalSimMean_agreeOutside_empty D hagree (fun _ a => if P a then 1 else 0) (fun _ _ _ _ => rfl)

theorem evalProb_agreeOutside_empty {O : Oracles} {α : Type}
    (D : PAlgo O α) {ℓ₁ ℓ₂ : Log O} (hagree : Log.AgreeOutside ∅ ℓ₁ ℓ₂) (P : α → Prop) :
    evalProb D ℓ₁ (fun _ a => P a) = evalProb D ℓ₂ (fun _ a => P a) := by
  simpa only [evalSimProb_ofPAlgo] using evalSimProb_agreeOutside_empty (SimAlgo.ofPAlgo D) hagree P

theorem draw_mean_hitCount_le {O : Oracles} {Ω : Type*}
    (d : Draw Ω) (B : Ω → Finset (Oracles.Key O)) (ε : O.Idx → ℝ)
    (hguess : ∀ (i : O.Idx) (x : O.In i), d.prob (fun u => (⟨i, x⟩ : Oracles.Key O) ∈ B u) ≤ ε i)
    (suf : Log O) :
    d.mean (fun u => hitCount (B u) suf) ≤ totalWork ε suf := by
  induction suf with
  | nil => simp [hitCount, totalWork]
  | cons e _ ih =>
      simp only [hitCount, totalWork, List.map_cons, List.sum_cons] at ih ⊢
      rw [d.mean_add]
      have hhead : d.mean (fun u => if Log.entryKey e ∈ B u then (1 : ℝ) else 0) ≤ ε e.idx :=
        (d.mean_congr fun u _ => by
          by_cases h : (⟨e.idx, e.input⟩ : Oracles.Key O) ∈ B u <;>
            simp [Log.entryKey, h]).trans_le (hguess e.idx e.input)
      linarith

/-- **Hidden-Log Erasure Theorem (`PAlgo`).** -/
theorem hiddenLog_erasure_le {O : Oracles} {Ω α : Type}
    (d : Draw Ω) (ℓ_hid : Ω → Log O) (ε : O.Idx → ℝ)
    (hguess : ∀ (i : O.Idx) (x : O.In i),
      d.prob (fun u => (⟨i, x⟩ : Oracles.Key O) ∈ Log.keysOf (ℓ_hid u)) ≤ ε i)
    (ℓ_pub : Log O) (D : PAlgo O α) (P : α → Prop) :
    |d.mean (fun u => evalProb D (ℓ_pub ++ ℓ_hid u) (fun _ a => P a)) -
      evalProb D ℓ_pub (fun _ a => P a)| ≤
      evalMean D ℓ_pub (fun ℓ' _ => totalWork ε ℓ' - totalWork ε ℓ_pub) := by
  let B : Ω → Finset (Oracles.Key O) := fun u => Log.keysOf (ℓ_hid u) \ Log.keysOf ℓ_pub
  have hB_guess : ∀ (i : O.Idx) (x : O.In i),
      d.prob (fun u => (⟨i, x⟩ : Oracles.Key O) ∈ B u) ≤ ε i := fun i x =>
    (d.mean_mono fun u _ => by
      by_cases h : (⟨i, x⟩ : Oracles.Key O) ∈ B u
      · have h' : (⟨i, x⟩ : Oracles.Key O) ∈ Log.keysOf (ℓ_hid u) := (Finset.mem_sdiff.mp h).1
        simp [h, h']
      · simp only [h, ↓reduceIte]; split_ifs <;> norm_num).trans (hguess i x)
  calc
    |d.mean (fun u => evalProb D (ℓ_pub ++ ℓ_hid u) (fun _ a => P a)) -
        evalProb D ℓ_pub (fun _ a => P a)|
      = |d.mean (fun u => evalProb D (ℓ_pub ++ ℓ_hid u) (fun _ a => P a) -
          evalProb D ℓ_pub (fun _ a => P a))| := by
        rw [d.mean_sub, d.mean_const]
    _ ≤ d.mean (fun u => |evalProb D (ℓ_pub ++ ℓ_hid u) (fun _ a => P a) -
          evalProb D ℓ_pub (fun _ a => P a)|) := d.abs_mean_le _
    _ ≤ d.mean (fun u => evalMean D ℓ_pub (fun ℓ' _ => hitCount (B u) ℓ' - hitCount (B u) ℓ_pub)) :=
        d.mean_mono fun u _ =>
          evalProb_sub_le_hitCount D (B u) (Log.agreeOutside_append_sdiff ℓ_pub (ℓ_hid u))
            sdiff_disjoint P
    _ = evalMean D ℓ_pub (fun ℓ' _ => d.mean (fun u => hitCount (B u) ℓ' - hitCount (B u) ℓ_pub)) :=
        draw_mean_evalMean_comm d D ℓ_pub _
    _ ≤ evalMean D ℓ_pub (fun ℓ' _ => totalWork ε ℓ' - totalWork ε ℓ_pub) :=
        evalMean.mono_suffix D ℓ_pub fun suf _ => by
          have hsub : ∀ u, hitCount (B u) (ℓ_pub ++ suf) - hitCount (B u) ℓ_pub =
              hitCount (B u) suf := fun u => by rw [hitCount_append]; ring
          simp only [hsub, totalWork_sub_append]
          exact draw_mean_hitCount_le d B ε hB_guess suf

/-- **Hidden-Log Commutation Theorem (`SimAlgo`).** -/
theorem evalSimMean_commute_hidden {O : Oracles} {α : Type}
    (q : SimAlgo O α) (g : Log O → α → ℝ)
    (hg0 : ∀ ℓ a, 0 ≤ g ℓ a) (hg1 : ∀ ℓ a, g ℓ a ≤ 1)
    (hginv : ∀ ℓ₁ ℓ₂ a, Log.AgreeOutside ∅ ℓ₁ ℓ₂ → g ℓ₁ a = g ℓ₂ a)
    (ℓ₁ ℓ_hid : Log O) :
    |evalSimMean q (ℓ₁ ++ ℓ_hid) g - evalSimMean q ℓ₁ (fun ℓ₂ a => g (ℓ₂ ++ ℓ_hid) a)| ≤
      evalSimMean q ℓ₁ (fun ℓ₂ _ =>
        hitCount (Log.keysOf ℓ_hid \ Log.keysOf ℓ₁) ℓ₂ -
        hitCount (Log.keysOf ℓ_hid \ Log.keysOf ℓ₁) ℓ₁) :=
  evalSimMean_identical_until_bad q (Log.keysOf ℓ_hid \ Log.keysOf ℓ₁)
    g (fun ℓ₂ a => g (ℓ₂ ++ ℓ_hid) a) hg0 hg1 (fun _ _ => hg0 _ _) (fun _ _ => hg1 _ _)
    (fun ℓ_a ℓ_b => Log.AgreeOutside ∅ ℓ_a (ℓ_b ++ ℓ_hid))
    (fun _ _ a hcat => hginv _ _ a hcat)
    (fun _ _ _ _ y hcat hla hlb => Log.agreeOutside_empty_snoc_append hcat hla hlb y)
    (Log.agreeOutside_append_sdiff ℓ₁ ℓ_hid) sdiff_disjoint (fun _ _ _ => rfl)

/-- **Hidden-Log Commutation Theorem (`PAlgo`).** -/
theorem evalMean_commute_hidden {O : Oracles} {α : Type}
    (q : PAlgo O α) (g : Log O → α → ℝ)
    (hg0 : ∀ ℓ a, 0 ≤ g ℓ a) (hg1 : ∀ ℓ a, g ℓ a ≤ 1)
    (hginv : ∀ ℓ₁ ℓ₂ a, Log.AgreeOutside ∅ ℓ₁ ℓ₂ → g ℓ₁ a = g ℓ₂ a)
    (ℓ₁ ℓ_hid : Log O) :
    |evalMean q (ℓ₁ ++ ℓ_hid) g - evalMean q ℓ₁ (fun ℓ₂ a => g (ℓ₂ ++ ℓ_hid) a)| ≤
      evalMean q ℓ₁ (fun ℓ₂ _ =>
        hitCount (Log.keysOf ℓ_hid \ Log.keysOf ℓ₁) ℓ₂ -
        hitCount (Log.keysOf ℓ_hid \ Log.keysOf ℓ₁) ℓ₁) := by
  simpa only [evalSimMean.ofPAlgo_eq] using
    evalSimMean_commute_hidden (SimAlgo.ofPAlgo q) g hg0 hg1 hginv ℓ₁ ℓ_hid

theorem evalSimProb_commute_hidden {O : Oracles} {α β : Type}
    (q : PAlgo O α) (C : α → SimAlgo O β) (ℓ₁ ℓ_hid : Log O) (P : β → Prop) :
    |evalSimProb (SimAlgo.ofPAlgo q >>= C) (ℓ₁ ++ ℓ_hid) (fun _ b => P b) -
      evalMean q ℓ₁ (fun ℓ₂ a => evalSimProb (C a) (ℓ₂ ++ ℓ_hid) (fun _ b => P b))| ≤
      evalMean q ℓ₁ (fun ℓ₂ _ =>
        hitCount (Log.keysOf ℓ_hid \ Log.keysOf ℓ₁) ℓ₂ -
        hitCount (Log.keysOf ℓ_hid \ Log.keysOf ℓ₁) ℓ₁) := by
  rw [evalSimProb_bind, evalSimMean.ofPAlgo_eq]
  exact evalMean_commute_hidden q (fun ℓ a => evalSimProb (C a) ℓ (fun _ b => P b))
    (fun _ _ => evalSimProb_nonneg _ _ _) (fun _ _ => evalSimProb_le_one _ _ _)
    (fun _ _ a h => evalSimProb_agreeOutside_empty (C a) h P) ℓ₁ ℓ_hid

theorem evalProb_commute_hidden {O : Oracles} {α β : Type}
    (q : PAlgo O α) (C : α → PAlgo O β) (ℓ₁ ℓ_hid : Log O) (P : β → Prop) :
    |evalProb (q >>= C) (ℓ₁ ++ ℓ_hid) (fun _ b => P b) -
      evalMean q ℓ₁ (fun ℓ₂ a => evalProb (C a) (ℓ₂ ++ ℓ_hid) (fun _ b => P b))| ≤
      evalMean q ℓ₁ (fun ℓ₂ _ =>
        hitCount (Log.keysOf ℓ_hid \ Log.keysOf ℓ₁) ℓ₂ -
        hitCount (Log.keysOf ℓ_hid \ Log.keysOf ℓ₁) ℓ₁) := by
  rw [evalProb_bind]
  exact evalMean_commute_hidden q (fun ℓ a => evalProb (C a) ℓ (fun _ b => P b))
    (fun _ _ => evalProb_nonneg _ _ _) (fun _ _ => evalProb_le_one _ _ _)
    (fun _ _ a h => evalProb_agreeOutside_empty (C a) h P) ℓ₁ ℓ_hid

private theorem evalMean_decouple_aux {O : Oracles} {α : Type}
    (p : PAlgo O α) (g : Log O → α → ℝ)
    (hg0 : ∀ ℓ a, 0 ≤ g ℓ a) (hg1 : ∀ ℓ a, g ℓ a ≤ 1)
    (ℓ₀ : Log O) {ℓ_cur : Log O} (hdisj : Disjoint (Log.keysOf ℓ_cur) (Log.keysOf ℓ₀)) :
    |evalMean p (ℓ₀ ++ ℓ_cur) g - evalMean p ℓ_cur (fun ℓ_p a => g (ℓ₀ ++ ℓ_p) a)| ≤
      evalProb p ℓ_cur (fun ℓ_p _ => ¬ Disjoint (Log.keysOf ℓ_p) (Log.keysOf ℓ₀)) := by
  induction p generalizing ℓ_cur with
  | pure a =>
      simp only [evalMean, sub_self, abs_zero]
      exact evalProb_nonneg (.pure a) ℓ_cur _
  | sample d _ ih =>
      simp only [evalMean, evalProb]
      rw [← d.mean_sub]
      exact (d.abs_mean_le _).trans (d.mean_mono fun c _ => ih c hdisj)
  | query i x k ih =>
      cases hcur : Log.lookup ℓ_cur i x with
      | some y =>
          have hmem_cur : (⟨i, x⟩ : Oracles.Key O) ∈ Log.keysOf ℓ_cur := by
            by_contra hnot
            exact Option.some_ne_none y (hcur.symm.trans
              ((Log.lookup_eq_none_iff_not_mem_keys ℓ_cur i x).mpr hnot))
          have hlook_cat : Log.lookup (ℓ₀ ++ ℓ_cur) i x = some y := by
            rw [Log.lookup_append_of_not_mem (Finset.disjoint_left.mp hdisj hmem_cur), hcur]
          simp only [evalProb, evalMean, hlook_cat, hcur]
          exact ih y hdisj
      | none =>
          by_cases hmem₀ : (⟨i, x⟩ : Oracles.Key O) ∈ Log.keysOf ℓ₀
          · have ⟨h1, h2⟩ := evalSimMean_unit_bounds (SimAlgo.ofPAlgo (.query i x k)) (ℓ₀ ++ ℓ_cur)
              (g := g) hg0 hg1
            have ⟨h3, h4⟩ := evalSimMean_unit_bounds (SimAlgo.ofPAlgo (.query i x k)) ℓ_cur
              (g := fun ℓ_p a => g (ℓ₀ ++ ℓ_p) a) (fun _ _ => hg0 _ _) (fun _ _ => hg1 _ _)
            simp only [evalSimMean.ofPAlgo_eq] at h1 h2 h3 h4
            have hbound := abs_sub_le_one_of_unit h1 h2 h3 h4
            have hrhs : (1 : ℝ) ≤ evalProb (.query i x k) ℓ_cur
                (fun ℓ_p _ => ¬ Disjoint (Log.keysOf ℓ_p) (Log.keysOf ℓ₀)) := by
              unfold evalProb; simp only [evalMean, hcur]
              exact ((O.dist i x).mean_const 1).symm.trans_le <|
                (O.dist i x).mean_mono fun y _ =>
                  (evalMean.const _ _ 1).symm.trans_le <|
                    evalMean.mono_suffix (k y) (Log.snoc ℓ_cur i x y) fun suf _ => by
                      have hnd : ¬ Disjoint (Log.keysOf (Log.snoc ℓ_cur i x y ++ suf)) (Log.keysOf ℓ₀) :=
                        fun hd => Finset.disjoint_left.mp hd
                          (by rw [Log.keysOf_append, Log.keysOf_snoc]
                              exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)) hmem₀
                      simp [hnd]
            linarith
          · have hlook_cat : Log.lookup (ℓ₀ ++ ℓ_cur) i x = none := by
              rw [Log.lookup_append_of_not_mem hmem₀, hcur]
            have hsnoc_cat : ∀ y, Log.snoc (ℓ₀ ++ ℓ_cur) i x y = ℓ₀ ++ Log.snoc ℓ_cur i x y :=
              fun _ => by simp [Log.snoc]
            simp only [evalProb, evalMean, hlook_cat, hcur, hsnoc_cat]
            rw [← (O.dist i x).mean_sub]
            refine ((O.dist i x).abs_mean_le _).trans ((O.dist i x).mean_mono fun y _ => ?_)
            exact ih y (by rw [Log.keysOf_snoc]; exact Finset.disjoint_insert_left.mpr ⟨hmem₀, hdisj⟩)

theorem evalMean_decouple {O : Oracles} {α : Type}
    (p : PAlgo O α) (g : Log O → α → ℝ)
    (hg0 : ∀ ℓ a, 0 ≤ g ℓ a) (hg1 : ∀ ℓ a, g ℓ a ≤ 1)
    (ℓ₀ : Log O) :
    |evalMean p ℓ₀ g - evalMean p [] (fun ℓ_p a => g (ℓ₀ ++ ℓ_p) a)| ≤
      evalProb p [] (fun ℓ_p _ => ¬ Disjoint (Log.keysOf ℓ_p) (Log.keysOf ℓ₀)) := by
  simpa using evalMean_decouple_aux p g hg0 hg1 ℓ₀ (ℓ_cur := []) (by simp [Log.keysOf])

theorem evalProb_bind_decouple {O : Oracles} {α β : Type}
    (p : PAlgo O α) (C : α → PAlgo O β) (ℓ₀ : Log O) (P : β → Prop) :
    |evalProb (p >>= C) ℓ₀ (fun _ b => P b) -
      evalMean p [] (fun ℓ_p a => evalProb (C a) (ℓ₀ ++ ℓ_p) (fun _ b => P b))| ≤
      evalProb p [] (fun ℓ_p _ => ¬ Disjoint (Log.keysOf ℓ_p) (Log.keysOf ℓ₀)) := by
  rw [evalProb_bind]
  exact evalMean_decouple p (fun ℓ a => evalProb (C a) ℓ (fun _ b => P b))
    (fun _ _ => evalProb_nonneg _ _ _) (fun _ _ => evalProb_le_one _ _ _) ℓ₀

theorem evalSimProb_bind_decouple {O : Oracles} {α β : Type}
    (p : PAlgo O α) (C : α → SimAlgo O β) (ℓ₀ : Log O) (P : β → Prop) :
    |evalSimProb (SimAlgo.ofPAlgo p >>= C) ℓ₀ (fun _ b => P b) -
      evalMean p [] (fun ℓ_p a => evalSimProb (C a) (ℓ₀ ++ ℓ_p) (fun _ b => P b))| ≤
      evalProb p [] (fun ℓ_p _ => ¬ Disjoint (Log.keysOf ℓ_p) (Log.keysOf ℓ₀)) := by
  rw [evalSimProb_bind, evalSimMean.ofPAlgo_eq]
  exact evalMean_decouple p (fun ℓ a => evalSimProb (C a) ℓ (fun _ b => P b))
    (fun _ _ => evalSimProb_nonneg _ _ _) (fun _ _ => evalSimProb_le_one _ _ _) ℓ₀

theorem evalSimMean_congr_onlyIdx {O : Oracles} {α : Type}
    {P : O.Idx → Prop} {s : SimAlgo O α} (hs : s.OnlyIdx P) (ℓ : Log O)
    {f g : Log O → α → ℝ}
    (h : ∀ suf a, (∀ e ∈ suf, P e.idx) → f (ℓ ++ suf) a = g (ℓ ++ suf) a) :
    evalSimMean s ℓ f = evalSimMean s ℓ g := by
  induction s generalizing ℓ with
  | pure a => simpa [evalSimMean] using h [] a (by simp)
  | sample d _ ih => exact d.mean_congr fun b _ => ih b (hs b) ℓ h
  | query i x _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y (hs.2 y) ℓ h
      | none =>
          refine (O.dist i x).mean_congr fun y _ => ih y (hs.2 y) (Log.snoc ℓ i x y) fun suf a hsuf => ?_
          simpa [Log.snoc, List.append_assoc] using h ([Entry.mk i x y] ++ suf) a fun e he => by
            rcases List.mem_cons.mp he with rfl | he'; exact hs.1; exact hsuf e he'
  | program i x y _ ih =>
      simp only [evalSimMean]
      cases Log.lookup ℓ i x with
      | some _ => exact ih hs.2 ℓ h
      | none =>
          refine ih hs.2 (Log.snoc ℓ i x y) fun suf a hsuf => ?_
          simpa [Log.snoc, List.append_assoc] using h ([Entry.mk i x y] ++ suf) a fun e he => by
            rcases List.mem_cons.mp he with rfl | he'; exact hs.1; exact hsuf e he'

theorem evalSimMean_commute_hidden_of_onlyIdx {O : Oracles} {α : Type}
    {P : O.Idx → Prop} {s : SimAlgo O α} (hs : s.OnlyIdx P)
    (g : Log O → α → ℝ)
    (hginv : ∀ ℓ₁ ℓ₂ a, Log.AgreeOutside ∅ ℓ₁ ℓ₂ → g ℓ₁ a = g ℓ₂ a)
    (ℓ₁ ℓ_hid : Log O) (hdisj : ∀ e ∈ ℓ_hid, ¬ P e.idx) :
    evalSimMean s (ℓ₁ ++ ℓ_hid) g = evalSimMean s ℓ₁ (fun ℓ₂ a => g (ℓ₂ ++ ℓ_hid) a) := by
  have hP_snoc : ∀ {ℓ_a ℓ_b : Log O} {i : O.Idx} {x : O.In i} (y : O.Out i),
      (∀ j k', P j → Log.lookup ℓ_a j k' = Log.lookup ℓ_b j k') →
      Log.lookup ℓ_a i x = none → Log.lookup ℓ_b i x = none →
      ∀ j k', P j → Log.lookup (Log.snoc ℓ_a i x y) j k' = Log.lookup (Log.snoc ℓ_b i x y) j k' := by
    intro ℓ_a ℓ_b i x y hP hla hlb j k' hPj
    by_cases heq : (⟨i, x⟩ : Oracles.Key O) = ⟨j, k'⟩
    · cases heq; rw [Log.lookup_snoc_of_none y hla, Log.lookup_snoc_of_none y hlb]
    · rw [Log.lookup_snoc_ne heq, Log.lookup_snoc_ne heq]; exact hP j k' hPj
  have haux : ∀ {ℓ_a ℓ_b : Log O},
      (∀ i x, P i → Log.lookup ℓ_a i x = Log.lookup ℓ_b i x) →
      Log.AgreeOutside ∅ ℓ_a (ℓ_b ++ ℓ_hid) →
      evalSimMean s ℓ_a g = evalSimMean s ℓ_b (fun ℓ₂ a => g (ℓ₂ ++ ℓ_hid) a) := by
    induction s with
    | pure a => intro _ _ _ hcat; exact hginv _ _ a hcat
    | sample d _ ih => intro _ _ hP hcat; exact d.mean_congr fun b _ => ih b (hs b) hP hcat
    | query i x _ ih =>
        intro ℓ_a ℓ_b hP hcat
        have hlook_eq := hP i x hs.1
        cases hlook_b : Log.lookup ℓ_b i x with
        | some y =>
            simp only [evalSimMean, hlook_eq.trans hlook_b, hlook_b]
            exact ih y (hs.2 y) hP hcat
        | none =>
            have hlook_a : Log.lookup ℓ_a i x = none := hlook_eq.trans hlook_b
            simp only [evalSimMean, hlook_a, hlook_b]
            exact (O.dist i x).mean_congr fun y _ =>
              ih y (hs.2 y) (hP_snoc y hP hlook_a hlook_b)
                (Log.agreeOutside_empty_snoc_append hcat hlook_a hlook_b y)
    | program i x y _ ih =>
        intro ℓ_a ℓ_b hP hcat
        have hlook_eq := hP i x hs.1
        cases hlook_b : Log.lookup ℓ_b i x with
        | some _ =>
            simp only [evalSimMean, hlook_eq, hlook_b]
            exact ih hs.2 hP hcat
        | none =>
            have hlook_a : Log.lookup ℓ_a i x = none := hlook_eq.trans hlook_b
            simp only [evalSimMean, hlook_a, hlook_b]
            exact ih hs.2 (hP_snoc y hP hlook_a hlook_b)
              (Log.agreeOutside_empty_snoc_append hcat hlook_a hlook_b y)
  refine haux (fun i x hPi => ?_) (fun _ _ _ => rfl)
  cases hl : Log.lookup ℓ₁ i x with
  | some _ => exact Log.lookup_append_of_some hl
  | none =>
      rw [Log.lookup_append_of_not_mem ((Log.lookup_eq_none_iff_not_mem_keys ℓ₁ i x).mp hl)]
      refine (Log.lookup_eq_none_iff_not_mem_keys ℓ_hid i x).mpr fun hmem => ?_
      simp only [Log.keysOf, List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨e, he, hkey⟩
      have hi : e.idx = i := congrArg Sigma.fst hkey
      exact hdisj e he (hi ▸ hPi)

/-! ## 5. Fiat–Shamir Query-to-Program Swap & Exact Zero-Error PoW Grinding Simulation -/

theorem evalSimMean_query_eq_sample_program_of_fresh {O : Oracles} {α : Type}
    (i : O.Idx) (x : O.In i) (k : O.Out i → SimAlgo O α) (ℓ : Log O)
    (hfresh : Log.lookup ℓ i x = none) (f : Log O → α → ℝ) :
    evalSimMean (.query i x k) ℓ f =
      evalSimMean (.sample (O.dist i x) (fun y => .program i x y (k y))) ℓ f := by
  simp only [evalSimMean, hfresh]

theorem evalSimProb_query_sub_sample_program_le {O : Oracles} {α : Type}
    (i : O.Idx) (x : O.In i) (k : O.Out i → SimAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) :
    |evalSimProb (.query i x k) ℓ P -
      evalSimProb (.sample (O.dist i x) (fun y => .program i x y (k y))) ℓ P| ≤
      if (⟨i, x⟩ : Oracles.Key O) ∈ Log.keysOf ℓ then 1 else 0 := by
  by_cases hmem : (⟨i, x⟩ : Oracles.Key O) ∈ Log.keysOf ℓ
  · simp only [hmem, ↓reduceIte]
    exact abs_evalSimProb_sub_le_one _ _ _ _ _ _
  · simp only [hmem, ↓reduceIte]
    have hfresh := (Log.lookup_eq_none_iff_not_mem_keys ℓ i x).mpr hmem
    unfold evalSimProb
    rw [evalSimMean_query_eq_sample_program_of_fresh i x k ℓ hfresh]
    simp

theorem draw_key_mem_log_le {O : Oracles} {Ω : Type*} (d : Draw Ω)
    (i : O.Idx) (keyOf : Ω → O.In i) (pKey : ℝ)
    (hp : ∀ x₀ : O.In i, d.prob (fun ω => keyOf ω = x₀) ≤ pKey)
    (ℓ : Log O) :
    d.prob (fun ω => (⟨i, keyOf ω⟩ : Oracles.Key O) ∈ Log.keysOf ℓ) ≤
      (Log.freshCount i ℓ : ℝ) * pKey := by
  induction ℓ with
  | nil => simp [Log.keysOf, Log.freshCount, Draw.prob]
  | cons e rest ih =>
      rcases e with ⟨j, x', y'⟩
      by_cases hj : j = i
      · subst hj
        have hstep : d.prob (fun ω => (⟨j, keyOf ω⟩ : Oracles.Key O) ∈
              Log.keysOf (Entry.mk j x' y' :: rest)) ≤
            d.prob (fun ω => keyOf ω = x') +
            d.prob (fun ω => (⟨j, keyOf ω⟩ : Oracles.Key O) ∈ Log.keysOf rest) := by
          unfold Draw.prob
          rw [← d.mean_add]
          apply d.mean_mono
          intro ω _
          by_cases h1 : keyOf ω = x'
          · simp only [Log.keysOf, h1]
            split_ifs <;> norm_num
          · simp [Log.keysOf, Log.entryKey, h1]
        have hfc : (Log.freshCount j (Entry.mk j x' y' :: rest) : ℝ) =
            (Log.freshCount j rest : ℝ) + 1 := by
          simp [Log.freshCount]
        rw [hfc]
        linarith [hp x', ih]
      · have hneq : ∀ ω, (⟨i, keyOf ω⟩ : Oracles.Key O) ≠ ⟨j, x'⟩ := fun _ heq =>
          hj (congrArg Sigma.fst heq).symm
        have heq_prob : d.prob (fun ω => (⟨i, keyOf ω⟩ : Oracles.Key O) ∈
              Log.keysOf (Entry.mk j x' y' :: rest)) =
            d.prob (fun ω => (⟨i, keyOf ω⟩ : Oracles.Key O) ∈ Log.keysOf rest) := by
          unfold Draw.prob
          apply d.mean_congr
          intro ω _
          simp [Log.keysOf, Log.entryKey, hneq ω]
        have hfc : Log.freshCount i (Entry.mk j x' y' :: rest) = Log.freshCount i rest := by
          simp [Log.freshCount, hj]
        rw [heq_prob, hfc]
        exact ih

/-- **Randomized-Key Fiat–Shamir Programming Swap:**
when `keyOf u` has min-entropy `≤ pKey`, swapping `call i (keyOf u)` for sampling `y ~ O.dist i (keyOf u)`
and patching `(i, keyOf u) ↦ y` costs at most `freshCount i ℓ₀ * pKey`. -/
theorem fs_query_to_program_le {O : Oracles} {Ω α : Type}
    (d : Draw Ω) (i : O.Idx) (keyOf : Ω → O.In i)
    (pKey : ℝ) (hp : ∀ x₀ : O.In i, d.prob (fun u => keyOf u = x₀) ≤ pKey)
    (K : Ω → O.Out i → SimAlgo O α) (ℓ₀ : Log O) (P : Log O → α → Prop) :
    |evalSimProb (SimAlgo.draw d >>= fun u => SimAlgo.call i (keyOf u) >>= K u) ℓ₀ P -
      evalSimProb (SimAlgo.draw d >>= fun u =>
        SimAlgo.draw (O.dist i (keyOf u)) >>= fun y =>
          SimAlgo.patch i (keyOf u) y >>= fun _ => K u y) ℓ₀ P| ≤
      (Log.freshCount i ℓ₀ : ℝ) * pKey := by
  have h1 : evalSimProb (SimAlgo.draw d >>= fun u => SimAlgo.call i (keyOf u) >>= K u) ℓ₀ P =
      d.mean (fun u => evalSimProb (.query i (keyOf u) (K u)) ℓ₀ P) := by
    simp [evalSimProb, SimAlgo.draw, SimAlgo.call, Bind.bind, SimAlgo.bind, evalSimMean]
  have h2 : evalSimProb (SimAlgo.draw d >>= fun u =>
        SimAlgo.draw (O.dist i (keyOf u)) >>= fun y =>
          SimAlgo.patch i (keyOf u) y >>= fun _ => K u y) ℓ₀ P =
      d.mean (fun u => evalSimProb (.sample (O.dist i (keyOf u))
        (fun y => .program i (keyOf u) y (K u y))) ℓ₀ P) := by
    simp [evalSimProb, SimAlgo.draw, SimAlgo.patch, Bind.bind, SimAlgo.bind, evalSimMean]
  rw [h1, h2, ← d.mean_sub]
  calc
    _ ≤ d.mean (fun u => |evalSimProb (.query i (keyOf u) (K u)) ℓ₀ P -
          evalSimProb (.sample (O.dist i (keyOf u)) (fun y => .program i (keyOf u) y (K u y))) ℓ₀ P|) :=
        d.abs_mean_le _
    _ ≤ d.prob (fun u => (⟨i, keyOf u⟩ : Oracles.Key O) ∈ Log.keysOf ℓ₀) :=
        d.mean_mono fun u _ => by convert evalSimProb_query_sub_sample_program_le i (keyOf u) (K u) ℓ₀ P
    _ ≤ (Log.freshCount i ℓ₀ : ℝ) * pKey := draw_key_mem_log_le d i keyOf pKey hp ℓ₀

/-- **Challenge-First Fiat–Shamir Swap (Input-Independent Challenge Law):**
swaps querying `call i (keyOf u)` for sampling `y ← chalDraw` **before** `u ← d` and patching! -/
theorem fs_query_to_program_indep_le {O : Oracles} {Ω α : Type}
    (d : Draw Ω) (i : O.Idx) (keyOf : Ω → O.In i) (chalDraw : Draw (O.Out i))
    (hdist : ∀ u ∈ d.support, O.dist i (keyOf u) = chalDraw)
    (pKey : ℝ) (hp : ∀ x₀ : O.In i, d.prob (fun u => keyOf u = x₀) ≤ pKey)
    (K : Ω → O.Out i → SimAlgo O α) (ℓ₀ : Log O) (P : Log O → α → Prop) :
    |evalSimProb (SimAlgo.draw d >>= fun u => SimAlgo.call i (keyOf u) >>= K u) ℓ₀ P -
      evalSimProb (SimAlgo.draw chalDraw >>= fun y => SimAlgo.draw d >>= fun u =>
        SimAlgo.patch i (keyOf u) y >>= fun _ => K u y) ℓ₀ P| ≤
      (Log.freshCount i ℓ₀ : ℝ) * pKey := by
  have hcomm :
      evalSimProb (SimAlgo.draw d >>= fun u =>
        SimAlgo.draw (O.dist i (keyOf u)) >>= fun y =>
          SimAlgo.patch i (keyOf u) y >>= fun _ => K u y) ℓ₀ P =
      evalSimProb (SimAlgo.draw chalDraw >>= fun y => SimAlgo.draw d >>= fun u =>
        SimAlgo.patch i (keyOf u) y >>= fun _ => K u y) ℓ₀ P := by
    simp only [evalSimProb, SimAlgo.draw, SimAlgo.patch, Bind.bind, SimAlgo.bind, evalSimMean]
    rw [d.mean_congr fun u hu => by rw [hdist u hu], Draw.mean_comm]
  rw [← hcomm]
  exact fs_query_to_program_le d i keyOf pKey hp K ℓ₀ P

/-- Real sequential PoW grinding over `B` consecutive nonces `start, …, start + B - 1`. -/
def grindRealFrom {O : Oracles} (i : O.Idx) (keyOf : ℕ → O.In i) (Accept : O.Out i → Prop) :
    (start B : ℕ) → PAlgo O (Option (ℕ × O.Out i))
  | _, 0 => pure none
  | start, B + 1 => do
      let y ← PAlgo.call i (keyOf start)
      if Accept y then pure (some (start, y))
      else grindRealFrom i keyOf Accept (start + 1) B

/-- Exact zero-error PoW simulator given a pre-sampled winning answer `yStar ~ d.cond Accept`. -/
def grindSimFrom {O : Oracles} (i : O.Idx) (keyOf : ℕ → O.In i) (d : Draw (O.Out i))
    (Accept : O.Out i → Prop) (hfail : 0 < d.prob (fun y => ¬ Accept y))
    (yStar : O.Out i) : (start B : ℕ) → SimAlgo O (Option (ℕ × O.Out i))
  | _, 0 => pure none
  | start, B + 1 => do
      let win ← SimAlgo.draw (Draw.bernoulli (d.prob Accept) (d.prob_nonneg Accept) (d.prob_le_one Accept))
      if win then do
        SimAlgo.patch i (keyOf start) yStar
        pure (some (start, yStar))
      else do
        let yFail ← SimAlgo.draw (Draw.cond d (fun y => ¬ Accept y) hfail)
        SimAlgo.patch i (keyOf start) yFail
        grindSimFrom i keyOf d Accept hfail yStar (start + 1) B

/-- **Exact Zero-Error PoW Equivalence on Fresh Nonce Keys:**
real sequential grinding is **identically distributed** (exact `=`, zero statistical error,
including all failed nonce logs!) to pre-sampling `yStar ~ d | Accept` and running `grindSimFrom`. -/
theorem grindReal_eq_grindSim_of_fresh {O : Oracles}
    (i : O.Idx) (keyOf : ℕ → O.In i) (d : Draw (O.Out i)) (Accept : O.Out i → Prop)
    (hpos : 0 < d.prob Accept) (hfail : 0 < d.prob (fun y => ¬ Accept y))
    (start B : ℕ) (ℓ : Log O)
    (hinj : ∀ a b, a < B → b < B → keyOf (start + a) = keyOf (start + b) → a = b)
    (hdist : ∀ k < B, O.dist i (keyOf (start + k)) = d)
    (hfresh : ∀ k < B, (⟨i, keyOf (start + k)⟩ : Oracles.Key O) ∉ Log.keysOf ℓ)
    (f : Log O → Option (ℕ × O.Out i) → ℝ) :
    evalMean (grindRealFrom i keyOf Accept start B) ℓ f =
      (Draw.cond d Accept hpos).mean (fun yStar =>
        evalSimMean (grindSimFrom i keyOf d Accept hfail yStar start B) ℓ f) := by
  induction B generalizing start ℓ with
  | zero =>
      simp [grindRealFrom, grindSimFrom]
  | succ B ih =>
      have hfresh0 : Log.lookup ℓ i (keyOf start) = none :=
        (Log.lookup_eq_none_iff_not_mem_keys ℓ i (keyOf start)).mpr (by simpa using hfresh 0 (Nat.zero_lt_succ B))
      have hdist0 : O.dist i (keyOf start) = d := by simpa using hdist 0 (Nat.zero_lt_succ B)
      have hlhs : evalMean (grindRealFrom i keyOf Accept start (B + 1)) ℓ f =
          d.mean (fun y =>
            if Accept y then f (Log.snoc ℓ i (keyOf start) y) (some (start, y))
            else evalMean (grindRealFrom i keyOf Accept (start + 1) B)
              (Log.snoc ℓ i (keyOf start) y) f) := by
        conv_lhs => rw [grindRealFrom]
        rw [evalMean.bind_eq]
        simp only [PAlgo.call, evalMean, hfresh0, hdist0]
        refine d.mean_congr fun y _ => ?_
        by_cases hA : Accept y <;> simp [hA]
      rw [hlhs, Draw.mean_split_cond d Accept hpos hfail]
      have hacc : (Draw.cond d Accept hpos).mean (fun y =>
            if Accept y then f (Log.snoc ℓ i (keyOf start) y) (some (start, y))
            else evalMean (grindRealFrom i keyOf Accept (start + 1) B)
              (Log.snoc ℓ i (keyOf start) y) f) =
          (Draw.cond d Accept hpos).mean (fun yStar =>
            f (Log.snoc ℓ i (keyOf start) yStar) (some (start, yStar))) :=
        (Draw.cond d Accept hpos).mean_congr fun y hy => by
          have hyA := (Draw.mem_cond_support hy).2
          simp [hyA]
      have hadd : ∀ n, start + 1 + n = start + (n + 1) := fun _ => by omega
      have hrej : (Draw.cond d (fun y => ¬ Accept y) hfail).mean (fun y =>
            if Accept y then f (Log.snoc ℓ i (keyOf start) y) (some (start, y))
            else evalMean (grindRealFrom i keyOf Accept (start + 1) B)
              (Log.snoc ℓ i (keyOf start) y) f) =
          (Draw.cond d Accept hpos).mean (fun yStar =>
            (Draw.cond d (fun y => ¬ Accept y) hfail).mean (fun yFail =>
              evalSimMean (grindSimFrom i keyOf d Accept hfail yStar (start + 1) B)
                (Log.snoc ℓ i (keyOf start) yFail) f)) := by
        have hstep : (Draw.cond d (fun y => ¬ Accept y) hfail).mean (fun y =>
              if Accept y then f (Log.snoc ℓ i (keyOf start) y) (some (start, y))
              else evalMean (grindRealFrom i keyOf Accept (start + 1) B)
                (Log.snoc ℓ i (keyOf start) y) f) =
            (Draw.cond d (fun y => ¬ Accept y) hfail).mean (fun yFail =>
              (Draw.cond d Accept hpos).mean (fun yStar =>
                evalSimMean (grindSimFrom i keyOf d Accept hfail yStar (start + 1) B)
                  (Log.snoc ℓ i (keyOf start) yFail) f)) := by
          refine (Draw.cond d (fun y => ¬ Accept y) hfail).mean_congr fun yFail hyFail => ?_
          have hyN := (Draw.mem_cond_support hyFail).2
          simp only [hyN, ↓reduceIte]
          refine ih (start + 1) (Log.snoc ℓ i (keyOf start) yFail) ?_ ?_ ?_
          · intro a b ha hb heq
            rw [hadd a, hadd b] at heq
            have h1 := hinj (a + 1) (b + 1) (by omega) (by omega) heq
            omega
          · intro k hk; rw [hadd k]; exact hdist (k + 1) (by omega)
          · intro k hk
            rw [Log.keysOf_snoc, Finset.mem_insert, not_or, hadd k]
            refine ⟨?_, hfresh (k + 1) (by omega)⟩
            intro heq
            have hke : keyOf (start + (k + 1)) = keyOf (start + 0) :=
              eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            have := hinj (k + 1) 0 (by omega) (Nat.zero_lt_succ B) hke
            omega
        rw [hstep, Draw.mean_comm]
      rw [hacc, hrej]
      have hrhs : (Draw.cond d Accept hpos).mean (fun yStar =>
            evalSimMean (grindSimFrom i keyOf d Accept hfail yStar start (B + 1)) ℓ f) =
          d.prob Accept * (Draw.cond d Accept hpos).mean (fun yStar =>
            f (Log.snoc ℓ i (keyOf start) yStar) (some (start, yStar))) +
          (1 - d.prob Accept) * (Draw.cond d Accept hpos).mean (fun yStar =>
            (Draw.cond d (fun y => ¬ Accept y) hfail).mean (fun yFail =>
              evalSimMean (grindSimFrom i keyOf d Accept hfail yStar (start + 1) B)
                (Log.snoc ℓ i (keyOf start) yFail) f)) := by
        have hbody : ∀ yStar,
            evalSimMean (grindSimFrom i keyOf d Accept hfail yStar start (B + 1)) ℓ f =
            d.prob Accept * f (Log.snoc ℓ i (keyOf start) yStar) (some (start, yStar)) +
            (1 - d.prob Accept) * (Draw.cond d (fun y => ¬ Accept y) hfail).mean (fun yFail =>
              evalSimMean (grindSimFrom i keyOf d Accept hfail yStar (start + 1) B)
                (Log.snoc ℓ i (keyOf start) yFail) f) := fun yStar => by
          conv_lhs => rw [grindSimFrom]
          rw [evalSimMean.bind_eq]
          simp only [SimAlgo.draw, evalSimMean, Draw.mean_bernoulli, ↓reduceIte, Bool.false_eq_true]
          simp only [SimAlgo.patch, evalSimMean.bind_eq, evalSimMean, evalSimMean.pure_eq, hfresh0]
        simp_rw [hbody]
        rw [Draw.mean_add, Draw.mean_scale, Draw.mean_scale]
      exact hrhs.symm

/-- **Randomized-Prefix PoW Grinding Swap (`grindReal_vs_grindSim_le`):**
costs at most `B * freshCount i ℓ₀ * pKey`. -/
theorem grindReal_vs_grindSim_le {O : Oracles} {Ω α : Type}
    (d_u : Draw Ω) (i : O.Idx) (keyOf : Ω → ℕ → O.In i) (d : Draw (O.Out i))
    (Accept : O.Out i → Prop) (hpos : 0 < d.prob Accept)
    (hfail : 0 < d.prob (fun y => ¬ Accept y)) (B : ℕ)
    (hinj : ∀ u ∈ d_u.support, ∀ a b, a < B → b < B → keyOf u a = keyOf u b → a = b)
    (hdist : ∀ u ∈ d_u.support, ∀ k < B, O.dist i (keyOf u k) = d)
    (pKey : ℝ) (hp : ∀ k < B, ∀ x₀ : O.In i, d_u.prob (fun u => keyOf u k = x₀) ≤ pKey)
    (K : Ω → Option (ℕ × O.Out i) → SimAlgo O α) (ℓ₀ : Log O) (P : Log O → α → Prop) :
    |evalSimProb (SimAlgo.draw d_u >>= fun u =>
        SimAlgo.ofPAlgo (grindRealFrom i (keyOf u) Accept 0 B) >>= K u) ℓ₀ P -
      evalSimProb (SimAlgo.draw (Draw.cond d Accept hpos) >>= fun yStar =>
        SimAlgo.draw d_u >>= fun u =>
          grindSimFrom i (keyOf u) d Accept hfail yStar 0 B >>= K u) ℓ₀ P| ≤
      (B : ℝ) * (Log.freshCount i ℓ₀ : ℝ) * pKey := by
  have h1 : evalSimProb (SimAlgo.draw d_u >>= fun u =>
        SimAlgo.ofPAlgo (grindRealFrom i (keyOf u) Accept 0 B) >>= K u) ℓ₀ P =
      d_u.mean (fun u => evalMean (grindRealFrom i (keyOf u) Accept 0 B) ℓ₀
        (fun ℓ₁ r => evalSimProb (K u r) ℓ₁ P)) := by
    unfold evalSimProb
    simp only [SimAlgo.draw, evalSimMean.bind_eq, evalSimMean, evalSimMean.ofPAlgo_eq]
  have h2 : evalSimProb (SimAlgo.draw (Draw.cond d Accept hpos) >>= fun yStar =>
        SimAlgo.draw d_u >>= fun u =>
          grindSimFrom i (keyOf u) d Accept hfail yStar 0 B >>= K u) ℓ₀ P =
      d_u.mean (fun u => (Draw.cond d Accept hpos).mean (fun yStar =>
        evalSimMean (grindSimFrom i (keyOf u) d Accept hfail yStar 0 B) ℓ₀
          (fun ℓ₁ r => evalSimProb (K u r) ℓ₁ P))) := by
    unfold evalSimProb
    simp only [SimAlgo.draw, evalSimMean.bind_eq, evalSimMean]
    rw [Draw.mean_comm]
  rw [h1, h2, ← d_u.mean_sub]
  calc
    _ ≤ d_u.mean (fun u =>
          |evalMean (grindRealFrom i (keyOf u) Accept 0 B) ℓ₀ (fun ℓ₁ r => evalSimProb (K u r) ℓ₁ P) -
           (Draw.cond d Accept hpos).mean (fun yStar =>
             evalSimMean (grindSimFrom i (keyOf u) d Accept hfail yStar 0 B) ℓ₀
               (fun ℓ₁ r => evalSimProb (K u r) ℓ₁ P))|) := d_u.abs_mean_le _
    _ ≤ d_u.mean (fun u => ∑ k ∈ Finset.range B,
          if (⟨i, keyOf u k⟩ : Oracles.Key O) ∈ Log.keysOf ℓ₀ then (1 : ℝ) else 0) := by
        refine d_u.mean_mono fun u hu => ?_
        by_cases hhit : ∃ k < B, (⟨i, keyOf u k⟩ : Oracles.Key O) ∈ Log.keysOf ℓ₀
        · rcases hhit with ⟨k₀, hk₀, hmem₀⟩
          have h10 : 0 ≤ evalMean (grindRealFrom i (keyOf u) Accept 0 B) ℓ₀ (fun ℓ₁ r => evalSimProb (K u r) ℓ₁ P) :=
            (evalMean.const _ _ 0).symm.trans_le (evalMean.mono _ _ fun _ _ => evalSimProb_nonneg _ _ _)
          have h11 : evalMean (grindRealFrom i (keyOf u) Accept 0 B) ℓ₀ (fun ℓ₁ r => evalSimProb (K u r) ℓ₁ P) ≤ 1 :=
            (evalMean.mono _ _ fun _ _ => evalSimProb_le_one _ _ _).trans (evalMean.const _ _ 1).le
          have h20 : 0 ≤ (Draw.cond d Accept hpos).mean (fun yStar =>
              evalSimMean (grindSimFrom i (keyOf u) d Accept hfail yStar 0 B) ℓ₀
                (fun ℓ₁ r => evalSimProb (K u r) ℓ₁ P)) :=
            (Draw.cond d Accept hpos).mean_nonneg fun _ _ =>
              (evalSimMean.const _ _ 0).symm.trans_le (evalSimMean.mono _ _ fun _ _ => evalSimProb_nonneg _ _ _)
          have h21 : (Draw.cond d Accept hpos).mean (fun yStar =>
              evalSimMean (grindSimFrom i (keyOf u) d Accept hfail yStar 0 B) ℓ₀
                (fun ℓ₁ r => evalSimProb (K u r) ℓ₁ P)) ≤ 1 :=
            ((Draw.cond d Accept hpos).mean_mono fun _ _ =>
              (evalSimMean.mono _ _ fun _ _ => evalSimProb_le_one _ _ _).trans (evalSimMean.const _ _ 1).le).trans
              ((Draw.cond d Accept hpos).mean_const 1).le
          have habs := abs_sub_le_one_of_unit h10 h11 h20 h21
          have hsum1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range B,
              if (⟨i, keyOf u k⟩ : Oracles.Key O) ∈ Log.keysOf ℓ₀ then (1 : ℝ) else 0 := by
            calc
              (1 : ℝ) = if (⟨i, keyOf u k₀⟩ : Oracles.Key O) ∈ Log.keysOf ℓ₀ then 1 else 0 := by
                simp [hmem₀]
              _ ≤ _ := Finset.single_le_sum
                (f := fun k => if (⟨i, keyOf u k⟩ : Oracles.Key O) ∈ Log.keysOf ℓ₀ then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_range.mpr hk₀)
          linarith
        · simp only [not_exists, not_and] at hhit
          have heq := grindReal_eq_grindSim_of_fresh i (keyOf u) d Accept hpos hfail 0 B ℓ₀
            (fun a b ha hb h => hinj u hu a b ha hb (by simpa using h))
            (fun k hk => by simpa using hdist u hu k hk)
            (fun k hk => by simpa using hhit k hk)
            (fun ℓ₁ r => evalSimProb (K u r) ℓ₁ P)
          rw [heq, sub_self, abs_zero]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = ∑ k ∈ Finset.range B, d_u.prob (fun u => (⟨i, keyOf u k⟩ : Oracles.Key O) ∈ Log.keysOf ℓ₀) := by
        unfold Draw.prob Draw.mean
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => by congr
    _ ≤ ∑ _k ∈ Finset.range B, (Log.freshCount i ℓ₀ : ℝ) * pKey :=
        Finset.sum_le_sum fun k hk => draw_key_mem_log_le d_u i (fun u => keyOf u k) pKey (hp k (Finset.mem_range.mp hk)) ℓ₀
    _ = (B : ℝ) * (Log.freshCount i ℓ₀ : ℝ) * pKey := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ## 6. Composable `ZeroKnowledgeFrom` / `ZeroKnowledge` Game-Hopping Combinators -/

/-- Any composable `ZeroKnowledgeFrom` immediately yields two-phase `ZeroKnowledge` from `[]`. -/
theorem zeroKnowledge_of_zeroKnowledgeFrom {O : Oracles} {X Proof : Type} {W : X → Type}
    {Rel : (x : X) → W x → Prop}
    {prove : (x : X) → W x → PAlgo O Proof}
    {sim : X → SimAlgo O Proof}
    {εStat : ℝ} {εPre εPost : O.Idx → ℝ}
    (h : ZeroKnowledgeFrom Rel prove sim εStat εPre εPost) :
    ZeroKnowledge Rel prove sim εStat εPre εPost := by
  intro x w hR St D₁ D₂
  unfold realGame idealGame preWork postWork
  rw [evalProb_bind, evalSimProb_bind, evalSimMean.ofPAlgo_eq, ← evalMean.sub]
  calc
    _ ≤ evalMean D₁ [] (fun ℓ₀ st =>
          |evalProb (prove x w >>= D₂ st) ℓ₀ (fun _ b => b = true) -
           evalSimProb (sim x >>= fun π => SimAlgo.ofPAlgo (D₂ st π)) ℓ₀ (fun _ b => b = true)|) :=
        evalMean.abs_le D₁ [] _
    _ ≤ evalMean D₁ [] (fun ℓ₀ st =>
          εStat + totalWork εPre ℓ₀ + postWorkFrom εPost (sim x) ℓ₀ (D₂ st)) :=
        evalMean.mono_ext D₁ [] Log.nodupKeys_nil fun ℓ₀ st _ hnd => h x w hR ℓ₀ hnd (D₂ st)
    _ = εStat + evalMean D₁ [] (fun ℓ₀ _ => totalWork εPre ℓ₀) +
          evalMean D₁ [] (fun ℓ₀ st => postWorkFrom εPost (sim x) ℓ₀ (D₂ st)) := by
        rw [evalMean.add, evalMean.add, evalMean.const]

/-- Two-hop `ZeroKnowledgeFrom` combinator chaining `prove ≈ mid` with `mid ≈ sim`. -/
theorem zeroKnowledgeFrom_trans {O : Oracles} {X Proof : Type} {W : X → Type}
    {Rel : (x : X) → W x → Prop}
    {prove : (x : X) → W x → PAlgo O Proof}
    {mid : (x : X) → W x → SimAlgo O Proof}
    {sim : X → SimAlgo O Proof}
    {εStat₁ εStat₂ : ℝ} {εPre₁ εPre₂ εPost : O.Idx → ℝ}
    (hhop1 : ∀ x w, Rel x w → ∀ ℓ₀, Log.NodupKeys ℓ₀ → ∀ D : Proof → PAlgo O Bool,
      |evalProb (prove x w >>= D) ℓ₀ (fun _ b => b = true) -
        evalSimProb (mid x w >>= fun π => SimAlgo.ofPAlgo (D π)) ℓ₀ (fun _ b => b = true)| ≤
        εStat₁ + totalWork εPre₁ ℓ₀ + postWorkFrom εPost (sim x) ℓ₀ D)
    (hhop2 : ∀ x w, Rel x w → ∀ ℓ₀, Log.NodupKeys ℓ₀ → ∀ D : Proof → PAlgo O Bool,
      |evalSimProb (mid x w >>= fun π => SimAlgo.ofPAlgo (D π)) ℓ₀ (fun _ b => b = true) -
        evalSimProb (sim x >>= fun π => SimAlgo.ofPAlgo (D π)) ℓ₀ (fun _ b => b = true)| ≤
        εStat₂ + totalWork εPre₂ ℓ₀) :
    ZeroKnowledgeFrom Rel prove sim (εStat₁ + εStat₂) (fun i => εPre₁ i + εPre₂ i) εPost := by
  intro x w hR ℓ₀ hnd D
  have h1 := hhop1 x w hR ℓ₀ hnd D
  have h2 := hhop2 x w hR ℓ₀ hnd D
  have htri := abs_sub_le
    (evalProb (prove x w >>= D) ℓ₀ (fun _ b => b = true))
    (evalSimProb (mid x w >>= fun π => SimAlgo.ofPAlgo (D π)) ℓ₀ (fun _ b => b = true))
    (evalSimProb (sim x >>= fun π => SimAlgo.ofPAlgo (D π)) ℓ₀ (fun _ b => b = true))
  have hpre : totalWork (fun i => εPre₁ i + εPre₂ i) ℓ₀ = totalWork εPre₁ ℓ₀ + totalWork εPre₂ ℓ₀ := by
    clear h1 h2 htri hhop1 hhop2 hR hnd
    induction ℓ₀ with
    | nil => simp [totalWork]
    | cons _ _ ih => simp only [totalWork, List.map_cons, List.sum_cons] at ih ⊢; linarith
  linarith

theorem zeroKnowledge_trans {O : Oracles} {X Proof : Type} {W : X → Type}
    {Rel : (x : X) → W x → Prop}
    {prove : (x : X) → W x → PAlgo O Proof}
    {mid : (x : X) → W x → SimAlgo O Proof}
    {sim : X → SimAlgo O Proof}
    {εStat₁ εStat₂ : ℝ} {εPre₁ εPre₂ εPost : O.Idx → ℝ}
    (hhop1 : ∀ x w, Rel x w → ∀ ℓ₀, Log.NodupKeys ℓ₀ → ∀ D : Proof → PAlgo O Bool,
      |evalProb (prove x w >>= D) ℓ₀ (fun _ b => b = true) -
        evalSimProb (mid x w >>= fun π => SimAlgo.ofPAlgo (D π)) ℓ₀ (fun _ b => b = true)| ≤
        εStat₁ + totalWork εPre₁ ℓ₀ + postWorkFrom εPost (sim x) ℓ₀ D)
    (hhop2 : ∀ x w, Rel x w → ∀ ℓ₀, Log.NodupKeys ℓ₀ → ∀ D : Proof → PAlgo O Bool,
      |evalSimProb (mid x w >>= fun π => SimAlgo.ofPAlgo (D π)) ℓ₀ (fun _ b => b = true) -
        evalSimProb (sim x >>= fun π => SimAlgo.ofPAlgo (D π)) ℓ₀ (fun _ b => b = true)| ≤
        εStat₂ + totalWork εPre₂ ℓ₀) :
    ZeroKnowledge Rel prove sim (εStat₁ + εStat₂) (fun i => εPre₁ i + εPre₂ i) εPost :=
  zeroKnowledge_of_zeroKnowledgeFrom (zeroKnowledgeFrom_trans hhop1 hhop2)

def realBatch {O : Oracles} {X Proof : Type} {W : X → Type}
    (prove : (x : X) → W x → PAlgo O Proof) :
    List ((x : X) × W x) → PAlgo O (List Proof)
  | [] => pure []
  | ⟨x, w⟩ :: rest => do
      let π ← prove x w
      let πs ← realBatch prove rest
      pure (π :: πs)

def idealBatch {O : Oracles} {X Proof : Type}
    (sim : X → SimAlgo O Proof) :
    List X → SimAlgo O (List Proof)
  | [] => pure []
  | x :: rest => do
      let π ← sim x
      let πs ← idealBatch sim rest
      pure (π :: πs)

theorem evalMean_freshWork_bind {O : Oracles} {α β : Type}
    (p : PAlgo O α) (q : α → PAlgo O β) (work : O.Idx → ℝ) (ℓ : Log O) :
    evalMean (p >>= q) ℓ (fun ℓ₂ _ => totalWork work ℓ₂ - totalWork work ℓ) =
      evalMean p ℓ (fun ℓ₁ _ => totalWork work ℓ₁ - totalWork work ℓ) +
      evalMean p ℓ (fun ℓ₁ a =>
        evalMean (q a) ℓ₁ (fun ℓ₂ _ => totalWork work ℓ₂ - totalWork work ℓ₁)) := by
  rw [evalMean.bind_eq, ← evalMean.add]
  apply evalMean.congr p ℓ
  intro ℓ₁ a
  have h : evalMean (q a) ℓ₁ (fun ℓ₂ _ => totalWork work ℓ₂ - totalWork work ℓ) =
      evalMean (q a) ℓ₁ (fun _ _ => totalWork work ℓ₁ - totalWork work ℓ) +
      evalMean (q a) ℓ₁ (fun ℓ₂ _ => totalWork work ℓ₂ - totalWork work ℓ₁) := by
    rw [← evalMean.add]
    exact evalMean.congr (q a) ℓ₁ fun _ _ => by ring
  rw [h, evalMean.const]

theorem realBatch_work_le {O : Oracles} {X Proof : Type} {W : X → Type}
    {prove : (x : X) → W x → PAlgo O Proof}
    {εPost : O.Idx → ℝ} {provePostCap : ℝ}
    (hprove_post : ∀ x w ℓ, Log.NodupKeys ℓ →
      evalMean (prove x w) ℓ (fun ℓ' _ => totalWork εPost ℓ' - totalWork εPost ℓ) ≤ provePostCap)
    (xs : List ((x : X) × W x)) (ℓ : Log O) (hnd : Log.NodupKeys ℓ) :
    evalMean (realBatch prove xs) ℓ (fun ℓ' _ => totalWork εPost ℓ' - totalWork εPost ℓ) ≤
      (xs.length : ℝ) * provePostCap := by
  induction xs generalizing ℓ with
  | nil => simp [realBatch]
  | cons p rest ih =>
      rcases p with ⟨x, w⟩
      change evalMean (prove x w >>= fun π => realBatch prove rest >>= fun πs => pure (π :: πs))
        ℓ _ ≤ _
      rw [evalMean_freshWork_bind]
      have htail : evalMean (prove x w) ℓ (fun ℓ₁ π =>
            evalMean (realBatch prove rest >>= fun πs => pure (π :: πs)) ℓ₁
              (fun ℓ₂ _ => totalWork εPost ℓ₂ - totalWork εPost ℓ₁)) ≤
          (rest.length : ℝ) * provePostCap := by
        calc
          _ ≤ evalMean (prove x w) ℓ (fun _ _ => (rest.length : ℝ) * provePostCap) :=
              evalMean.mono_ext (prove x w) ℓ hnd fun ℓ₁ _ _ hnd₁ => by
                rw [evalMean.bind_eq]; exact ih ℓ₁ hnd₁
          _ = (rest.length : ℝ) * provePostCap := evalMean.const _ _ _
      have hhead := hprove_post x w ℓ hnd
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- **Multi-Proof Hybrid Composition Theorem (`zeroKnowledgeFrom_batch`).** -/
theorem zeroKnowledgeFrom_batch {O : Oracles} {X Proof : Type} {W : X → Type}
    {Rel : (x : X) → W x → Prop}
    {prove : (x : X) → W x → PAlgo O Proof}
    {sim : X → SimAlgo O Proof}
    {εStat : ℝ} {εPre εPost : O.Idx → ℝ}
    (hzk : ZeroKnowledgeFrom Rel prove sim εStat εPre εPost)
    {simPreCap provePostCap postCap : ℝ}
    (hsim_pre : ∀ x ℓ₀, Log.NodupKeys ℓ₀ →
      evalSimMean (sim x) ℓ₀ (fun ℓ₁ _ => totalWork εPre ℓ₁ - totalWork εPre ℓ₀) ≤ simPreCap)
    (hprove_post : ∀ x w ℓ₀, Log.NodupKeys ℓ₀ →
      evalMean (prove x w) ℓ₀ (fun ℓ₁ _ => totalWork εPost ℓ₁ - totalWork εPost ℓ₀) ≤ provePostCap)
    (xs : List ((x : X) × W x))
    (hxs : ∀ p ∈ xs, Rel p.1 p.2)
    (ℓ₀ : Log O) (hnd : Log.NodupKeys ℓ₀)
    (D : List Proof → PAlgo O Bool)
    (hD : ∀ πs ℓ, Log.NodupKeys ℓ →
      evalMean (D πs) ℓ (fun ℓ' _ => totalWork εPost ℓ' - totalWork εPost ℓ) ≤ postCap) :
    |evalProb (realBatch prove xs >>= D) ℓ₀ (fun _ b => b = true) -
      evalSimProb (idealBatch sim (xs.map Sigma.fst) >>= fun πs => SimAlgo.ofPAlgo (D πs))
        ℓ₀ (fun _ b => b = true)| ≤
      (xs.length : ℝ) * (εStat + totalWork εPre ℓ₀ + postCap) +
      ((xs.length : ℝ) * ((xs.length : ℝ) - 1) / 2) * (simPreCap + provePostCap) := by
  induction xs generalizing ℓ₀ D with
  | nil =>
      simp only [realBatch, idealBatch, List.map_nil, pure_bind, evalSimProb_ofPAlgo, sub_self,
        abs_zero, List.length_nil, Nat.cast_zero, zero_mul, zero_div, add_zero, le_refl]
  | cons p rest ih =>
      rcases p with ⟨x, w⟩
      have hRx : Rel x w := hxs ⟨x, w⟩ List.mem_cons_self
      have hRrest : ∀ q ∈ rest, Rel q.1 q.2 := fun q hq => hxs q (List.mem_cons_of_mem _ hq)
      let Dtail : Proof → PAlgo O Bool := fun π =>
        realBatch prove rest >>= fun πs => D (π :: πs)
      have hR_eq : (realBatch prove (⟨x, w⟩ :: rest) >>= D) = (prove x w >>= Dtail) := by
        simp [realBatch, Dtail, bind_assoc]
      have hI_eq :
          (idealBatch sim ((⟨x, w⟩ :: rest).map Sigma.fst) >>= fun πs => SimAlgo.ofPAlgo (D πs)) =
          (sim x >>= fun π => idealBatch sim (rest.map Sigma.fst) >>= fun πs =>
            SimAlgo.ofPAlgo (D (π :: πs))) := by
        simp [idealBatch, bind_assoc]
      have h01_raw := hzk x w hRx ℓ₀ hnd Dtail
      have hpost_Dtail : postWorkFrom εPost (sim x) ℓ₀ Dtail ≤
          (rest.length : ℝ) * provePostCap + postCap := by
        unfold postWorkFrom
        calc
          _ ≤ evalSimMean (sim x) ℓ₀ (fun _ _ => (rest.length : ℝ) * provePostCap + postCap) := by
              apply evalSimMean.mono_ext (sim x) ℓ₀ hnd
              intro ℓ₁ π _ hnd₁
              dsimp only [Dtail]
              rw [evalMean_freshWork_bind]
              have h1 := realBatch_work_le hprove_post rest ℓ₁ hnd₁
              have h2 : evalMean (realBatch prove rest) ℓ₁ (fun ℓ₂ πs =>
                    evalMean (D (π :: πs)) ℓ₂ (fun ℓ₃ _ => totalWork εPost ℓ₃ - totalWork εPost ℓ₂)) ≤
                  postCap := by
                calc
                  _ ≤ evalMean (realBatch prove rest) ℓ₁ (fun _ _ => postCap) :=
                      evalMean.mono_ext _ ℓ₁ hnd₁ fun ℓ₂ πs _ hnd₂ => hD (π :: πs) ℓ₂ hnd₂
                  _ = postCap := evalMean.const _ _ _
              linarith
          _ = (rest.length : ℝ) * provePostCap + postCap := evalSimMean.const _ _ _
      have h12 :
          |evalSimProb (sim x >>= fun π => SimAlgo.ofPAlgo (Dtail π)) ℓ₀ (fun _ b => b = true) -
            evalSimProb (sim x >>= fun π => idealBatch sim (rest.map Sigma.fst) >>=
              fun πs => SimAlgo.ofPAlgo (D (π :: πs))) ℓ₀ (fun _ b => b = true)| ≤
          (rest.length : ℝ) * (εStat + totalWork εPre ℓ₀ + postCap) +
          (rest.length : ℝ) * simPreCap +
          ((rest.length : ℝ) * ((rest.length : ℝ) - 1) / 2) * (simPreCap + provePostCap) := by
        rw [evalSimProb_bind, evalSimProb_bind, ← evalSimMean.sub]
        calc
          _ ≤ evalSimMean (sim x) ℓ₀ (fun ℓ₁ π =>
                |evalSimProb (SimAlgo.ofPAlgo (Dtail π)) ℓ₁ (fun _ b => b = true) -
                 evalSimProb (idealBatch sim (rest.map Sigma.fst) >>=
                   fun πs => SimAlgo.ofPAlgo (D (π :: πs))) ℓ₁ (fun _ b => b = true)|) :=
              evalSimMean.abs_le_mean_abs (sim x) ℓ₀ _
          _ ≤ evalSimMean (sim x) ℓ₀ (fun ℓ₁ _ =>
                (rest.length : ℝ) * (εStat + totalWork εPre ℓ₁ + postCap) +
                ((rest.length : ℝ) * ((rest.length : ℝ) - 1) / 2) * (simPreCap + provePostCap)) :=
              evalSimMean.mono_ext (sim x) ℓ₀ hnd fun ℓ₁ π _ hnd₁ => by
                rw [evalSimProb_ofPAlgo]
                exact ih hRrest ℓ₁ hnd₁ (fun πs => D (π :: πs)) (fun πs ℓ h => hD (π :: πs) ℓ h)
          _ = (rest.length : ℝ) * (εStat + totalWork εPre ℓ₀ + postCap) +
              (rest.length : ℝ) * evalSimMean (sim x) ℓ₀
                (fun ℓ₁ _ => totalWork εPre ℓ₁ - totalWork εPre ℓ₀) +
              ((rest.length : ℝ) * ((rest.length : ℝ) - 1) / 2) * (simPreCap + provePostCap) := by
              have hrewrite :
                  evalSimMean (sim x) ℓ₀ (fun ℓ₁ _ =>
                    (rest.length : ℝ) * (εStat + totalWork εPre ℓ₁ + postCap) +
                    ((rest.length : ℝ) * ((rest.length : ℝ) - 1) / 2) * (simPreCap + provePostCap)) =
                  evalSimMean (sim x) ℓ₀ (fun ℓ₁ _ =>
                    ((rest.length : ℝ) * (εStat + totalWork εPre ℓ₀ + postCap) +
                     ((rest.length : ℝ) * ((rest.length : ℝ) - 1) / 2) * (simPreCap + provePostCap)) +
                    (rest.length : ℝ) * (totalWork εPre ℓ₁ - totalWork εPre ℓ₀)) :=
                evalSimMean.congr (sim x) ℓ₀ fun _ _ => by ring
              rw [hrewrite, evalSimMean.add, evalSimMean.const, evalSimMean.scale]
              ring
          _ ≤ (rest.length : ℝ) * (εStat + totalWork εPre ℓ₀ + postCap) +
              (rest.length : ℝ) * simPreCap +
              ((rest.length : ℝ) * ((rest.length : ℝ) - 1) / 2) * (simPreCap + provePostCap) := by
              have hle : (rest.length : ℝ) *
                  evalSimMean (sim x) ℓ₀ (fun ℓ₁ _ => totalWork εPre ℓ₁ - totalWork εPre ℓ₀) ≤
                  (rest.length : ℝ) * simPreCap :=
                mul_le_mul_of_nonneg_left (hsim_pre x ℓ₀ hnd) (Nat.cast_nonneg _)
              linarith
      rw [hR_eq, hI_eq]
      have htri := abs_sub_le
        (evalProb (prove x w >>= Dtail) ℓ₀ (fun _ b => b = true))
        (evalSimProb (sim x >>= fun π => SimAlgo.ofPAlgo (Dtail π)) ℓ₀ (fun _ b => b = true))
        (evalSimProb (sim x >>= fun π => idealBatch sim (rest.map Sigma.fst) >>=
          fun πs => SimAlgo.ofPAlgo (D (π :: πs))) ℓ₀ (fun _ b => b = true))
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

end
end Drift.Core
