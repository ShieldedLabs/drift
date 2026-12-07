import Drift.Core.Spec.Signature
import Drift.Core.Spec.Protocol
import Drift.Core.Sim
import Drift.Core.Chained

/-!
# Generic Seeded-Fiat–Shamir Signatures & Chained Non-Malleability (`Drift.Core.Signature`)

Formalizes the generic black-box construction of an `EUF-CMA` digital signature scheme from a
one-way preimage function `F : SK → PK` and a seeded Random-Oracle Zero-Knowledge Proof of Knowledge
for `Rel pk sk := (F sk = pk)`:

1. **Self-Logging `PAlgo` (`PAlgo.withLog`, `PAlgo.evalMean_withLog`):**
   Any `PAlgo O α` starting from `ℓ` can track its own chronological query log with exact `0` error.
2. **Exact `SimAlgo` Virtualization (`SimAlgo.virtualize`, `SimAlgo.evalSimMean_virtualize`):**
   Any programmable-ROM simulator `SimAlgo O α` executes inside an ordinary unprogrammed `PAlgo O`
   with exact `0` statistical difference by keeping `.program` overrides in local memory; if a
   deterministic verifier `v : VAlgo O Bool` disagrees between the overlaid view and the real ROM,
   `v` must query at least one patched key (`VAlgo.TouchesKeys`).
3. **Adaptive Multi-Query `CmaAdv` ZK Hybrid (`cma_real_vs_sim`) & Master Reduction (`eufCma_le_owf`):**
   Reduces `eufCmaGame` for arbitrary adaptively interleaved signing and oracle queries (`MaxSigns q`,
   `MaxQueries Q`) directly to `owfGame` via an explicit straight-line `owfInverter : PK → PAlgo O SK`,
   isolating cross-message non-malleability into a single clean event (`TouchesKeys (keysOf patches)`).
4. **Seeded Fiat–Shamir Compiler (`SeededSig`) & Two-Phase Hardware-Wallet Equivalence:**
   Pairs any seeded ZK system over `O_zk` with a domain-separated seed oracle `O_init` (`(pk, m) ↦ s₀`),
   lifting completeness and `ZeroKnowledgeFrom`, and proving exact `0`-error equivalence with
   two-phase signing (`precommit` before `m` arrives, `finish` after `m` arrives, as in `mcu-sig`).
5. **Chained-Sponge Non-Malleability (`Chained.verifyBool_touchesKeys_fs`, `SpongeSig.eufCma_le_owf`):**
   Proves for any `SpongePlan` verifier on `Chained.realOracles` that touching `.fs`-only simulator
   patches from starting state `s*` forces a `Digest` collision into `patchStates` (either at `s*`
   itself or at the `nextState` output of an unpatched `.fs` query), and instantiates the full
   `EUF-CMA → OWF` reduction end-to-end via `SpongePlan.adaptiveKnowledgeSound`.
-/

namespace Drift.Core
open Finset
open scoped BigOperators Classical

noncomputable section

/-! ## 1. Self-Logging `PAlgo` (`PAlgo.withLog`) -/

namespace PAlgo

variable {O : Oracles} {α : Type}

/-- Execute `p : PAlgo O α` while maintaining an exact local copy `acc` of the ROM query log. -/
def withLog (acc : Log O) : PAlgo O α → PAlgo O (Log O × α)
  | .pure a => .pure (acc, a)
  | .sample d k => .sample d (fun b => withLog acc (k b))
  | .query i x k =>
      match Log.lookup acc i x with
      | some y => withLog acc (k y)
      | none => .query i x (fun y => withLog (Log.snoc acc i x y) (k y))

/-- **Self-Logging Identity:** starting `p.withLog ℓ` from `ℓ` hands the continuation the exact
terminal environment log `ℓ'` with zero statistical error. -/
theorem evalMean_withLog (p : PAlgo O α) (ℓ : Log O) (f : Log O → Log O × α → ℝ) :
    evalMean (p.withLog ℓ) ℓ f = evalMean p ℓ (fun ℓ' a => f ℓ' (ℓ', a)) := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [withLog, evalMean]
      exact d.mean_congr fun b _ => ih b ℓ
  | query i x k ih =>
      simp only [withLog, evalMean]
      cases hlook : Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none =>
          simp only [evalMean, hlook]
          exact (O.dist i x).mean_congr fun y _ => ih y (Log.snoc ℓ i x y)

end PAlgo

/-! ## 2. Exact `SimAlgo` Virtualization & Verifier Patch-Hit Characterization -/

/-- Whether running deterministic verifier `v` along log `ℓ` queries any key in `B`. -/
def VAlgo.TouchesKeys {O : Oracles} {α : Type} (B : Finset (Oracles.Key O)) (ℓ : Log O) :
    VAlgo O α → Prop
  | .pure _ => False
  | .query i x k =>
      (⟨i, x⟩ : Oracles.Key O) ∈ B ∨
      ∃ y, Log.lookup ℓ i x = some y ∧ VAlgo.TouchesKeys B ℓ (k y)

theorem VAlgo.touchesKeys_bind_left {O : Oracles} {α β : Type}
    {B : Finset (Oracles.Key O)} {ℓ : Log O} {v : VAlgo O α} (f : α → VAlgo O β)
    (hv : VAlgo.TouchesKeys B ℓ v) :
    VAlgo.TouchesKeys B ℓ (v >>= f) := by
  induction v with
  | pure _ => cases hv
  | query i x k ih =>
      rcases hv with hmem | ⟨y, hlook, hcont⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨y, hlook, ih y hcont⟩

namespace SimAlgo

variable {O : Oracles}

@[simp] theorem ofVAlgo_pure {α : Type} (a : α) :
    SimAlgo.ofVAlgo (.pure a : VAlgo O α) = .pure a := rfl

@[simp] theorem ofVAlgo_query {α : Type} (i : O.Idx) (x : O.In i) (k : O.Out i → VAlgo O α) :
    SimAlgo.ofVAlgo (.query i x k) = .query i x (fun y => SimAlgo.ofVAlgo (k y)) := rfl

/-- Virtualize any programmable-ROM `SimAlgo O α` inside an unprogrammed `PAlgo O`, storing
fresh `.program` entries in `patches` and tracking visited simulated keys in `seen`. -/
def virtualize {α : Type} (seen : Finset (Oracles.Key O)) (patches : Log O) :
    SimAlgo O α → PAlgo O (Finset (Oracles.Key O) × Log O × α)
  | .pure a => .pure (seen, patches, a)
  | .sample d k => .sample d (fun b => virtualize seen patches (k b))
  | .query i x k =>
      match Log.lookup patches i x with
      | some y => virtualize seen patches (k y)
      | none => .query i x (fun y => virtualize (insert ⟨i, x⟩ seen) patches (k y))
  | .program i x y k =>
      if ⟨i, x⟩ ∈ seen then
        virtualize seen patches k
      else
        virtualize (insert ⟨i, x⟩ seen) (Log.snoc patches i x y) k

theorem virtualize_bind {α β : Type} (s₁ : SimAlgo O α) (s₂ : α → SimAlgo O β)
    (seen : Finset (Oracles.Key O)) (patches : Log O) :
    virtualize seen patches (s₁ >>= s₂) =
      (virtualize seen patches s₁ >>= fun r => virtualize r.1 r.2.1 (s₂ r.2.2)) := by
  induction s₁ generalizing seen patches with
  | pure _ => rfl
  | sample d _ ih =>
      exact congrArg (PAlgo.sample d) (funext fun b => ih b seen patches)
  | query i x k ih =>
      change virtualize seen patches (.query i x (fun y => k y >>= s₂)) =
        (virtualize seen patches (.query i x k) >>= fun r => virtualize r.1 r.2.1 (s₂ r.2.2))
      simp only [virtualize]
      cases Log.lookup patches i x with
      | some y => exact ih y seen patches
      | none =>
          exact congrArg (PAlgo.query i x)
            (funext fun y => ih y (insert ⟨i, x⟩ seen) patches)
  | program i x y k ih =>
      change virtualize seen patches (.program i x y (k >>= s₂)) =
        (virtualize seen patches (.program i x y k) >>= fun r => virtualize r.1 r.2.1 (s₂ r.2.2))
      simp only [virtualize]
      split_ifs <;> exact ih _ _

/-- Simulation-to-virtualization log invariant. -/
def VirtInv (ℓ_sim ℓ_real patches : Log O) (seen : Finset (Oracles.Key O)) : Prop :=
  seen = Log.keysOf ℓ_sim ∧
  ∀ (i : O.Idx) (x : O.In i),
    Log.lookup ℓ_sim i x =
      match Log.lookup patches i x with
      | some y => some y
      | none => Log.lookup ℓ_real i x

theorem virtInv_nil : VirtInv ([] : Log O) [] [] ∅ :=
  ⟨by simp [Log.keysOf], fun _ _ => rfl⟩

/-- **Exact `SimAlgo` Virtualization Theorem:** any `SimAlgo` starting from a state satisfying
`VirtInv` produces the exact same output expectation in `PAlgo` with zero error (`=`). -/
theorem evalSimMean_virtualize_aux {α : Type} (s : SimAlgo O α)
    (ℓ_sim ℓ_real patches : Log O) (seen : Finset (Oracles.Key O))
    (hInv : VirtInv ℓ_sim ℓ_real patches seen)
    (g : α → ℝ) :
    evalSimMean s ℓ_sim (fun _ a => g a) =
      evalMean (virtualize seen patches s) ℓ_real (fun _ res => g res.2.2) := by
  induction s generalizing ℓ_sim ℓ_real patches seen with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [virtualize, evalSimMean, evalMean]
      exact d.mean_congr fun b _ => ih b ℓ_sim ℓ_real patches seen hInv
  | query i x k ih =>
      simp only [virtualize, evalSimMean]
      rcases hInv with ⟨hseen, hlook_eq⟩
      have hsim := hlook_eq i x
      cases hlp : Log.lookup patches i x with
      | some y =>
          rw [hlp] at hsim
          rw [hsim]
          exact ih y ℓ_sim ℓ_real patches seen ⟨hseen, hlook_eq⟩
      | none =>
          rw [hlp] at hsim
          simp only [evalMean]
          cases hlr : Log.lookup ℓ_real i x with
          | some y =>
              rw [hlr] at hsim
              rw [hsim]
              have hmem : (⟨i, x⟩ : Oracles.Key O) ∈ Log.keysOf ℓ_sim := by
                by_contra hnot
                have hn := (Log.lookup_eq_none_iff_not_mem_keys ℓ_sim i x).mpr hnot
                rw [hsim] at hn; cases hn
              have hins : insert (⟨i, x⟩ : Oracles.Key O) seen = seen := by
                rw [hseen, Finset.insert_eq_of_mem hmem]
              exact ih y ℓ_sim ℓ_real patches (insert ⟨i, x⟩ seen) ⟨by rw [hins, hseen], hlook_eq⟩
          | none =>
              rw [hlr] at hsim
              rw [hsim]
              refine (O.dist i x).mean_congr fun y _ =>
                ih y (Log.snoc ℓ_sim i x y) (Log.snoc ℓ_real i x y) patches (insert ⟨i, x⟩ seen) ?_
              refine ⟨by rw [hseen, Log.keysOf_snoc], fun j z => ?_⟩
              by_cases heq : (⟨i, x⟩ : Oracles.Key O) = ⟨j, z⟩
              · cases heq
                rw [hlp, Log.lookup_snoc_of_none y hsim, Log.lookup_snoc_of_none y hlr]
              · rw [Log.lookup_snoc_ne heq, Log.lookup_snoc_ne heq]
                exact hlook_eq j z
  | program i x y k ih =>
      simp only [virtualize, evalSimMean]
      rcases hInv with ⟨hseen, hlook_eq⟩
      by_cases hmem : (⟨i, x⟩ : Oracles.Key O) ∈ seen
      · simp only [hmem, ↓reduceIte]
        have hmem_sim : (⟨i, x⟩ : Oracles.Key O) ∈ Log.keysOf ℓ_sim := hseen ▸ hmem
        cases hls : Log.lookup ℓ_sim i x with
        | none =>
            exact False.elim (hmem_sim |>
              (Log.lookup_eq_none_iff_not_mem_keys ℓ_sim i x).mp hls)
        | some _ =>
            exact ih ℓ_sim ℓ_real patches seen ⟨hseen, hlook_eq⟩
      · simp only [hmem, ↓reduceIte]
        have hnot_sim : (⟨i, x⟩ : Oracles.Key O) ∉ Log.keysOf ℓ_sim := hseen ▸ hmem
        have hls : Log.lookup ℓ_sim i x = none :=
          (Log.lookup_eq_none_iff_not_mem_keys ℓ_sim i x).mpr hnot_sim
        rw [hls]
        have hlp : Log.lookup patches i x = none := by
          have h := hlook_eq i x
          rw [hls] at h
          cases hp : Log.lookup patches i x with
          | none => rfl
          | some v => rw [hp] at h; cases h
        refine ih (Log.snoc ℓ_sim i x y) ℓ_real (Log.snoc patches i x y) (insert ⟨i, x⟩ seen) ?_
        refine ⟨by rw [hseen, Log.keysOf_snoc], fun j z => ?_⟩
        by_cases heq : (⟨i, x⟩ : Oracles.Key O) = ⟨j, z⟩
        · cases heq
          rw [Log.lookup_snoc_of_none y hls, Log.lookup_snoc_of_none y hlp]
        · rw [Log.lookup_snoc_ne heq, Log.lookup_snoc_ne heq]
          exact hlook_eq j z

/-- **Headline Theorem (`SimAlgo.evalSimMean_virtualize`):**
executing `s : SimAlgo O α` from `[]` has the exact same output expectation (`=`, zero error)
as running `virtualize ∅ [] s` inside `PAlgo O` from `[]`. -/
theorem evalSimMean_virtualize {α : Type} (s : SimAlgo O α) (g : α → ℝ) :
    evalSimMean s [] (fun _ a => g a) =
      evalMean (virtualize ∅ [] s) [] (fun _ res => g res.2.2) :=
  evalSimMean_virtualize_aux s [] [] [] ∅ virtInv_nil g

/-- `SimAlgo.ofVAlgo v` never calls `.program`, so `virtualize` preserves `patches` verbatim. -/
theorem everyLeaf_virtualize_ofVAlgo_patches {α : Type} (v : VAlgo O α)
    (seen : Finset (Oracles.Key O)) (patches ℓ : Log O) :
    EveryLeaf (virtualize seen patches (SimAlgo.ofVAlgo v)) ℓ
      (fun _ res => res.2.1 = patches) := by
  induction v generalizing seen ℓ with
  | pure _ => rfl
  | query i x k ih =>
      rw [ofVAlgo_query]
      simp only [virtualize]
      cases Log.lookup patches i x with
      | some y => exact ih y seen ℓ
      | none =>
          simp only [EveryLeaf]
          cases Log.lookup ℓ i x with
          | some y => exact ih y (insert ⟨i, x⟩ seen) ℓ
          | none => intro y _; exact ih y (insert ⟨i, x⟩ seen) (Log.snoc ℓ i x y)

/-- Every leaf of `(v : PAlgo O α)` evaluates `Log.runOnLog ℓ' v = some a`. -/
theorem everyLeaf_ofVAlgo_runOnLog {α : Type} (v : VAlgo O α) (ℓ : Log O) (hnd : Log.NodupKeys ℓ) :
    EveryLeaf (v : PAlgo O α) ℓ (fun ℓ' a => Log.NodupKeys ℓ' ∧ Log.runOnLog ℓ' v = some a) := by
  induction v generalizing ℓ with
  | pure a => exact ⟨hnd, rfl⟩
  | query i x k ih =>
      change EveryLeaf (.query i x (fun y => (k y : PAlgo O α))) ℓ _
      simp only [EveryLeaf]
      cases hlook : Log.lookup ℓ i x with
      | some y =>
          refine ((EveryLeaf.prefixOf (k y : PAlgo O α) ℓ).and (ih y ℓ hnd)).mono ?_
          rintro ℓ' a ⟨⟨suf, rfl⟩, hnd', hrun⟩
          refine ⟨hnd', ?_⟩
          simp only [Log.runOnLog, Log.lookup_append_of_some hlook, hrun]
      | none =>
          intro y _
          have hnd₁ := Log.nodupKeys_snoc_fresh y hnd hlook
          have hlook₁ := Log.lookup_snoc_of_none y hlook
          refine ((EveryLeaf.prefixOf (k y : PAlgo O α) (Log.snoc ℓ i x y)).and
            (ih y (Log.snoc ℓ i x y) hnd₁)).mono ?_
          rintro ℓ' a ⟨⟨suf, rfl⟩, hnd', hrun⟩
          refine ⟨hnd', ?_⟩
          simp only [Log.runOnLog, Log.lookup_append_of_some hlook₁, hrun]

/-- Running `virtualize seen patches (SimAlgo.ofVAlgo v)` followed immediately by `(v : PAlgo O α)`
guarantees on every leaf `ℓ_fin` that `runOnLog ℓ_fin v = some aReal` and, if `aSim ≠ aReal`,
`v` must query at least one key in `Log.keysOf patches`. -/
theorem everyLeaf_virtualize_and_real_verify {α : Type}
    (v : VAlgo O α) (seen : Finset (Oracles.Key O)) (patches ℓ : Log O) (hnd : Log.NodupKeys ℓ) :
    EveryLeaf
      (do
        let res ← virtualize seen patches (SimAlgo.ofVAlgo v)
        let aReal ← (v : PAlgo O α)
        Pure.pure (res.2.1, res.2.2, aReal))
      ℓ
      (fun ℓ_fin out =>
        out.1 = patches ∧
        Log.NodupKeys ℓ_fin ∧
        Log.runOnLog ℓ_fin v = some out.2.2 ∧
        (out.2.1 ≠ out.2.2 → VAlgo.TouchesKeys (Log.keysOf patches) ℓ_fin v)) := by
  induction v generalizing seen ℓ with
  | pure a =>
      exact ⟨rfl, hnd, rfl, fun hne => False.elim (hne rfl)⟩
  | query i x k ih =>
      rw [ofVAlgo_query]
      simp only [virtualize]
      cases hlp : Log.lookup patches i x with
      | some y =>
          have hmem : (⟨i, x⟩ : Oracles.Key O) ∈ Log.keysOf patches := by
            by_contra hnot
            have hn := (Log.lookup_eq_none_iff_not_mem_keys patches i x).mpr hnot
            rw [hlp] at hn; cases hn
          refine EveryLeaf.bind
            ((EveryLeaf.nodupKeys _ ℓ hnd).and
              (everyLeaf_virtualize_ofVAlgo_patches (k y) seen patches ℓ)) ?_
          rintro ℓ₁ res ⟨hnd₁, hpat⟩
          refine EveryLeaf.bind (everyLeaf_ofVAlgo_runOnLog (.query i x k) ℓ₁ hnd₁) ?_
          rintro ℓ_fin aReal ⟨hnd_fin, hrun_fin⟩
          exact ⟨hpat, hnd_fin, hrun_fin, fun _ => Or.inl hmem⟩
      | none =>
          change EveryLeaf
            (PAlgo.query i x (fun y => do
              let res ← virtualize (insert ⟨i, x⟩ seen) patches (SimAlgo.ofVAlgo (k y))
              let aReal ← (VAlgo.query i x k : PAlgo O α)
              Pure.pure (res.2.1, res.2.2, aReal))) ℓ _
          simp only [EveryLeaf]
          have runBranch : ∀ (y : O.Out i) (ℓ_mid : Log O),
              Log.NodupKeys ℓ_mid → Log.lookup ℓ_mid i x = some y →
              EveryLeaf
                (do
                  let res ← virtualize (insert ⟨i, x⟩ seen) patches (SimAlgo.ofVAlgo (k y))
                  let aReal ← (VAlgo.query i x k : PAlgo O α)
                  Pure.pure (res.2.1, res.2.2, aReal))
                ℓ_mid
                (fun ℓ_fin out =>
                  out.1 = patches ∧
                  Log.NodupKeys ℓ_fin ∧
                  Log.runOnLog ℓ_fin (.query i x k) = some out.2.2 ∧
                  (out.2.1 ≠ out.2.2 → VAlgo.TouchesKeys (Log.keysOf patches) ℓ_fin (.query i x k))) := by
            intro y ℓ_mid hnd_mid hlook_mid
            have hih := ih y (insert ⟨i, x⟩ seen) ℓ_mid hnd_mid
            let pv := virtualize (insert ⟨i, x⟩ seen) patches (SimAlgo.ofVAlgo (k y))
            suffices haux : ∀ (q : PAlgo O (Finset (Oracles.Key O) × Log O × α)) (ℓ₀ : Log O),
                Log.lookup ℓ₀ i x = some y →
                EveryLeaf
                  (do let res ← q; let aReal ← (k y : PAlgo O α); Pure.pure (res.2.1, res.2.2, aReal))
                  ℓ₀
                  (fun ℓ_fin out =>
                    out.1 = patches ∧
                    Log.NodupKeys ℓ_fin ∧
                    Log.runOnLog ℓ_fin (k y) = some out.2.2 ∧
                    (out.2.1 ≠ out.2.2 → VAlgo.TouchesKeys (Log.keysOf patches) ℓ_fin (k y))) →
                EveryLeaf
                  (do
                    let res ← q
                    let aReal ← (VAlgo.query i x k : PAlgo O α)
                    Pure.pure (res.2.1, res.2.2, aReal))
                  ℓ₀
                  (fun ℓ_fin out =>
                    out.1 = patches ∧
                    Log.NodupKeys ℓ_fin ∧
                    Log.runOnLog ℓ_fin (.query i x k) = some out.2.2 ∧
                    (out.2.1 ≠ out.2.2 → VAlgo.TouchesKeys (Log.keysOf patches) ℓ_fin (.query i x k))) by
              exact haux pv ℓ_mid hlook_mid hih
            intro q
            induction q with
            | pure res =>
                intro ℓ₀ hlook₀ hleaf
                change EveryLeaf (.query i x (fun y' => do
                  let aReal ← (k y' : PAlgo O α); Pure.pure (res.2.1, res.2.2, aReal))) ℓ₀ _
                simp only [EveryLeaf, hlook₀]
                refine ((EveryLeaf.prefixOf _ ℓ₀).and hleaf).mono ?_
                rintro ℓ_fin out ⟨⟨suf, rfl⟩, hpat, hnd_f, hrun_f, htouch⟩
                have hlook_f := Log.lookup_append_of_some (ℓ₂ := suf) hlook₀
                refine ⟨hpat, hnd_f, ?_, fun hne => Or.inr ⟨y, hlook_f, htouch hne⟩⟩
                simp only [Log.runOnLog, hlook_f, hrun_f]
            | sample d cont ihq =>
                intro ℓ₀ hlook₀ hleaf b hb
                exact ihq b ℓ₀ hlook₀ (hleaf b hb)
            | query j z cont ihq =>
                intro ℓ₀ hlook₀ hleaf
                simp only [Bind.bind, PAlgo.bind, EveryLeaf] at hleaf ⊢
                cases hlook_jz : Log.lookup ℓ₀ j z with
                | some w =>
                    rw [hlook_jz] at hleaf
                    exact ihq w ℓ₀ hlook₀ hleaf
                | none =>
                    rw [hlook_jz] at hleaf
                    intro w hw
                    have hlook₁ : Log.lookup (Log.snoc ℓ₀ j z w) i x = some y :=
                      Log.lookup_append_of_some hlook₀
                    exact ihq w (Log.snoc ℓ₀ j z w) hlook₁ (hleaf w hw)
          cases hlook : Log.lookup ℓ i x with
          | some y => exact runBranch y ℓ hnd hlook
          | none =>
              intro y _
              exact runBranch y (Log.snoc ℓ i x y)
                (Log.nodupKeys_snoc_fresh y hnd hlook) (Log.lookup_snoc_of_none y hlook)

end SimAlgo

/-! ## 3. Adaptive Multi-Query `CmaAdv` Zero-Knowledge Hybrid (`cma_real_vs_sim`) -/

namespace CmaAdv

variable {O : Oracles} {Msg Proof α : Type}

/-- Execute `c` against a programmable-ROM simulated signing oracle `simOracle : Msg → SimAlgo O Proof`. -/
def runSim (simOracle : Msg → SimAlgo O Proof) :
    CmaAdv O Msg Proof α → SimAlgo O (List Msg × α)
  | .pure a => Pure.pure ([], a)
  | .query i x k => .query i x (fun y => runSim simOracle (k y))
  | .sample d k => .sample d (fun b => runSim simOracle (k b))
  | .sign m k => do
      let σ ← simOracle m
      let (ms, a) ← runSim simOracle (k σ)
      Pure.pure (m :: ms, a)

theorem maxSigns_mono {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {c : CmaAdv O Msg Proof α}
    (hc : MaxSigns q₁ c) : MaxSigns q₂ c := by
  induction c generalizing q₁ q₂ with
  | pure _ => trivial
  | query _ _ _ ih => intro y; exact ih y hq (hc y)
  | sample _ _ ih => intro b; exact ih b hq (hc b)
  | sign _ _ ih =>
      cases q₁ with
      | zero => exact False.elim hc
      | succ q₁' =>
          cases q₂ with
          | zero => omega
          | succ q₂' => intro σ; exact ih σ (by omega) (hc σ)

/-- Bound on expected `εPost` work performed by `c.runReal signOracle` under `MaxSigns q` and `MaxQueries Q`. -/
theorem runReal_work_le
    (signOracle : Msg → PAlgo O Proof)
    {εPost : O.Idx → ℝ} {ratePost provePostCap : ℝ}
    (hrate0 : 0 ≤ ratePost) (hcap0 : 0 ≤ provePostCap)
    (hεPost : ∀ i, εPost i ≤ ratePost)
    (hsign_work : ∀ m ℓ, Log.NodupKeys ℓ →
      evalMean (signOracle m) ℓ (fun ℓ' _ => totalWork εPost ℓ' - totalWork εPost ℓ) ≤ provePostCap)
    {q Q : ℕ} (c : CmaAdv O Msg Proof α)
    (hq : MaxSigns q c) (hQ : MaxQueries Q c)
    (ℓ : Log O) (hnd : Log.NodupKeys ℓ) :
    evalMean (c.runReal signOracle) ℓ (fun ℓ' _ => totalWork εPost ℓ' - totalWork εPost ℓ) ≤
      (Q : ℝ) * ratePost + (q : ℝ) * provePostCap := by
  induction c generalizing q Q ℓ with
  | pure _ =>
      simp only [runReal, Pure.pure, evalMean, sub_self]
      positivity
  | sample d k ih =>
      simp only [runReal, evalMean]
      calc
        d.mean (fun b => evalMean ((k b).runReal signOracle) ℓ _)
            ≤ d.mean (fun _ => (Q : ℝ) * ratePost + (q : ℝ) * provePostCap) :=
              d.mean_mono fun b _ => ih b (hq b) (hQ b) ℓ hnd
        _ = (Q : ℝ) * ratePost + (q : ℝ) * provePostCap := d.mean_const _
  | query i x k ih =>
      cases Q with
      | zero => exact False.elim hQ
      | succ Q' =>
          simp only [runReal, evalMean]
          cases hlook : Log.lookup ℓ i x with
          | some y =>
              have h1 := ih y (hq y) (hQ y) ℓ hnd
              simp only [Nat.cast_add, Nat.cast_one]
              linarith
          | none =>
              calc
                (O.dist i x).mean (fun y =>
                  evalMean ((k y).runReal signOracle) (Log.snoc ℓ i x y)
                    (fun ℓ' _ => totalWork εPost ℓ' - totalWork εPost ℓ))
                    ≤ (O.dist i x).mean (fun _ =>
                        ratePost + ((Q' : ℝ) * ratePost + (q : ℝ) * provePostCap)) := by
                      apply (O.dist i x).mean_mono
                      intro y _
                      have hnd₁ := Log.nodupKeys_snoc_fresh y hnd hlook
                      have hih := ih y (hq y) (hQ y) (Log.snoc ℓ i x y) hnd₁
                      have hsplit : evalMean ((k y).runReal signOracle) (Log.snoc ℓ i x y)
                            (fun ℓ' _ => totalWork εPost ℓ' - totalWork εPost ℓ) =
                          evalMean ((k y).runReal signOracle) (Log.snoc ℓ i x y)
                            (fun ℓ' _ => (totalWork εPost ℓ' - totalWork εPost (Log.snoc ℓ i x y)) + εPost i) := by
                        refine evalMean.congr _ _ fun ℓ' _ => ?_
                        rw [totalWork_snoc]; ring
                      rw [hsplit, evalMean.add, evalMean.const]
                      linarith [hεPost i]
                _ = ((Q' + 1 : ℕ) : ℝ) * ratePost + (q : ℝ) * provePostCap := by
                      rw [(O.dist i x).mean_const]
                      push_cast; ring
  | sign m k ih =>
      cases q with
      | zero => exact False.elim hq
      | succ q' =>
          change evalMean (signOracle m >>= fun σ =>
            (k σ).runReal signOracle >>= fun r => Pure.pure (m :: r.1, r.2)) ℓ _ ≤ _
          rw [evalMean_freshWork_bind]
          have hhead := hsign_work m ℓ hnd
          have htail : evalMean (signOracle m) ℓ (fun ℓ₁ σ =>
                evalMean ((k σ).runReal signOracle >>= fun r => Pure.pure (m :: r.1, r.2)) ℓ₁
                  (fun ℓ₂ _ => totalWork εPost ℓ₂ - totalWork εPost ℓ₁)) ≤
              (Q : ℝ) * ratePost + (q' : ℝ) * provePostCap := by
            calc
              _ ≤ evalMean (signOracle m) ℓ (fun _ _ => (Q : ℝ) * ratePost + (q' : ℝ) * provePostCap) := by
                    refine evalMean.mono_ext (signOracle m) ℓ hnd fun ℓ₁ σ _ hnd₁ => ?_
                    rw [evalMean.bind_eq]
                    have heq : evalMean ((k σ).runReal signOracle) ℓ₁
                          (fun ℓ₂ r => evalMean (Pure.pure (m :: r.1, r.2) : PAlgo O _) ℓ₂
                            (fun ℓ₃ _ => totalWork εPost ℓ₃ - totalWork εPost ℓ₁)) =
                        evalMean ((k σ).runReal signOracle) ℓ₁
                          (fun ℓ₂ _ => totalWork εPost ℓ₂ - totalWork εPost ℓ₁) := rfl
                    rw [heq]
                    exact ih σ (hq σ) (hQ σ) ℓ₁ hnd₁
              _ = (Q : ℝ) * ratePost + (q' : ℝ) * provePostCap := evalMean.const _ _ _
          push_cast; linarith

end CmaAdv

/-- Closed-form adaptive multi-query ZK error bound for `q` signing queries and `Q` direct oracle queries. -/
def cmaZkBound (q Q : ℕ) (εStat postCap ratePre ratePost simPreCap provePostCap pre₀ : ℝ) : ℝ :=
  (q : ℝ) * (εStat + pre₀ + postCap) +
  (q : ℝ) * (Q : ℝ) * (ratePre + ratePost) +
  ((q : ℝ) * ((q : ℝ) - 1) / 2) * (simPreCap + provePostCap)

/-- **Headline Theorem (`cma_real_vs_sim`):**
Adaptive multi-query `ZeroKnowledgeFrom` hybrid theorem for `CmaAdv` — handles arbitrary adaptive
interleaving of `Q` random-oracle queries and `q` signing queries! -/
theorem cma_real_vs_sim {O : Oracles} {PK SK Msg Proof α : Type}
    {F : SK → PK}
    {sign : PK → SK → Msg → PAlgo O Proof}
    {sim : PK → Msg → SimAlgo O Proof}
    {εStat : ℝ} {εPre εPost : O.Idx → ℝ}
    (hzk : ZeroKnowledgeFrom (fun p : PK × Msg => fun sk : SK => F sk = p.1)
      (fun p sk => sign p.1 sk p.2) (fun p => sim p.1 p.2) εStat εPre εPost)
    {ratePre ratePost simPreCap provePostCap postCap : ℝ}
    (hratePre0 : 0 ≤ ratePre) (hratePost0 : 0 ≤ ratePost)
    (hsimCap0 : 0 ≤ simPreCap) (hproveCap0 : 0 ≤ provePostCap)
    (hεStat0 : 0 ≤ εStat) (hpostCap0 : 0 ≤ postCap)
    (hεPre0 : ∀ i, 0 ≤ εPre i)
    (hεPre : ∀ i, εPre i ≤ ratePre)
    (hεPost : ∀ i, εPost i ≤ ratePost)
    (hsim_pre : ∀ pk m ℓ₀, Log.NodupKeys ℓ₀ →
      evalSimMean (sim pk m) ℓ₀ (fun ℓ₁ _ => totalWork εPre ℓ₁ - totalWork εPre ℓ₀) ≤ simPreCap)
    (hprove_post : ∀ pk sk m ℓ₀, F sk = pk → Log.NodupKeys ℓ₀ →
      evalMean (sign pk sk m) ℓ₀ (fun ℓ₁ _ => totalWork εPost ℓ₁ - totalWork εPost ℓ₀) ≤ provePostCap)
    (pk : PK) (sk : SK) (hkey : F sk = pk)
    {q Q : ℕ} (c : CmaAdv O Msg Proof α)
    (hq : c.MaxSigns q) (hQ : c.MaxQueries Q)
    (ℓ₀ : Log O) (hnd : Log.NodupKeys ℓ₀)
    (D : (List Msg × α) → PAlgo O Bool)
    (hD : ∀ r ℓ, Log.NodupKeys ℓ →
      evalMean (D r) ℓ (fun ℓ' _ => totalWork εPost ℓ' - totalWork εPost ℓ) ≤ postCap) :
    |evalProb (c.runReal (sign pk sk) >>= D) ℓ₀ (fun _ b => b = true) -
      evalSimProb (c.runSim (sim pk) >>= fun r => SimAlgo.ofPAlgo (D r))
        ℓ₀ (fun _ b => b = true)| ≤
      cmaZkBound q Q εStat postCap ratePre ratePost simPreCap provePostCap (totalWork εPre ℓ₀) := by
  have hpre0_nonneg : ∀ ℓ : Log O, 0 ≤ totalWork εPre ℓ := by
    intro ℓ
    induction ℓ with
    | nil => simp [totalWork]
    | cons e _ ih =>
        unfold totalWork at ih ⊢
        simp only [List.map_cons, List.sum_cons]
        linarith [hεPre0 e.idx]
  have hbound_nonneg : ∀ q' Q' : ℕ, ∀ ℓ : Log O,
      0 ≤ cmaZkBound q' Q' εStat postCap ratePre ratePost simPreCap provePostCap (totalWork εPre ℓ) := by
    intro q' Q' ℓ
    unfold cmaZkBound
    have hq2 : 0 ≤ (q' : ℝ) * ((q' : ℝ) - 1) / 2 := by
      cases q' with
      | zero => norm_num
      | succ n =>
          have heq : ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 =
              (n : ℝ) * ((n : ℝ) + 1) / 2 := by push_cast; ring
          rw [heq]; positivity
    have h1 : 0 ≤ (q' : ℝ) * (εStat + totalWork εPre ℓ + postCap) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [hpre0_nonneg ℓ])
    have h2 : 0 ≤ (q' : ℝ) * (Q' : ℝ) * (ratePre + ratePost) := by positivity
    have h3 : 0 ≤ ((q' : ℝ) * ((q' : ℝ) - 1) / 2) * (simPreCap + provePostCap) :=
      mul_nonneg hq2 (by linarith)
    linarith
  induction c generalizing q Q ℓ₀ D with
  | pure a =>
      have hLHS : evalProb (Pure.pure ([], a) >>= D) ℓ₀ (fun _ b => b = true) -
          evalSimProb (Pure.pure ([], a) >>= fun r => SimAlgo.ofPAlgo (D r)) ℓ₀ (fun _ b => b = true) = 0 := by
        simp [evalSimProb, evalSimMean.ofPAlgo_eq, evalProb]
      dsimp only [CmaAdv.runReal, CmaAdv.runSim]
      rw [hLHS, abs_zero]
      exact hbound_nonneg q Q ℓ₀
  | sample d k ih =>
      dsimp only [CmaAdv.runReal, CmaAdv.runSim]
      have hR : evalProb (PAlgo.sample d (fun b => (k b).runReal (sign pk sk)) >>= D) ℓ₀
            (fun _ b => b = true) =
          d.mean (fun b => evalProb ((k b).runReal (sign pk sk) >>= D) ℓ₀
            (fun _ b => b = true)) := rfl
      have hI : evalSimProb (SimAlgo.sample d (fun b => (k b).runSim (sim pk)) >>=
            fun r => SimAlgo.ofPAlgo (D r)) ℓ₀ (fun _ b => b = true) =
          d.mean (fun b => evalSimProb ((k b).runSim (sim pk) >>=
            fun r => SimAlgo.ofPAlgo (D r)) ℓ₀ (fun _ b => b = true)) := rfl
      rw [hR, hI, ← d.mean_sub]
      refine (d.abs_mean_le _).trans ?_
      refine (d.mean_mono fun b _ => ih b (hq b) (hQ b) ℓ₀ hnd D hD).trans ?_
      rw [d.mean_const]
  | query i x k ih =>
      cases Q with
      | zero => exact False.elim hQ
      | succ Q' =>
          dsimp only [CmaAdv.runReal, CmaAdv.runSim]
          have hR_bind : (PAlgo.query i x (fun y => (k y).runReal (sign pk sk)) >>= D) =
              PAlgo.query i x (fun y => (k y).runReal (sign pk sk) >>= D) := rfl
          have hI_bind : (SimAlgo.query i x (fun y => (k y).runSim (sim pk)) >>=
                fun r => SimAlgo.ofPAlgo (D r)) =
              SimAlgo.query i x (fun y => (k y).runSim (sim pk) >>=
                fun r => SimAlgo.ofPAlgo (D r)) := rfl
          rw [hR_bind, hI_bind]
          unfold evalProb evalSimProb
          simp only [evalMean, evalSimMean]
          cases hlook : Log.lookup ℓ₀ i x with
          | some y =>
              have hih := ih y (hq y) (hQ y) ℓ₀ hnd D hD
              refine hih.trans ?_
              unfold cmaZkBound
              push_cast
              have hnn : 0 ≤ (q : ℝ) * (ratePre + ratePost) := by positivity
              linarith
          | none =>
              rw [← (O.dist i x).mean_sub]
              refine ((O.dist i x).abs_mean_le _).trans ?_
              refine ((O.dist i x).mean_mono fun y _ => ?_).trans
                ((O.dist i x).mean_const _).le
              have hnd₁ := Log.nodupKeys_snoc_fresh y hnd hlook
              have hih := ih y (hq y) (hQ y) (Log.snoc ℓ₀ i x y) hnd₁ D hD
              refine hih.trans ?_
              unfold cmaZkBound
              rw [totalWork_snoc]
              push_cast
              have hle1 : (q : ℝ) * εPre i ≤ (q : ℝ) * ratePre :=
                mul_le_mul_of_nonneg_left (hεPre i) (Nat.cast_nonneg _)
              have hle2 : 0 ≤ (q : ℝ) * ratePost := by positivity
              linarith
  | sign m k ih =>
      cases q with
      | zero => exact False.elim hq
      | succ q' =>
          let Dtail : Proof → PAlgo O Bool := fun σ =>
            (k σ).runReal (sign pk sk) >>= fun r => D (m :: r.1, r.2)
          have hR_eq : ((CmaAdv.sign m k).runReal (sign pk sk) >>= D) =
              (sign pk sk m >>= Dtail) := by
            simp [CmaAdv.runReal, Dtail, bind_assoc]
          have hI_eq : ((CmaAdv.sign m k).runSim (sim pk) >>=
                fun r => SimAlgo.ofPAlgo (D r)) =
              (sim pk m >>= fun σ => (k σ).runSim (sim pk) >>=
                fun r => SimAlgo.ofPAlgo (D (m :: r.1, r.2))) := by
            simp [CmaAdv.runSim, bind_assoc]
          rw [hR_eq, hI_eq]
          -- Hybrid Hop 0 → 1: replace head `sign pk sk m` with `sim pk m` via `ZeroKnowledgeFrom`!
          have h01 := hzk (pk, m) sk hkey ℓ₀ hnd Dtail
          have hpost_Dtail : postWorkFrom εPost (sim pk m) ℓ₀ Dtail ≤
              (Q : ℝ) * ratePost + (q' : ℝ) * provePostCap + postCap := by
            unfold postWorkFrom
            calc
              _ ≤ evalSimMean (sim pk m) ℓ₀
                    (fun _ _ => (Q : ℝ) * ratePost + (q' : ℝ) * provePostCap + postCap) := by
                    refine evalSimMean.mono_ext (sim pk m) ℓ₀ hnd fun ℓ₁ σ _ hnd₁ => ?_
                    dsimp only [Dtail]
                    rw [evalMean_freshWork_bind]
                    have hw1 := CmaAdv.runReal_work_le (sign pk sk)
                      hratePost0 hproveCap0 hεPost
                      (fun m' ℓ h => hprove_post pk sk m' ℓ hkey h)
                      (k σ) (hq σ) (hQ σ) ℓ₁ hnd₁
                    have hw2 : evalMean ((k σ).runReal (sign pk sk)) ℓ₁ (fun ℓ₂ r =>
                          evalMean (D (m :: r.1, r.2)) ℓ₂
                            (fun ℓ₃ _ => totalWork εPost ℓ₃ - totalWork εPost ℓ₂)) ≤ postCap := by
                      calc
                        _ ≤ evalMean ((k σ).runReal (sign pk sk)) ℓ₁ (fun _ _ => postCap) :=
                              evalMean.mono_ext _ ℓ₁ hnd₁ fun ℓ₂ r _ hnd₂ => hD (m :: r.1, r.2) ℓ₂ hnd₂
                        _ = postCap := evalMean.const _ _ _
                    linarith
              _ = (Q : ℝ) * ratePost + (q' : ℝ) * provePostCap + postCap := evalSimMean.const _ _ _
          -- Hybrid Hop 1 → 2: apply IH to `k σ` inside `evalSimMean (sim pk m)`!
          have h12 :
              |evalSimProb (sim pk m >>= fun σ => SimAlgo.ofPAlgo (Dtail σ)) ℓ₀ (fun _ b => b = true) -
                evalSimProb (sim pk m >>= fun σ => (k σ).runSim (sim pk) >>=
                  fun r => SimAlgo.ofPAlgo (D (m :: r.1, r.2))) ℓ₀ (fun _ b => b = true)| ≤
              cmaZkBound q' Q εStat postCap ratePre ratePost simPreCap provePostCap
                (totalWork εPre ℓ₀) + (q' : ℝ) * simPreCap := by
            have hbind1 : evalSimProb (sim pk m >>= fun σ => SimAlgo.ofPAlgo (Dtail σ)) ℓ₀
                  (fun _ b => b = true) =
                evalSimMean (sim pk m) ℓ₀
                  (fun ℓ₁ σ => evalSimProb (SimAlgo.ofPAlgo (Dtail σ)) ℓ₁ (fun _ b => b = true)) :=
              evalSimMean.bind_eq _ _ ℓ₀ _
            have hbind2 : evalSimProb (sim pk m >>= fun σ => (k σ).runSim (sim pk) >>=
                  fun r => SimAlgo.ofPAlgo (D (m :: r.1, r.2))) ℓ₀ (fun _ b => b = true) =
                evalSimMean (sim pk m) ℓ₀ (fun ℓ₁ σ =>
                  evalSimProb ((k σ).runSim (sim pk) >>=
                    fun r => SimAlgo.ofPAlgo (D (m :: r.1, r.2))) ℓ₁ (fun _ b => b = true)) :=
              evalSimMean.bind_eq _ _ ℓ₀ _
            rw [hbind1, hbind2, ← evalSimMean.sub]
            calc
              _ ≤ evalSimMean (sim pk m) ℓ₀ (fun ℓ₁ σ =>
                    |evalSimProb (SimAlgo.ofPAlgo (Dtail σ)) ℓ₁ (fun _ b => b = true) -
                     evalSimProb ((k σ).runSim (sim pk) >>=
                       fun r => SimAlgo.ofPAlgo (D (m :: r.1, r.2))) ℓ₁
                       (fun _ b => b = true)|) :=
                    evalSimMean.abs_le_mean_abs (sim pk m) ℓ₀ _
              _ ≤ evalSimMean (sim pk m) ℓ₀ (fun ℓ₁ _ =>
                    cmaZkBound q' Q εStat postCap ratePre ratePost simPreCap provePostCap
                      (totalWork εPre ℓ₁)) := by
                    refine evalSimMean.mono_ext (sim pk m) ℓ₀ hnd fun ℓ₁ σ _ hnd₁ => ?_
                    have hofP : evalSimProb (SimAlgo.ofPAlgo (Dtail σ)) ℓ₁ (fun _ b => b = true) =
                        evalProb (Dtail σ) ℓ₁ (fun _ b => b = true) :=
                      evalSimMean.ofPAlgo_eq (Dtail σ) ℓ₁ _
                    rw [hofP]
                    exact ih σ (hq σ) (hQ σ) ℓ₁ hnd₁
                      (fun r => D (m :: r.1, r.2)) (fun r ℓ h => hD (m :: r.1, r.2) ℓ h)
              _ = cmaZkBound q' Q εStat postCap ratePre ratePost simPreCap provePostCap
                    (totalWork εPre ℓ₀) +
                  (q' : ℝ) * evalSimMean (sim pk m) ℓ₀
                    (fun ℓ₁ _ => totalWork εPre ℓ₁ - totalWork εPre ℓ₀) := by
                    have hrew : evalSimMean (sim pk m) ℓ₀ (fun ℓ₁ _ =>
                          cmaZkBound q' Q εStat postCap ratePre ratePost simPreCap provePostCap
                            (totalWork εPre ℓ₁)) =
                        evalSimMean (sim pk m) ℓ₀ (fun ℓ₁ _ =>
                          cmaZkBound q' Q εStat postCap ratePre ratePost simPreCap provePostCap
                            (totalWork εPre ℓ₀) +
                          (q' : ℝ) * (totalWork εPre ℓ₁ - totalWork εPre ℓ₀)) := by
                      refine evalSimMean.congr (sim pk m) ℓ₀ fun ℓ₁ _ => ?_
                      unfold cmaZkBound; ring
                    rw [hrew, evalSimMean.add, evalSimMean.const, evalSimMean.scale]
              _ ≤ cmaZkBound q' Q εStat postCap ratePre ratePost simPreCap provePostCap
                    (totalWork εPre ℓ₀) + (q' : ℝ) * simPreCap := by
                    have hm : (q' : ℝ) *
                        evalSimMean (sim pk m) ℓ₀ (fun ℓ₁ _ => totalWork εPre ℓ₁ - totalWork εPre ℓ₀) ≤
                        (q' : ℝ) * simPreCap :=
                      mul_le_mul_of_nonneg_left (hsim_pre pk m ℓ₀ hnd) (Nat.cast_nonneg _)
                    linarith
          have htri := abs_sub_le
            (evalProb (sign pk sk m >>= Dtail) ℓ₀ (fun _ b => b = true))
            (evalSimProb (sim pk m >>= fun σ => SimAlgo.ofPAlgo (Dtail σ)) ℓ₀ (fun _ b => b = true))
            (evalSimProb (sim pk m >>= fun σ => (k σ).runSim (sim pk) >>=
              fun r => SimAlgo.ofPAlgo (D (m :: r.1, r.2))) ℓ₀ (fun _ b => b = true))
          unfold cmaZkBound at h12 ⊢
          push_cast
          have hqQ : 0 ≤ (Q : ℝ) * ratePre := by positivity
          linarith

/-! ## 4. Master Generic Black-Box EUF-CMA → Preimage Inversion Theorem (`eufCma_le_owf`) -/

/-- Virtualized simulated CMA execution (returning `(patches, queried, mStar, σStar, okSim, okReal)`). -/
def virtCmaBody {O : Oracles} {PK Msg Proof : Type}
    (sim : PK → Msg → SimAlgo O Proof)
    (verify : PK → Msg → Proof → VAlgo O Bool)
    (adv : PK → CmaAdv O Msg Proof (Msg × Proof))
    (pk : PK) : PAlgo O (Log O × List Msg × Msg × Proof × Bool × Bool) := do
  let r₁ ← SimAlgo.virtualize ∅ [] ((adv pk).runSim (sim pk))
  let patches := r₁.2.1
  let queried := r₁.2.2.1
  let mStar := r₁.2.2.2.1
  let σStar := r₁.2.2.2.2
  let r₂ ← SimAlgo.virtualize ∅ patches (SimAlgo.ofVAlgo (verify pk mStar σStar))
  let okReal ← (verify pk mStar σStar : PAlgo O Bool)
  Pure.pure (patches, queried, mStar, σStar, r₂.2.2, okReal)

/-- Explicit straight-line OWF preimage inverter built from any `EUF-CMA` adversary `adv`:
1. Runs `adv pk` against the virtualized ZK simulator `sim pk` (using **zero** secret key `sk`!),
2. Replays `verify pk mStar σStar` on the real ROM while self-logging `ℓ_self`,
3. Runs `extract pk mStar σStar ℓ_self` (falling back to `skDist` if `none`). -/
def owfInverter {O : Oracles} {PK SK Msg Proof : Type}
    (skDist : Draw SK)
    (sim : PK → Msg → SimAlgo O Proof)
    (verify : PK → Msg → Proof → VAlgo O Bool)
    (extract : PK → Msg → Proof → Log O → Option SK)
    (adv : PK → CmaAdv O Msg Proof (Msg × Proof))
    (pk : PK) : PAlgo O SK := do
  let logged ← (virtCmaBody sim verify adv pk).withLog []
  let ℓ_self := logged.1
  let mStar := logged.2.2.2.1
  let σStar := logged.2.2.2.2.1
  match extract pk mStar σStar ℓ_self with
  | some sk' => Pure.pure sk'
  | none => PAlgo.draw skDist

/-- Cross-message patch-splice event on `virtCmaBody`: `mStar ∉ queried`, yet `verify pk mStar σStar`
queries at least one oracle key that `sim` patched during the signing queries on `queried`. -/
def CrossPatchEvent {O : Oracles} {PK Msg Proof : Type} [DecidableEq Msg]
    (verify : PK → Msg → Proof → VAlgo O Bool)
    (pk : PK) (ℓ : Log O) (out : Log O × List Msg × Msg × Proof × Bool × Bool) : Prop :=
  out.2.2.1 ∉ out.2.1 ∧
    VAlgo.TouchesKeys (Log.keysOf out.1) ℓ (verify pk out.2.2.1 out.2.2.2.1)

private theorem virtCmaBody_sim_prob_eq {O : Oracles} {PK Msg Proof : Type} [DecidableEq Msg]
    (sim : PK → Msg → SimAlgo O Proof)
    (verify : PK → Msg → Proof → VAlgo O Bool)
    (adv : PK → CmaAdv O Msg Proof (Msg × Proof))
    (pk : PK) :
    evalSimProb
      ((adv pk).runSim (sim pk) >>= fun r =>
        SimAlgo.ofPAlgo (do
          let ok ← (verify pk r.2.1 r.2.2 : PAlgo O Bool)
          Pure.pure (decide (r.2.1 ∉ r.1) && ok)))
      [] (fun _ b => b = true) =
    evalProb (virtCmaBody sim verify adv pk) []
      (fun _ out => out.2.2.1 ∉ out.2.1 ∧ out.2.2.2.2.1 = true) := by
  let sCombined : SimAlgo O (List Msg × Msg × Proof × Bool) :=
    (adv pk).runSim (sim pk) >>= fun r =>
      SimAlgo.ofVAlgo (verify pk r.2.1 r.2.2) >>= fun okSim =>
        Pure.pure (r.1, r.2.1, r.2.2, okSim)
  have h1 :
      evalSimProb
        ((adv pk).runSim (sim pk) >>= fun r =>
          SimAlgo.ofPAlgo (do
            let ok ← (verify pk r.2.1 r.2.2 : PAlgo O Bool)
            Pure.pure (decide (r.2.1 ∉ r.1) && ok)))
        [] (fun _ b => b = true) =
      evalSimMean sCombined []
        (fun _ r => if (r.2.1 ∉ r.1 ∧ r.2.2.2 = true) then 1 else 0) := by
    unfold evalSimProb sCombined SimAlgo.ofVAlgo
    rw [evalSimMean.bind_eq, evalSimMean.bind_eq]
    refine evalSimMean.congr _ [] fun ℓ₁ r => ?_
    rw [SimAlgo.ofPAlgo_bind, evalSimMean.bind_eq, evalSimMean.bind_eq]
    refine evalSimMean.congr _ ℓ₁ fun _ ok => ?_
    simp only [SimAlgo.ofPAlgo, Pure.pure, evalSimMean]
    by_cases hm : r.2.1 ∉ r.1 <;> cases ok <;> simp [hm]
  rw [h1, SimAlgo.evalSimMean_virtualize sCombined]
  have hseen_irrel : ∀ {α : Type} (v : VAlgo O α) (s₁ s₂ : Finset (Oracles.Key O))
      (patches ℓ : Log O) (f : Log O → Log O × α → ℝ),
      evalMean (SimAlgo.virtualize s₁ patches (SimAlgo.ofVAlgo v)) ℓ (fun ℓ' r => f ℓ' (r.2.1, r.2.2)) =
      evalMean (SimAlgo.virtualize s₂ patches (SimAlgo.ofVAlgo v)) ℓ (fun ℓ' r => f ℓ' (r.2.1, r.2.2)) := by
    intro α v
    induction v with
    | pure _ => intros; rfl
    | query i x k ih =>
        intro s₁ s₂ patches ℓ f
        rw [SimAlgo.ofVAlgo_query]
        simp only [SimAlgo.virtualize]
        cases Log.lookup patches i x with
        | some y => exact ih y s₁ s₂ patches ℓ f
        | none =>
            simp only [evalMean]
            cases Log.lookup ℓ i x with
            | some y => exact ih y _ _ patches ℓ f
            | none => exact (O.dist i x).mean_congr fun y _ => ih y _ _ patches _ f
  dsimp only [sCombined]
  rw [SimAlgo.virtualize_bind, evalMean.bind_eq]
  unfold evalProb virtCmaBody
  rw [evalMean.bind_eq]
  refine evalMean.congr _ [] fun ℓ₁ r₁ => ?_
  rw [SimAlgo.virtualize_bind, evalMean.bind_eq, evalMean.bind_eq]
  have hLHS :
      evalMean (SimAlgo.virtualize r₁.1 r₁.2.1 (SimAlgo.ofVAlgo (verify pk r₁.2.2.2.1 r₁.2.2.2.2))) ℓ₁
        (fun ℓ' a => evalMean
          (SimAlgo.virtualize a.1 a.2.1 (Pure.pure (r₁.2.2.1, r₁.2.2.2.1, r₁.2.2.2.2, a.2.2))) ℓ'
          (fun _ res => if res.2.2.2.1 ∉ res.2.2.1 ∧ res.2.2.2.2.2 = true then (1 : ℝ) else 0)) =
      evalMean (SimAlgo.virtualize r₁.1 r₁.2.1 (SimAlgo.ofVAlgo (verify pk r₁.2.2.2.1 r₁.2.2.2.2))) ℓ₁
        (fun _ a => if r₁.2.2.2.1 ∉ r₁.2.2.1 ∧ a.2.2 = true then 1 else 0) :=
    evalMean.congr _ ℓ₁ fun _ _ => rfl
  refine (hLHS.trans (hseen_irrel (verify pk r₁.2.2.2.1 r₁.2.2.2.2) r₁.1 ∅ r₁.2.1 ℓ₁
    (fun _ p => if r₁.2.2.2.1 ∉ r₁.2.2.1 ∧ p.2 = true then 1 else 0))).trans ?_
  refine evalMean.congr _ ℓ₁ fun ℓ₂ r₂ => ?_
  rw [evalMean.bind_eq]
  symm
  refine (evalMean.congr _ ℓ₂ fun _ okReal => ?_).trans (evalMean.const _ ℓ₂ _)
  dsimp only [Pure.pure, evalMean]
  by_cases hm : r₁.2.2.2.1 ∉ r₁.2.2.1 <;> cases r₂.2.2 <;> simp [hm]

/-- **Master Black-Box Theorem (`eufCma_le_owf`):**
For any preimage function `F : SK → PK` and any ROM proof system `(sign, verify, sim, extract)`
for `Rel (pk, _m) sk := (F sk = pk)` satisfying `ZeroKnowledgeFrom` and `AdaptiveKnowledgeSound`,
any adaptive `EUF-CMA` adversary making at most `q` signing queries and `Q` direct oracle queries
yields an explicit preimage inverter `owfInverter` satisfying:
`Pr[eufCmaGame] ≤ Pr[owfGame owfInverter] + ε_ZK + ε_Sound + ε_Splice`! -/
theorem eufCma_le_owf {O : Oracles} {PK SK Msg Proof : Type}
    [DecidableEq PK] [DecidableEq Msg]
    (skDist : Draw SK) (F : SK → PK)
    (sign : PK → SK → Msg → PAlgo O Proof)
    (verify : PK → Msg → Proof → VAlgo O Bool)
    (sim : PK → Msg → SimAlgo O Proof)
    (extract : PK → Msg → Proof → Log O → Option SK)
    {εStat : ℝ} {εPre εPost : O.Idx → ℝ} {εSound : Log O → ℝ}
    (hzk : ZeroKnowledgeFrom (fun p : PK × Msg => fun sk : SK => F sk = p.1)
      (fun p sk => sign p.1 sk p.2) (fun p => sim p.1 p.2) εStat εPre εPost)
    (hsound : AdaptiveKnowledgeSound (fun p : PK × Msg => fun sk : SK => F sk = p.1)
      (fun p => verify p.1 p.2) (fun p => extract p.1 p.2) εSound)
    {ratePre ratePost simPreCap provePostCap verPostCap : ℝ}
    (hratePre0 : 0 ≤ ratePre) (hratePost0 : 0 ≤ ratePost)
    (hsimCap0 : 0 ≤ simPreCap) (hproveCap0 : 0 ≤ provePostCap)
    (hεStat0 : 0 ≤ εStat) (hverCap0 : 0 ≤ verPostCap)
    (hεPre0 : ∀ i, 0 ≤ εPre i)
    (hεPre : ∀ i, εPre i ≤ ratePre)
    (hεPost : ∀ i, εPost i ≤ ratePost)
    (hsim_pre : ∀ pk m ℓ₀, Log.NodupKeys ℓ₀ →
      evalSimMean (sim pk m) ℓ₀ (fun ℓ₁ _ => totalWork εPre ℓ₁ - totalWork εPre ℓ₀) ≤ simPreCap)
    (hprove_post : ∀ pk sk m ℓ₀, F sk = pk → Log.NodupKeys ℓ₀ →
      evalMean (sign pk sk m) ℓ₀ (fun ℓ₁ _ => totalWork εPost ℓ₁ - totalWork εPost ℓ₀) ≤ provePostCap)
    (hver_post : ∀ pk m σ ℓ₀, Log.NodupKeys ℓ₀ →
      evalMean (verify pk m σ : PAlgo O Bool) ℓ₀
        (fun ℓ₁ _ => totalWork εPost ℓ₁ - totalWork εPost ℓ₀) ≤ verPostCap)
    {q Q : ℕ} (adv : PK → CmaAdv O Msg Proof (Msg × Proof))
    (hq : ∀ pk, (adv pk).MaxSigns q)
    (hQ : ∀ pk, (adv pk).MaxQueries Q) :
    evalProb (eufCmaGame skDist F sign verify adv) [] (fun _ b => b = true) ≤
      evalProb (owfGame skDist F (owfInverter skDist sim verify extract adv)) []
        (fun _ b => b = true) +
      cmaZkBound q Q εStat verPostCap ratePre ratePost simPreCap provePostCap 0 +
      skDist.mean (fun sk =>
        evalMean (virtCmaBody sim verify adv (F sk)) [] (fun ℓ' _ => εSound ℓ')) +
      skDist.mean (fun sk =>
        evalProb (virtCmaBody sim verify adv (F sk)) [] (CrossPatchEvent verify (F sk))) := by
  have heuf_eq :
      evalProb (eufCmaGame skDist F sign verify adv) [] (fun _ b => b = true) =
      skDist.mean (fun sk =>
        evalProb ((adv (F sk)).runReal (sign (F sk) sk) >>= fun r => do
          let ok ← (verify (F sk) r.2.1 r.2.2 : PAlgo O Bool)
          Pure.pure (decide (r.2.1 ∉ r.1) && ok)) [] (fun _ b => b = true)) := by
    unfold eufCmaGame evalProb
    simp only [PAlgo.draw, Bind.bind, PAlgo.bind, evalMean]
  have howf_eq :
      evalProb (owfGame skDist F (owfInverter skDist sim verify extract adv)) []
        (fun _ b => b = true) =
      skDist.mean (fun sk =>
        evalProb (do
          let sk' ← owfInverter skDist sim verify extract adv (F sk)
          Pure.pure (decide (F sk' = F sk))) [] (fun _ b => b = true)) := by
    unfold owfGame evalProb
    simp only [PAlgo.draw, Bind.bind, PAlgo.bind, evalMean]
  rw [heuf_eq, howf_eq]
  have hpt : ∀ sk : SK,
      evalProb ((adv (F sk)).runReal (sign (F sk) sk) >>= fun r => do
        let ok ← (verify (F sk) r.2.1 r.2.2 : PAlgo O Bool)
        Pure.pure (decide (r.2.1 ∉ r.1) && ok)) [] (fun _ b => b = true) ≤
      evalProb (do
        let sk' ← owfInverter skDist sim verify extract adv (F sk)
        Pure.pure (decide (F sk' = F sk))) [] (fun _ b => b = true) +
      cmaZkBound q Q εStat verPostCap ratePre ratePost simPreCap provePostCap 0 +
      evalMean (virtCmaBody sim verify adv (F sk)) [] (fun ℓ' _ => εSound ℓ') +
      evalProb (virtCmaBody sim verify adv (F sk)) [] (CrossPatchEvent verify (F sk)) := by
    intro sk
    let pk := F sk
    have hD_cap : ∀ (r : List Msg × (Msg × Proof)) (ℓ : Log O), Log.NodupKeys ℓ →
        evalMean (do let ok ← (verify pk r.2.1 r.2.2 : PAlgo O Bool)
                     Pure.pure (decide (r.2.1 ∉ r.1) && ok)) ℓ
          (fun ℓ' _ => totalWork εPost ℓ' - totalWork εPost ℓ) ≤ verPostCap := by
      intro r ℓ hnd
      rw [evalMean_freshWork_bind]
      have h1 := hver_post pk r.2.1 r.2.2 ℓ hnd
      have h2 : evalMean (verify pk r.2.1 r.2.2 : PAlgo O Bool) ℓ (fun ℓ₁ ok =>
            evalMean (Pure.pure (decide (r.2.1 ∉ r.1) && ok) : PAlgo O Bool) ℓ₁
              (fun ℓ₂ _ => totalWork εPost ℓ₂ - totalWork εPost ℓ₁)) = 0 := by
        have hc : ∀ ℓ₁ (ok : Bool),
            evalMean (Pure.pure (decide (r.2.1 ∉ r.1) && ok) : PAlgo O Bool) ℓ₁
              (fun ℓ₂ _ => totalWork εPost ℓ₂ - totalWork εPost ℓ₁) = 0 := by
          intro ℓ₁ _; exact sub_self _
        rw [evalMean.congr _ ℓ hc]
        exact evalMean.const _ _ 0
      linarith
    have hhop1 := cma_real_vs_sim hzk hratePre0 hratePost0 hsimCap0 hproveCap0 hεStat0 hverCap0
      hεPre0 hεPre hεPost hsim_pre hprove_post pk sk rfl (adv pk) (hq pk) (hQ pk) []
      Log.nodupKeys_nil _ hD_cap
    simp only [totalWork_nil] at hhop1
    have hhop2 := virtCmaBody_sim_prob_eq sim verify adv pk
    have hleaf_split :
        EveryLeaf (virtCmaBody sim verify adv pk) [] (fun ℓ_fin out =>
          (out.2.2.1 ∉ out.2.1 ∧ out.2.2.2.2.1 = true) →
          (∃ sk', extract pk out.2.2.1 out.2.2.2.1 ℓ_fin = some sk' ∧ F sk' = pk) ∨
          (out.2.2.2.2.2 = true ∧
            ¬ ∃ sk', extract pk out.2.2.1 out.2.2.2.1 ℓ_fin = some sk' ∧ F sk' = pk) ∨
          CrossPatchEvent verify pk ℓ_fin out) := by
      unfold virtCmaBody
      refine EveryLeaf.bind (EveryLeaf.nodupKeys _ [] Log.nodupKeys_nil) ?_
      intro ℓ₁ r₁ hnd₁
      let patches := r₁.2.1
      let queried := r₁.2.2.1
      let mStar := r₁.2.2.2.1
      let σStar := r₁.2.2.2.2
      let innerVerify : PAlgo O (Log O × Bool × Bool) := do
        let res ← SimAlgo.virtualize ∅ patches (SimAlgo.ofVAlgo (verify pk mStar σStar))
        let aReal ← (verify pk mStar σStar : PAlgo O Bool)
        Pure.pure (res.2.1, res.2.2, aReal)
      have hv : EveryLeaf innerVerify ℓ₁ _ :=
        SimAlgo.everyLeaf_virtualize_and_real_verify (verify pk mStar σStar) ∅ patches ℓ₁ hnd₁
      have halign :
          (do
            let r₂ ← SimAlgo.virtualize ∅ patches (SimAlgo.ofVAlgo (verify pk mStar σStar))
            let okReal ← (verify pk mStar σStar : PAlgo O Bool)
            Pure.pure (patches, queried, mStar, σStar, r₂.2.2, okReal)) =
          (innerVerify >>= fun out =>
            Pure.pure (patches, queried, mStar, σStar, out.2.1, out.2.2)) := by
        simp only [innerVerify, bind_assoc, pure_bind]
      change EveryLeaf
        (do
          let r₂ ← SimAlgo.virtualize ∅ patches (SimAlgo.ofVAlgo (verify pk mStar σStar))
          let okReal ← (verify pk mStar σStar : PAlgo O Bool)
          Pure.pure (patches, queried, mStar, σStar, r₂.2.2, okReal)) ℓ₁ _
      rw [halign]
      refine EveryLeaf.bind hv ?_
      rintro ℓ_fin ⟨_, okSim, okReal⟩ ⟨_, _, _, htouch⟩ ⟨hm, hokSim⟩
      dsimp only at hm hokSim
      by_cases hokReal : okReal = true
      · by_cases hex : ∃ sk', extract pk mStar σStar ℓ_fin = some sk' ∧ F sk' = pk
        · exact Or.inl hex
        · exact Or.inr (Or.inl ⟨hokReal, hex⟩)
      · have hne : okSim ≠ okReal := by rw [hokSim]; exact fun h => hokReal h.symm
        exact Or.inr (Or.inr ⟨hm, htouch hne⟩)
    have hprob_split :
        evalProb (virtCmaBody sim verify adv pk) []
          (fun _ out => out.2.2.1 ∉ out.2.1 ∧ out.2.2.2.2.1 = true) ≤
        evalProb (virtCmaBody sim verify adv pk) []
          (fun ℓ_fin out => ∃ sk', extract pk out.2.2.1 out.2.2.2.1 ℓ_fin = some sk' ∧ F sk' = pk) +
        evalProb (virtCmaBody sim verify adv pk) []
          (fun ℓ_fin out => out.2.2.2.2.2 = true ∧
            ¬ ∃ sk', extract pk out.2.2.1 out.2.2.2.1 ℓ_fin = some sk' ∧ F sk' = pk) +
        evalProb (virtCmaBody sim verify adv pk) [] (CrossPatchEvent verify pk) := by
      have hm := hleaf_split.evalProb_mono (fun _ _ h h1 => h h1)
      have hor1 := evalProb_or_le (virtCmaBody sim verify adv pk) []
        (fun ℓ_fin out => ∃ sk', extract pk out.2.2.1 out.2.2.2.1 ℓ_fin = some sk' ∧ F sk' = pk)
        (fun ℓ_fin out =>
          (out.2.2.2.2.2 = true ∧
            ¬ ∃ sk', extract pk out.2.2.1 out.2.2.2.1 ℓ_fin = some sk' ∧ F sk' = pk) ∨
          CrossPatchEvent verify pk ℓ_fin out)
      have hor2 := evalProb_or_le (virtCmaBody sim verify adv pk) []
        (fun ℓ_fin out => out.2.2.2.2.2 = true ∧
          ¬ ∃ sk', extract pk out.2.2.1 out.2.2.2.1 ℓ_fin = some sk' ∧ F sk' = pk)
        (CrossPatchEvent verify pk)
      linarith
    have htermA :
        evalProb (virtCmaBody sim verify adv pk) []
          (fun ℓ_fin out => ∃ sk', extract pk out.2.2.1 out.2.2.2.1 ℓ_fin = some sk' ∧ F sk' = pk) ≤
        evalProb (do
          let sk' ← owfInverter skDist sim verify extract adv pk
          Pure.pure (decide (F sk' = pk))) [] (fun _ b => b = true) := by
      unfold owfInverter evalProb
      rw [bind_assoc, evalMean.bind_eq, PAlgo.evalMean_withLog]
      refine evalMean.mono (virtCmaBody sim verify adv pk) [] fun ℓ_fin out => ?_
      split_ifs with hex
      · rcases hex with ⟨sk', hsk', hF⟩
        simp [hsk', hF]
      · exact evalMean.nonneg _ ℓ_fin fun _ _ => by split_ifs <;> norm_num
    let advSound : PAlgo O ((PK × Msg) × Proof) := do
      let r₁ ← SimAlgo.virtualize ∅ [] ((adv pk).runSim (sim pk))
      let _ ← SimAlgo.virtualize ∅ r₁.2.1 (SimAlgo.ofVAlgo (verify pk r₁.2.2.2.1 r₁.2.2.2.2))
      Pure.pure ((pk, r₁.2.2.2.1), r₁.2.2.2.2)
    have hsound_inst := hsound advSound
    have hsound_prob :
        evalProb (virtCmaBody sim verify adv pk) []
          (fun ℓ_fin out => out.2.2.2.2.2 = true ∧
            ¬ ∃ sk', extract pk out.2.2.1 out.2.2.2.1 ℓ_fin = some sk' ∧ F sk' = pk) =
        evalProb (adaptiveVerifyGame (fun p : PK × Msg => verify p.1 p.2) advSound) []
          (fun ℓ' res => res.2.2 = true ∧
            ¬ ∃ w, extract res.1.1 res.1.2 res.2.1 ℓ' = some w ∧ F w = res.1.1) := by
      unfold virtCmaBody adaptiveVerifyGame advSound evalProb
      simp only [bind_assoc, evalMean.bind_eq, Pure.pure, evalMean]
    have hsound_mean :
        evalMean (adaptiveVerifyGame (fun p : PK × Msg => verify p.1 p.2) advSound) []
          (fun ℓ' _ => εSound ℓ') =
        evalMean (virtCmaBody sim verify adv pk) [] (fun ℓ' _ => εSound ℓ') := by
      unfold virtCmaBody adaptiveVerifyGame advSound
      simp only [bind_assoc, evalMean.bind_eq, Pure.pure, evalMean]
    have htermB :
        evalProb (virtCmaBody sim verify adv pk) []
          (fun ℓ_fin out => out.2.2.2.2.2 = true ∧
            ¬ ∃ sk', extract pk out.2.2.1 out.2.2.2.1 ℓ_fin = some sk' ∧ F sk' = pk) ≤
        evalMean (virtCmaBody sim verify adv pk) [] (fun ℓ' _ => εSound ℓ') := by
      rw [hsound_prob, ← hsound_mean]
      exact hsound_inst
    have hreal_le_sim :
        evalProb ((adv pk).runReal (sign pk sk) >>= fun r => do
          let ok ← (verify pk r.2.1 r.2.2 : PAlgo O Bool)
          Pure.pure (decide (r.2.1 ∉ r.1) && ok)) [] (fun _ b => b = true) ≤
        evalProb (virtCmaBody sim verify adv pk) []
          (fun _ out => out.2.2.1 ∉ out.2.1 ∧ out.2.2.2.2.1 = true) +
        cmaZkBound q Q εStat verPostCap ratePre ratePost simPreCap provePostCap 0 := by
      rw [← hhop2]
      exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hhop1)
    linarith
  calc
    skDist.mean (fun sk => _)
        ≤ skDist.mean (fun sk =>
            evalProb (do
              let sk' ← owfInverter skDist sim verify extract adv (F sk)
              Pure.pure (decide (F sk' = F sk))) [] (fun _ b => b = true) +
            cmaZkBound q Q εStat verPostCap ratePre ratePost simPreCap provePostCap 0 +
            evalMean (virtCmaBody sim verify adv (F sk)) [] (fun ℓ' _ => εSound ℓ') +
            evalProb (virtCmaBody sim verify adv (F sk)) [] (CrossPatchEvent verify (F sk))) :=
          skDist.mean_mono fun sk _ => hpt sk
    _ = _ := by
          rw [skDist.mean_add, skDist.mean_add, skDist.mean_add, skDist.mean_const]

/-! ## 5. Seeded Fiat–Shamir Signature Compiler (`SeededSig`) & Hardware-Wallet Equivalence -/

namespace SeededSig

/-- Domain-separated starting-state oracle mapping `(pk, m) : PK × Msg` to a uniform `Seed`. -/
abbrev initOracle (PK Msg Seed : Type) [Fintype Seed] [Nonempty Seed] : Oracles :=
  Oracles.single (PK × Msg) Seed (fun _ => Draw.uniform Seed)

/-- Combined signature ROM `initOracle PK Msg Seed ⊕ₒ O_zk`. -/
abbrev sigOracles (PK Msg Seed : Type) [Fintype Seed] [Nonempty Seed] (O_zk : Oracles) : Oracles :=
  initOracle PK Msg Seed ⊕ₒ O_zk

/-- Canonical right-injection of `SimAlgo O_zk α` into `O₁ ⊕ₒ O_zk`. -/
def liftInrSim {O₁ O_zk : Oracles} {α : Type} : SimAlgo O_zk α → SimAlgo (O₁ ⊕ₒ O_zk) α
  | .pure a => .pure a
  | .query j x k => .query (Sum.inr j) x (fun y => liftInrSim (k y))
  | .sample d k => .sample d (fun b => liftInrSim (k b))
  | .program j x y k => .program (Sum.inr j) x y (liftInrSim k)

/-- Project right-hand `O₂` entries out of a `Log (O₁ ⊕ₒ O₂)`. -/
def projInr {O₁ O₂ : Oracles} : Log (O₁ ⊕ₒ O₂) → Log O₂
  | [] => []
  | Entry.mk (.inl _) _ _ :: rest => projInr rest
  | Entry.mk (.inr j) x y :: rest => Entry.mk j x y :: projInr rest

theorem projInr_append {O₁ O₂ : Oracles} (ℓ₁ ℓ₂ : Log (O₁ ⊕ₒ O₂)) :
    projInr (ℓ₁ ++ ℓ₂) = projInr ℓ₁ ++ projInr ℓ₂ := by
  induction ℓ₁ with
  | nil => rfl
  | cons e _ ih => rcases e with ⟨i | j, x, y⟩ <;> simp [projInr, ih]

@[simp] theorem projInr_snoc_inl {O₁ O₂ : Oracles} (ℓ : Log (O₁ ⊕ₒ O₂))
    (i : O₁.Idx) (x : O₁.In i) (y : O₁.Out i) :
    projInr (Log.snoc ℓ (Sum.inl i) x y) = projInr ℓ := by
  simp [Log.snoc, projInr_append, projInr]

@[simp] theorem projInr_snoc_inr {O₁ O₂ : Oracles} (ℓ : Log (O₁ ⊕ₒ O₂))
    (j : O₂.Idx) (x : O₂.In j) (y : O₂.Out j) :
    projInr (Log.snoc ℓ (Sum.inr j) x y) = Log.snoc (projInr ℓ) j x y := by
  simp [Log.snoc, projInr_append, projInr]

theorem lookup_projInr {O₁ O₂ : Oracles} (ℓ : Log (O₁ ⊕ₒ O₂)) (j : O₂.Idx) (x : O₂.In j) :
    Log.lookup (projInr ℓ) j x = Log.lookup ℓ (Sum.inr j) x := by
  induction ℓ with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨i | j', x', y'⟩
      · have hne : (Sum.inl i : O₁.Idx ⊕ O₂.Idx) ≠ Sum.inr j := by rintro ⟨⟩
        change Log.lookup (projInr rest) j x =
          Log.lookup ((Entry.mk (Sum.inl i) x' y' : Entry (O₁ ⊕ₒ O₂)) :: rest) (Sum.inr j) x
        simp only [Log.lookup, hne, ↓reduceDIte]
        exact ih
      · change Log.lookup (Entry.mk j' x' y' :: projInr rest) j x =
          Log.lookup ((Entry.mk (Sum.inr j') x' y' : Entry (O₁ ⊕ₒ O₂)) :: rest) (Sum.inr j) x
        simp only [Log.lookup]
        by_cases hj : j' = j
        · subst hj
          simp only [↓reduceDIte]
          let x'' : O₂.In j' := x'
          change (if x'' = x then some y' else Log.lookup (projInr rest) j' x) =
            (if x'' = x then some y' else Log.lookup rest (Sum.inr j') x)
          by_cases hx : x'' = x
          · simp [hx]
          · simp [hx]; exact ih
        · have hj' : (Sum.inr j' : O₁.Idx ⊕ O₂.Idx) ≠ Sum.inr j := fun h => hj (Sum.inr.inj h)
          simp only [hj, hj', ↓reduceDIte]
          exact ih

theorem nodupKeys_projInr {O₁ O₂ : Oracles} {ℓ : Log (O₁ ⊕ₒ O₂)} (hnd : Log.NodupKeys ℓ) :
    Log.NodupKeys (projInr ℓ) := by
  induction ℓ with
  | nil => exact Log.nodupKeys_nil
  | cons e rest ih =>
      simp only [Log.NodupKeys, List.map_cons, List.nodup_cons] at hnd
      rcases e with ⟨i | j, x, y⟩
      · exact ih hnd.2
      · simp only [projInr, Log.NodupKeys, List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => hnd.1 ?_, ih hnd.2⟩
        rcases List.mem_map.mp hmem with ⟨e', he', hk⟩
        have hin : Entry.mk (Sum.inr e'.idx) e'.input e'.output ∈ rest := by
          clear hnd ih hk hmem
          induction rest with
          | nil => cases he'
          | cons e₀ tl ihtl =>
              rcases e₀ with ⟨i₀ | j₀, x₀, y₀⟩
              · exact List.mem_cons_of_mem _ (ihtl he')
              · rcases List.mem_cons.mp he' with rfl | htl
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ihtl htl)
        refine List.mem_map.mpr ⟨Entry.mk (Sum.inr e'.idx) e'.input e'.output, hin, ?_⟩
        rcases e' with ⟨j', x', y'⟩
        rcases Sigma.mk.inj_iff.mp hk with ⟨rfl, hx⟩
        cases eq_of_heq hx
        rfl

/-- Sign `m` under `(pk, sk)` by deriving `s₀ ← init (pk, m)` and running `zkProve s₀ pk sk`. -/
def sign {PK SK Msg Seed Proof : Type} [Fintype Seed] [Nonempty Seed] {O_zk : Oracles}
    (zkProve : Seed → PK → SK → PAlgo O_zk Proof)
    (pk : PK) (sk : SK) (m : Msg) : PAlgo (sigOracles PK Msg Seed O_zk) Proof := do
  let s₀ ← PAlgo.call (O := sigOracles PK Msg Seed O_zk) (Sum.inl ()) (pk, m)
  PAlgo.lift (Oracles.inr _ O_zk) (zkProve s₀ pk sk)

/-- Two-phase hardware-wallet signing (matching `mcu-sig` `precommit_fresh` + `finish_sign`):
execute `precommit pk sk` over `O_zk` **before** `(pk, m)` is hashed by `initOracle`, then derive
`s₀ ← init (pk, m)` and run `finish s₀ pk sk pre`. -/
def signTwoPhase {PK SK Msg Seed Pre Proof : Type} [Fintype Seed] [Nonempty Seed] {O_zk : Oracles}
    (precommit : PK → SK → PAlgo O_zk Pre)
    (finish : Seed → PK → SK → Pre → PAlgo O_zk Proof)
    (pk : PK) (sk : SK) (m : Msg) : PAlgo (sigOracles PK Msg Seed O_zk) Proof := do
  let pre ← PAlgo.lift (Oracles.inr _ O_zk) (precommit pk sk)
  let s₀ ← PAlgo.call (O := sigOracles PK Msg Seed O_zk) (Sum.inl ()) (pk, m)
  PAlgo.lift (Oracles.inr _ O_zk) (finish s₀ pk sk pre)

/-- Verify `(pk, m, σ)` by deriving `s₀ ← init (pk, m)` and running `zkVerify s₀ pk σ`. -/
def verify {PK Msg Seed Proof : Type} [Fintype Seed] [Nonempty Seed] {O_zk : Oracles}
    (zkVerify : Seed → PK → Proof → VAlgo O_zk Bool)
    (pk : PK) (m : Msg) (σ : Proof) : VAlgo (sigOracles PK Msg Seed O_zk) Bool := do
  let s₀ ← VAlgo.call (O := sigOracles PK Msg Seed O_zk) (Sum.inl ()) (pk, m)
  VAlgo.lift (Oracles.inr _ O_zk) (zkVerify s₀ pk σ)

/-- Simulate a signature on `(pk, m)` by deriving `s₀ ← init (pk, m)` and running `zkSim s₀ pk`. -/
def sim {PK Msg Seed Proof : Type} [Fintype Seed] [Nonempty Seed] {O_zk : Oracles}
    (zkSim : Seed → PK → SimAlgo O_zk Proof)
    (pk : PK) (m : Msg) : SimAlgo (sigOracles PK Msg Seed O_zk) Proof := do
  let s₀ ← SimAlgo.call (O := sigOracles PK Msg Seed O_zk) (Sum.inl ()) (pk, m)
  liftInrSim (zkSim s₀ pk)

/-- Extract `sk'` from `(pk, m, σ)` by looking up `s₀` in `initOracle` and running `zkExtract s₀`. -/
def extract {PK SK Msg Seed Proof : Type} [Fintype Seed] [Nonempty Seed] {O_zk : Oracles}
    (zkExtract : Seed → PK → Proof → Log O_zk → Option SK)
    (pk : PK) (m : Msg) (σ : Proof) (ℓ : Log (sigOracles PK Msg Seed O_zk)) : Option SK := do
  let s₀ ← Log.lookup ℓ (Sum.inl ()) (pk, m)
  zkExtract s₀ pk σ (projInr ℓ)

private theorem lift_inr_bind {O₁ O₂ : Oracles} {α β : Type}
    (p : PAlgo O₂ α) (f : α → PAlgo O₂ β) :
    PAlgo.lift (Oracles.inr O₁ O₂) (p >>= f) =
      (PAlgo.lift (Oracles.inr O₁ O₂) p >>= fun a => PAlgo.lift (Oracles.inr O₁ O₂) (f a)) := by
  induction p with
  | pure _ => rfl
  | sample d _ ih => exact congrArg (PAlgo.sample d) (funext ih)
  | query j x _ ih =>
      exact congrArg (PAlgo.query (O := O₁ ⊕ₒ O₂) (Sum.inr j) x) (funext fun y => ih y)

private theorem evalMean_query_step {O : Oracles} {α : Type}
    (idx : O.Idx) (key : O.In idx) (k : O.Out idx → PAlgo O α)
    (ℓ : Log O) (f : Log O → α → ℝ) :
    evalMean (PAlgo.query idx key k) ℓ f =
      match Log.lookup ℓ idx key with
      | some y => evalMean (k y) ℓ f
      | none => (O.dist idx key).mean (fun y => evalMean (k y) (Log.snoc ℓ idx key y) f) := by
  rw [evalMean.eq_def]; rfl

private theorem evalMean_call_step {O : Oracles} {α : Type}
    (idx : O.Idx) (key : O.In idx) (k : O.Out idx → PAlgo O α)
    (ℓ : Log O) (f : Log O → α → ℝ) :
    evalMean (PAlgo.call idx key >>= k) ℓ f =
      match Log.lookup ℓ idx key with
      | some y => evalMean (k y) ℓ f
      | none => (O.dist idx key).mean (fun y => evalMean (k y) (Log.snoc ℓ idx key y) f) :=
  evalMean_query_step idx key k ℓ f

theorem evalMean_lift_inr {O₁ O₂ : Oracles} {α : Type}
    (p : PAlgo O₂ α) (ℓ : Log (O₁ ⊕ₒ O₂)) (f : Log O₂ → α → ℝ) :
    evalMean (PAlgo.lift (Oracles.inr O₁ O₂) p) ℓ (fun ℓ' a => f (projInr ℓ') a) =
      evalMean p (projInr ℓ) f := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [PAlgo.lift, evalMean]
      exact d.mean_congr fun b _ => ih b ℓ
  | query j x k ih =>
      erw [evalMean_query_step, evalMean_query_step, ← lookup_projInr ℓ j x]
      cases Log.lookup (projInr ℓ) j x with
      | some y => exact ih y ℓ
      | none =>
          refine (O₂.dist j x).mean_congr fun y _ => ?_
          have h := ih y (Log.snoc ℓ (Sum.inr j) x y)
          rwa [projInr_snoc_inr] at h

theorem evalProb_lift_inr {O₁ O₂ : Oracles} {α : Type}
    (p : PAlgo O₂ α) (ℓ : Log (O₁ ⊕ₒ O₂)) (P : Log O₂ → α → Prop) :
    evalProb (PAlgo.lift (Oracles.inr O₁ O₂) p) ℓ (fun ℓ' a => P (projInr ℓ') a) =
      evalProb p (projInr ℓ) P :=
  evalMean_lift_inr p ℓ (fun ℓ' a => if P ℓ' a then 1 else 0)

private theorem everyLeaf_evalMean_congr {O : Oracles} {α : Type} {p : PAlgo O α} {ℓ : Log O}
    {P : Log O → α → Prop} {f g : Log O → α → ℝ}
    (hp : EveryLeaf p ℓ P) (hfg : ∀ ℓ' a, P ℓ' a → f ℓ' a = g ℓ' a) :
    evalMean p ℓ f = evalMean p ℓ g :=
  le_antisymm
    (hp.evalMean_mono fun ℓ' a h => (hfg ℓ' a h).le)
    (hp.evalMean_mono fun ℓ' a h => (hfg ℓ' a h).ge)

private theorem everyLeaf_query_step {O : Oracles} {α : Type}
    (idx : O.Idx) (key : O.In idx) (k : O.Out idx → PAlgo O α)
    (ℓ : Log O) (P : Log O → α → Prop) :
    EveryLeaf (PAlgo.query idx key k) ℓ P =
      match Log.lookup ℓ idx key with
      | some y => EveryLeaf (k y) ℓ P
      | none => ∀ y ∈ (O.dist idx key).support, EveryLeaf (k y) (Log.snoc ℓ idx key y) P := by
  rw [EveryLeaf.eq_def]; rfl

private theorem everyLeaf_lift_inr_lookup_inl {O₁ O₂ : Oracles} {α : Type}
    (p : PAlgo O₂ α) (ℓ : Log (O₁ ⊕ₒ O₂)) (i : O₁.Idx) (x₀ : O₁.In i) :
    EveryLeaf (PAlgo.lift (Oracles.inr O₁ O₂) p) ℓ
      (fun ℓ' _ => Log.lookup ℓ' (Sum.inl i) x₀ = Log.lookup ℓ (Sum.inl i) x₀) := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample _ _ ih => intro b _; exact ih b ℓ
  | query j x _ ih =>
      have hne : (⟨Sum.inr j, x⟩ : Oracles.Key (O₁ ⊕ₒ O₂)) ≠ ⟨Sum.inl i, x₀⟩ := by
        intro h; cases h
      dsimp only [PAlgo.lift]
      erw [everyLeaf_query_step]
      cases Log.lookup ℓ (Sum.inr j) x with
      | some y => exact ih y ℓ
      | none =>
          intro y _
          exact (ih y _).mono fun ℓ' _ h => h.trans (Log.lookup_snoc_ne hne)

/-- **Headline Theorem (`SeededSig.signTwoPhase_eq`):**
Two-phase hardware-wallet signing (`precommit` over `O_zk` before `m` arrives, followed by
`s₀ ← init (pk, m)` and `finish s₀`) has the **exact same `evalMean` (`=`, zero error)** on every
value/base-log observable as single-phase signing (`s₀ ← init (pk, m)` first, then `precommit >>= finish`)! -/
theorem signTwoPhase_eq {PK SK Msg Seed Pre Proof : Type} [Fintype Seed] [Nonempty Seed]
    {O_zk : Oracles}
    (precommit : PK → SK → PAlgo O_zk Pre)
    (finish : Seed → PK → SK → Pre → PAlgo O_zk Proof)
    (pk : PK) (sk : SK) (m : Msg)
    (ℓ : Log (sigOracles PK Msg Seed O_zk))
    (f : Seed → Log O_zk → Proof → ℝ) :
    evalMean (signTwoPhase precommit finish pk sk m) ℓ
      (fun ℓ' σ => match Log.lookup ℓ' (Sum.inl ()) (pk, m) with
        | some s₀ => f s₀ (projInr ℓ') σ
        | none => 0) =
    evalMean (sign (fun s₀ pk' sk' => precommit pk' sk' >>= finish s₀ pk' sk') pk sk m) ℓ
      (fun ℓ' σ => match Log.lookup ℓ' (Sum.inl ()) (pk, m) with
        | some s₀ => f s₀ (projInr ℓ') σ
        | none => 0) := by
  let O₁ := initOracle PK Msg Seed
  unfold signTwoPhase sign
  rw [evalMean.bind_eq]
  have hinv := everyLeaf_lift_inr_lookup_inl (O₁ := O₁) (precommit pk sk) ℓ () (pk, m)
  cases hlook : Log.lookup ℓ (Sum.inl ()) (pk, m) with
  | some s₀ =>
      let s₀' : Seed := s₀
      have hlhs :
          evalMean (PAlgo.lift (Oracles.inr O₁ O_zk) (precommit pk sk)) ℓ
            (fun ℓ₁ pre => evalMean
              (PAlgo.call (O := O₁ ⊕ₒ O_zk) (Sum.inl ()) (pk, m) >>= fun s =>
                PAlgo.lift (Oracles.inr O₁ O_zk) (finish s pk sk pre)) ℓ₁
              (fun ℓ' σ => match Log.lookup ℓ' (Sum.inl ()) (pk, m) with
                | some s => f s (projInr ℓ') σ | none => 0)) =
          evalMean (PAlgo.lift (Oracles.inr O₁ O_zk) (precommit pk sk)) ℓ
            (fun ℓ₁ pre => evalMean (finish s₀' pk sk pre) (projInr ℓ₁) (f s₀')) := by
        refine everyLeaf_evalMean_congr hinv fun ℓ₁ pre hlk₁ => ?_
        have hlk₁' : Log.lookup ℓ₁ (Sum.inl ()) (pk, m) = some s₀ := hlk₁.trans hlook
        erw [evalMean_call_step, hlk₁']
        dsimp only
        refine (everyLeaf_evalMean_congr (EveryLeaf.prefixOf _ ℓ₁) fun ℓ' σ ⟨suf, hsuf⟩ => ?_).trans
          (evalMean_lift_inr (O₁ := O₁) (finish s₀' pk sk pre) ℓ₁ (f s₀'))
        subst hsuf; erw [Log.lookup_append_of_some hlk₁']
      have hrhs :
          evalMean
            (PAlgo.call (O := O₁ ⊕ₒ O_zk) (Sum.inl ()) (pk, m) >>= fun s =>
              PAlgo.lift (Oracles.inr O₁ O_zk) (precommit pk sk >>= finish s pk sk)) ℓ
            (fun ℓ' σ => match Log.lookup ℓ' (Sum.inl ()) (pk, m) with
              | some s => f s (projInr ℓ') σ | none => 0) =
          evalMean (precommit pk sk >>= finish s₀' pk sk) (projInr ℓ) (f s₀') := by
        erw [evalMean_call_step, hlook]
        dsimp only
        refine (everyLeaf_evalMean_congr (EveryLeaf.prefixOf _ ℓ) fun ℓ' σ ⟨suf, hsuf⟩ => ?_).trans
          (evalMean_lift_inr (O₁ := O₁) (precommit pk sk >>= finish s₀' pk sk) ℓ (f s₀'))
        subst hsuf; erw [Log.lookup_append_of_some hlook]
      erw [hlhs, hrhs]
      exact (evalMean_lift_inr (O₁ := O₁) (precommit pk sk) ℓ
        (fun ℓ_zk pre => evalMean (finish s₀' pk sk pre) ℓ_zk (f s₀'))).trans
        (evalMean.bind_eq _ _ _ _).symm
  | none =>
      have hlhs :
          evalMean (PAlgo.lift (Oracles.inr O₁ O_zk) (precommit pk sk)) ℓ
            (fun ℓ₁ pre => evalMean
              (PAlgo.call (O := O₁ ⊕ₒ O_zk) (Sum.inl ()) (pk, m) >>= fun s =>
                PAlgo.lift (Oracles.inr O₁ O_zk) (finish s pk sk pre)) ℓ₁
              (fun ℓ' σ => match Log.lookup ℓ' (Sum.inl ()) (pk, m) with
                | some s => f s (projInr ℓ') σ | none => 0)) =
          evalMean (PAlgo.lift (Oracles.inr O₁ O_zk) (precommit pk sk)) ℓ
            (fun ℓ₁ pre => (Draw.uniform Seed).mean
              (fun s₀ => evalMean (finish s₀ pk sk pre) (projInr ℓ₁) (f s₀))) := by
        refine everyLeaf_evalMean_congr hinv fun ℓ₁ pre hlk₁ => ?_
        have hlk₁' : Log.lookup ℓ₁ (Sum.inl ()) (pk, m) = none := hlk₁.trans hlook
        erw [evalMean_call_step, hlk₁']
        dsimp only
        refine (Draw.uniform Seed).mean_congr fun s₀ _ => ?_
        let ℓ₁_snoc := Log.snoc ℓ₁ (Sum.inl ()) ((pk, m) : (O₁ ⊕ₒ O_zk).In (Sum.inl ())) s₀
        have hsnoc : Log.lookup ℓ₁_snoc (Sum.inl ()) (pk, m) = some s₀ :=
          Log.lookup_snoc_of_none s₀ hlk₁'
        refine (everyLeaf_evalMean_congr (EveryLeaf.prefixOf _ ℓ₁_snoc) fun ℓ' σ ⟨suf, hsuf⟩ => ?_).trans
          ((evalMean_lift_inr (O₁ := O₁) (finish s₀ pk sk pre) ℓ₁_snoc (f s₀)).trans
            (by rw [projInr_snoc_inl]))
        subst hsuf; erw [Log.lookup_append_of_some hsnoc]
      have hrhs :
          evalMean
            (PAlgo.call (O := O₁ ⊕ₒ O_zk) (Sum.inl ()) (pk, m) >>= fun s =>
              PAlgo.lift (Oracles.inr O₁ O_zk) (precommit pk sk >>= finish s pk sk)) ℓ
            (fun ℓ' σ => match Log.lookup ℓ' (Sum.inl ()) (pk, m) with
              | some s => f s (projInr ℓ') σ | none => 0) =
          (Draw.uniform Seed).mean
            (fun s₀ => evalMean (precommit pk sk >>= finish s₀ pk sk) (projInr ℓ) (f s₀)) := by
        erw [evalMean_call_step, hlook]
        dsimp only
        refine (Draw.uniform Seed).mean_congr fun s₀ _ => ?_
        let ℓ_snoc := Log.snoc ℓ (Sum.inl ()) ((pk, m) : (O₁ ⊕ₒ O_zk).In (Sum.inl ())) s₀
        have hsnoc : Log.lookup ℓ_snoc (Sum.inl ()) (pk, m) = some s₀ :=
          Log.lookup_snoc_of_none s₀ hlook
        refine (everyLeaf_evalMean_congr (EveryLeaf.prefixOf _ ℓ_snoc) fun ℓ' σ ⟨suf, hsuf⟩ => ?_).trans
          ((evalMean_lift_inr (O₁ := O₁) (precommit pk sk >>= finish s₀ pk sk) ℓ_snoc (f s₀)).trans
            (by rw [projInr_snoc_inl]))
        subst hsuf; erw [Log.lookup_append_of_some hsnoc]
      erw [hlhs, hrhs]
      rw [evalMean_lift_inr (O₁ := O₁) (precommit pk sk) ℓ
            (fun ℓ_zk pre => (Draw.uniform Seed).mean
              (fun s₀ => evalMean (finish s₀ pk sk pre) ℓ_zk (f s₀))),
          ← draw_mean_evalMean_comm (Draw.uniform Seed) (precommit pk sk) (projInr ℓ)]
      exact (Draw.uniform Seed).mean_congr fun s₀ _ => (evalMean.bind_eq _ _ _ _).symm

/-- **Headline Theorem (`SeededSig.sigDistComplete`):**
Seeded signature completeness follows immediately from per-seed ZK completeness. -/
theorem sigDistComplete {PK SK Seed Proof : Type} (Msg : Type) [Fintype Seed] [Nonempty Seed]
    {O_zk : Oracles} (F : SK → PK)
    (zkProve : Seed → PK → SK → PAlgo O_zk Proof)
    (zkVerify : Seed → PK → Proof → VAlgo O_zk Bool)
    {κ : ℝ}
    (hcomp : ∀ s₀ : Seed, DistComplete (fun pk sk => F sk = pk) (zkVerify s₀) (zkProve s₀) κ) :
    SigDistComplete F (sign (Msg := Msg) zkProve) (verify (Msg := Msg) zkVerify) κ := by
  intro sk m
  let O₁ := initOracle PK Msg Seed
  have lift_valgo : ∀ (σ : Proof),
      ((verify zkVerify (F sk) m σ : VAlgo (O₁ ⊕ₒ O_zk) Bool) : PAlgo (O₁ ⊕ₒ O_zk) Bool) =
      PAlgo.query (O := O₁ ⊕ₒ O_zk) (Sum.inl ())
        ((F sk, m) : (O₁ ⊕ₒ O_zk).In (Sum.inl ())) (fun s' =>
          PAlgo.lift (Oracles.inr O₁ O_zk) (zkVerify s' (F sk) σ : PAlgo O_zk Bool)) := by
    intro σ
    change PAlgo.query (O := O₁ ⊕ₒ O_zk) (Sum.inl ())
        ((F sk, m) : (O₁ ⊕ₒ O_zk).In (Sum.inl ())) (fun s' =>
          PAlgo.ofVAlgo (VAlgo.lift (Oracles.inr O₁ O_zk) (zkVerify s' (F sk) σ))) = _
    congr 1; funext s'
    induction (zkVerify s' (F sk) σ) with
    | pure _ => rfl
    | query j x _ ih =>
        exact congrArg (PAlgo.query (O := O₁ ⊕ₒ O_zk) (Sum.inr j) x) (funext fun y => ih y)
  have hbranch : ∀ (s₀ : Seed),
      1 - κ ≤ evalProb
        (PAlgo.lift (Oracles.inr O₁ O_zk) (zkProve s₀ (F sk) sk) >>= fun σ =>
          (verify zkVerify (F sk) m σ : PAlgo (O₁ ⊕ₒ O_zk) Bool))
        (Log.snoc ([] : Log (O₁ ⊕ₒ O_zk)) (Sum.inl ()) (F sk, m) s₀)
        (fun _ ok => ok = true) := by
    intro s₀
    let ℓ₀ : Log (O₁ ⊕ₒ O_zk) := []
    have hnone : Log.lookup ℓ₀ (Sum.inl ()) ((F sk, m) : (O₁ ⊕ₒ O_zk).In (Sum.inl ())) = none := rfl
    let ℓ₁ : Log (O₁ ⊕ₒ O_zk) := Log.snoc ℓ₀ (Sum.inl ()) ((F sk, m) : (O₁ ⊕ₒ O_zk).In (Sum.inl ())) s₀
    have hlook₁ : Log.lookup ℓ₁ (Sum.inl ()) ((F sk, m) : (O₁ ⊕ₒ O_zk).In (Sum.inl ())) = some s₀ :=
      Log.lookup_snoc_of_none s₀ hnone
    have hcomp_s := hcomp s₀ (F sk) sk rfl
    have heq :
        evalProb
          (PAlgo.lift (Oracles.inr O₁ O_zk) (zkProve s₀ (F sk) sk) >>= fun σ =>
            (verify zkVerify (F sk) m σ : PAlgo (O₁ ⊕ₒ O_zk) Bool))
          ℓ₁ (fun _ ok => ok = true) =
        evalProb
          (PAlgo.lift (Oracles.inr O₁ O_zk)
            (completenessGame (zkVerify s₀) (zkProve s₀) (F sk) sk))
          ℓ₁ (fun _ ok => ok = true) := by
      unfold evalProb completenessGame
      rw [evalMean.bind_eq, lift_inr_bind, evalMean.bind_eq]
      have hpre := EveryLeaf.prefixOf (PAlgo.lift (Oracles.inr O₁ O_zk) (zkProve s₀ (F sk) sk)) ℓ₁
      refine le_antisymm
        (hpre.evalMean_mono fun ℓ₂ σ ⟨suf, hsuf⟩ => ?_)
        (hpre.evalMean_mono fun ℓ₂ σ ⟨suf, hsuf⟩ => ?_)
      · erw [lift_valgo σ, hsuf, evalMean_query_step, Log.lookup_append_of_some hlook₁]
      · erw [lift_valgo σ, hsuf, evalMean_query_step, Log.lookup_append_of_some hlook₁]
    have hproj := evalProb_lift_inr
      (completenessGame (zkVerify s₀) (zkProve s₀) (F sk) sk)
      ℓ₁ (fun _ ok => ok = true)
    have hproj_nil : projInr ℓ₁ = [] := rfl
    rw [heq, hproj, hproj_nil]
    exact hcomp_s
  unfold evalProb sigCompletenessGame sign
  erw [bind_assoc, evalMean_query_step]
  change 1 - κ ≤ (Draw.uniform Seed).mean (fun s₀ => _)
  calc
    1 - κ = (Draw.uniform Seed).mean (fun _ => 1 - κ) := ((Draw.uniform Seed).mean_const _).symm
    _ ≤ (Draw.uniform Seed).mean (fun s₀ => _) :=
          (Draw.uniform Seed).mean_mono fun s₀ _ => hbranch s₀

theorem sigComplete {PK SK Seed Proof : Type} (Msg : Type) [Fintype Seed] [Nonempty Seed]
    {O_zk : Oracles} (F : SK → PK)
    (zkProve : Seed → PK → SK → PAlgo O_zk Proof)
    (zkVerify : Seed → PK → Proof → VAlgo O_zk Bool)
    (hcomp : ∀ s₀ : Seed, Complete (fun pk sk => F sk = pk) (zkVerify s₀) (zkProve s₀)) :
    SigComplete F (sign (Msg := Msg) zkProve) (verify (Msg := Msg) zkVerify) :=
  sigDistComplete Msg F zkProve zkVerify hcomp

/-- Project left-hand `O₁` entries out of a `Log (O₁ ⊕ₒ O₂)`. -/
def projInl {O₁ O₂ : Oracles} : Log (O₁ ⊕ₒ O₂) → Log O₁
  | [] => []
  | Entry.mk (.inl i) x y :: rest => Entry.mk i x y :: projInl rest
  | Entry.mk (.inr _) _ _ :: rest => projInl rest

theorem projInl_append {O₁ O₂ : Oracles} (ℓ₁ ℓ₂ : Log (O₁ ⊕ₒ O₂)) :
    projInl (ℓ₁ ++ ℓ₂) = projInl ℓ₁ ++ projInl ℓ₂ := by
  induction ℓ₁ with
  | nil => rfl
  | cons e _ ih => rcases e with ⟨i | j, x, y⟩ <;> simp [projInl, ih]

@[simp] theorem projInl_snoc_inl {O₁ O₂ : Oracles} (ℓ : Log (O₁ ⊕ₒ O₂))
    (i : O₁.Idx) (x : O₁.In i) (y : O₁.Out i) :
    projInl (Log.snoc ℓ (Sum.inl i) x y) = Log.snoc (projInl ℓ) i x y := by
  simp [Log.snoc, projInl_append, projInl]

@[simp] theorem projInl_snoc_inr {O₁ O₂ : Oracles} (ℓ : Log (O₁ ⊕ₒ O₂))
    (j : O₂.Idx) (x : O₂.In j) (y : O₂.Out j) :
    projInl (Log.snoc ℓ (Sum.inr j) x y) = projInl ℓ := by
  simp [Log.snoc, projInl_append, projInl]

theorem lookup_projInl {O₁ O₂ : Oracles} (ℓ : Log (O₁ ⊕ₒ O₂)) (i : O₁.Idx) (x : O₁.In i) :
    Log.lookup (projInl ℓ) i x = Log.lookup ℓ (Sum.inl i) x := by
  induction ℓ with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨i' | j, x', y'⟩
      · change Log.lookup (Entry.mk i' x' y' :: projInl rest) i x =
          Log.lookup ((Entry.mk (Sum.inl i') x' y' : Entry (O₁ ⊕ₒ O₂)) :: rest) (Sum.inl i) x
        simp only [Log.lookup]
        by_cases hi : i' = i
        · subst hi
          simp only [↓reduceDIte]
          let x'' : O₁.In i' := x'
          change (if x'' = x then some y' else Log.lookup (projInl rest) i' x) =
            (if x'' = x then some y' else Log.lookup rest (Sum.inl i') x)
          by_cases hx : x'' = x
          · simp [hx]
          · simp [hx]; exact ih
        · have hi' : (Sum.inl i' : O₁.Idx ⊕ O₂.Idx) ≠ Sum.inl i := fun h => hi (Sum.inl.inj h)
          simp only [hi, hi', ↓reduceDIte]
          exact ih
      · have hne : (Sum.inr j : O₁.Idx ⊕ O₂.Idx) ≠ Sum.inl i := by rintro ⟨⟩
        change Log.lookup (projInl rest) i x =
          Log.lookup ((Entry.mk (Sum.inr j) x' y' : Entry (O₁ ⊕ₒ O₂)) :: rest) (Sum.inl i) x
        simp only [Log.lookup, hne, ↓reduceDIte]
        exact ih

/-- Lift an `O₂` query-work rate to `O₁ ⊕ₒ O₂` by assigning `0` weight to `O₁`. -/
def liftRate {O₁ O₂ : Oracles} (r : O₂.Idx → ℝ) : (O₁ ⊕ₒ O₂).Idx → ℝ
  | .inl _ => 0
  | .inr j => r j

@[simp] theorem totalWork_liftRate {O₁ O₂ : Oracles} (r : O₂.Idx → ℝ) (ℓ : Log (O₁ ⊕ₒ O₂)) :
    totalWork (liftRate r) ℓ = totalWork r (projInr ℓ) := by
  induction ℓ with
  | nil => rfl
  | cons e _ ih =>
      rcases e with ⟨i | j, x, y⟩
      · simp only [totalWork, List.map_cons, List.sum_cons, projInr]
        rw [show liftRate r (Sum.inl i) = 0 from rfl, zero_add]
        exact ih
      · simp only [totalWork, List.map_cons, List.sum_cons, projInr]
        rw [show liftRate r (Sum.inr j) = r j from rfl]
        exact congrArg (r j + ·) ih

/-- Lazily emulate the `O₁` half of a `PAlgo (O₁ ⊕ₒ O₂)` inside `PAlgo O₂` starting from `ℓ₁`. -/
def emulateInl {O₁ O₂ : Oracles} {α : Type} (ℓ₁ : Log O₁) :
    PAlgo (O₁ ⊕ₒ O₂) α → PAlgo O₂ (Log O₁ × α)
  | .pure a => .pure (ℓ₁, a)
  | .sample d k => .sample d (fun b => emulateInl ℓ₁ (k b))
  | .query idx x k =>
      match idx, x, k with
      | .inl i, x, k =>
          match Log.lookup ℓ₁ i x with
          | some y => emulateInl ℓ₁ (k y)
          | none => .sample (O₁.dist i x) (fun y => emulateInl (Log.snoc ℓ₁ i x y) (k y))
      | .inr j, x, k =>
          .query j x (fun y => emulateInl ℓ₁ (k y))

theorem evalMean_emulateInl {O₁ O₂ : Oracles} {α : Type}
    (p : PAlgo (O₁ ⊕ₒ O₂) α) (ℓ : Log (O₁ ⊕ₒ O₂))
    (f : Log O₁ → Log O₂ → α → ℝ) :
    evalMean (emulateInl (projInl ℓ) p) (projInr ℓ) (fun ℓ₂' r => f r.1 ℓ₂' r.2) =
      evalMean p ℓ (fun ℓ' a => f (projInl ℓ') (projInr ℓ') a) := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [emulateInl, evalMean]
      exact d.mean_congr fun b _ => ih b ℓ
  | query idx x k ih =>
      cases idx with
      | inl i =>
          let x' : O₁.In i := x
          rw [emulateInl.eq_def]
          dsimp only
          erw [evalMean_query_step, ← lookup_projInl ℓ i x']
          cases Log.lookup (projInl ℓ) i x' with
          | some y => exact ih y ℓ
          | none =>
              simp only [evalMean]
              refine (O₁.dist i x').mean_congr fun y _ => ?_
              have h := ih y (Log.snoc ℓ (Sum.inl i) x' y)
              rw [projInl_snoc_inl, projInr_snoc_inl] at h
              exact h
      | inr j =>
          let x' : O₂.In j := x
          rw [emulateInl.eq_def]
          dsimp only
          erw [evalMean_query_step, evalMean_query_step, ← lookup_projInr ℓ j x']
          cases Log.lookup (projInr ℓ) j x' with
          | some y => exact ih y ℓ
          | none =>
              refine (O₂.dist j x').mean_congr fun y _ => ?_
              have h := ih y (Log.snoc ℓ (Sum.inr j) x' y)
              rw [projInl_snoc_inr, projInr_snoc_inr] at h
              exact h

theorem evalMean_lift_inr_full {O₁ O₂ : Oracles} {α : Type}
    (p : PAlgo O₂ α) (ℓ : Log (O₁ ⊕ₒ O₂)) (f : Log O₁ → Log O₂ → α → ℝ) :
    evalMean (PAlgo.lift (Oracles.inr O₁ O₂) p) ℓ (fun ℓ' a => f (projInl ℓ') (projInr ℓ') a) =
      evalMean p (projInr ℓ) (fun ℓ₂' a => f (projInl ℓ) ℓ₂' a) := by
  induction p generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [PAlgo.lift, evalMean]
      exact d.mean_congr fun b _ => ih b ℓ
  | query j x k ih =>
      erw [evalMean_query_step, evalMean_query_step, ← lookup_projInr ℓ j x]
      cases Log.lookup (projInr ℓ) j x with
      | some y => exact ih y ℓ
      | none =>
          refine (O₂.dist j x).mean_congr fun y _ => ?_
          have h := ih y (Log.snoc ℓ (Sum.inr j) x y)
          rwa [projInl_snoc_inr, projInr_snoc_inr] at h

private theorem evalSimMean_query_step {O : Oracles} {α : Type}
    (idx : O.Idx) (key : O.In idx) (k : O.Out idx → SimAlgo O α)
    (ℓ : Log O) (f : Log O → α → ℝ) :
    evalSimMean (SimAlgo.query idx key k) ℓ f =
      match Log.lookup ℓ idx key with
      | some y => evalSimMean (k y) ℓ f
      | none => (O.dist idx key).mean (fun y => evalSimMean (k y) (Log.snoc ℓ idx key y) f) := by
  rw [evalSimMean.eq_def]; rfl

private theorem evalSimMean_call_step {O : Oracles} {α : Type}
    (idx : O.Idx) (key : O.In idx) (k : O.Out idx → SimAlgo O α)
    (ℓ : Log O) (f : Log O → α → ℝ) :
    evalSimMean (SimAlgo.call idx key >>= k) ℓ f =
      match Log.lookup ℓ idx key with
      | some y => evalSimMean (k y) ℓ f
      | none => (O.dist idx key).mean (fun y => evalSimMean (k y) (Log.snoc ℓ idx key y) f) :=
  evalSimMean_query_step idx key k ℓ f

private theorem evalSimMean_program_step {O : Oracles} {α : Type}
    (idx : O.Idx) (key : O.In idx) (val : O.Out idx) (k : SimAlgo O α)
    (ℓ : Log O) (f : Log O → α → ℝ) :
    evalSimMean (SimAlgo.program idx key val k) ℓ f =
      match Log.lookup ℓ idx key with
      | some _ => evalSimMean k ℓ f
      | none => evalSimMean k (Log.snoc ℓ idx key val) f := by
  rw [evalSimMean.eq_def]; rfl

theorem evalSimMean_liftInrSim {O₁ O₂ : Oracles} {α : Type}
    (s : SimAlgo O₂ α) (ℓ : Log (O₁ ⊕ₒ O₂)) (f : Log O₁ → Log O₂ → α → ℝ) :
    evalSimMean (liftInrSim s) ℓ (fun ℓ' a => f (projInl ℓ') (projInr ℓ') a) =
      evalSimMean s (projInr ℓ) (fun ℓ₂' a => f (projInl ℓ) ℓ₂' a) := by
  induction s generalizing ℓ with
  | pure _ => rfl
  | sample d _ ih =>
      simp only [liftInrSim, evalSimMean]
      exact d.mean_congr fun b _ => ih b ℓ
  | query j x k ih =>
      dsimp only [liftInrSim]
      erw [evalSimMean_query_step, evalSimMean_query_step, ← lookup_projInr ℓ j x]
      cases Log.lookup (projInr ℓ) j x with
      | some y => exact ih y ℓ
      | none =>
          refine (O₂.dist j x).mean_congr fun y _ => ?_
          have h := ih y (Log.snoc ℓ (Sum.inr j) x y)
          rwa [projInl_snoc_inr, projInr_snoc_inr] at h
  | program j x y k ih =>
      dsimp only [liftInrSim]
      erw [evalSimMean_program_step, evalSimMean_program_step, ← lookup_projInr ℓ j x]
      cases Log.lookup (projInr ℓ) j x with
      | some _ => exact ih ℓ
      | none =>
          have h := ih (Log.snoc ℓ (Sum.inr j) x y)
          rwa [projInl_snoc_inr, projInr_snoc_inr] at h

/-- **Headline Theorem (`SeededSig.zeroKnowledgeFrom`):**
Lifts per-seed `ZeroKnowledgeFrom` over `O_zk` to the combined seeded signature ROM
`sigOracles PK Msg Seed O_zk` with **zero** statistical overhead (`εStat` unchanged,
`liftRate εPre`, `liftRate εPost`)! -/
theorem zeroKnowledgeFrom {PK SK Msg Seed Proof : Type} [Fintype Seed] [Nonempty Seed]
    {O_zk : Oracles} (F : SK → PK)
    (zkProve : Seed → PK → SK → PAlgo O_zk Proof)
    (zkSim : Seed → PK → SimAlgo O_zk Proof)
    {εStat : ℝ} {εPre εPost : O_zk.Idx → ℝ}
    (hzk : ∀ s₀ : Seed, ZeroKnowledgeFrom (fun pk sk => F sk = pk)
      (zkProve s₀) (zkSim s₀) εStat εPre εPost) :
    ZeroKnowledgeFrom (fun p : PK × Msg => fun sk : SK => F sk = p.1)
      (fun p sk => sign zkProve p.1 sk p.2)
      (fun p => sim zkSim p.1 p.2)
      εStat (liftRate εPre) (liftRate εPost) := by
  rintro ⟨pk, m⟩ sk hkey ℓ₀ hnd D
  let O₁ := initOracle PK Msg Seed
  have hemul : ∀ (ℓ₂ : Log (O₁ ⊕ₒ O_zk)) (σ : Proof) (g : Log O_zk → Bool → ℝ),
      evalMean (D σ) ℓ₂ (fun ℓ₃ b => g (projInr ℓ₃) b) =
        evalMean (emulateInl (projInl ℓ₂) (D σ) >>= fun r => Pure.pure r.2) (projInr ℓ₂) g := by
    intro ℓ₂ σ g
    rw [evalMean.bind_eq]
    exact (evalMean_emulateInl (D σ) ℓ₂ (fun _ ℓ₃_zk b => g ℓ₃_zk b)).symm
  have hbranch : ∀ (s₀ : Seed) (ℓ₁ : Log (O₁ ⊕ₒ O_zk)), Log.NodupKeys ℓ₁ →
      |evalProb (PAlgo.lift (Oracles.inr O₁ O_zk) (zkProve s₀ pk sk) >>= D) ℓ₁ (fun _ b => b = true) -
        evalSimProb (liftInrSim (zkSim s₀ pk) >>= fun σ => SimAlgo.ofPAlgo (D σ)) ℓ₁
          (fun _ b => b = true)| ≤
      εStat + totalWork (liftRate εPre) ℓ₁ +
        postWorkFrom (liftRate εPost) (liftInrSim (zkSim s₀ pk)) ℓ₁ D := by
    intro s₀ ℓ₁ hnd₁
    let D_zk : Proof → PAlgo O_zk Bool := fun σ =>
      emulateInl (projInl ℓ₁) (D σ) >>= fun r => Pure.pure r.2
    have hemul_prob : ∀ (ℓ₂ : Log (O₁ ⊕ₒ O_zk)) (σ : Proof),
        evalProb (D σ) ℓ₂ (fun _ b => b = true) =
          evalProb (emulateInl (projInl ℓ₂) (D σ) >>= fun r => Pure.pure r.2)
            (projInr ℓ₂) (fun _ b => b = true) := by
      intro ℓ₂ σ
      unfold evalProb
      exact hemul ℓ₂ σ (fun _ b => @ite ℝ (b = true) (Classical.propDecidable (b = true)) 1 0)
    have hreal :
        evalProb (PAlgo.lift (Oracles.inr O₁ O_zk) (zkProve s₀ pk sk) >>= D) ℓ₁
          (fun _ b => b = true) =
        evalProb (zkProve s₀ pk sk >>= D_zk) (projInr ℓ₁) (fun _ b => b = true) := by
      rw [evalProb_bind, evalProb_bind]
      refine (evalMean.congr _ ℓ₁ fun ℓ₂ σ => hemul_prob ℓ₂ σ).trans ?_
      exact evalMean_lift_inr_full (O₁ := O₁) (zkProve s₀ pk sk) ℓ₁
        (fun ℓ₁' ℓ₂_zk σ => evalProb (emulateInl ℓ₁' (D σ) >>= fun r => Pure.pure r.2) ℓ₂_zk
          (fun _ b => b = true))
    have hsim :
        evalSimProb (liftInrSim (zkSim s₀ pk) >>= fun σ => SimAlgo.ofPAlgo (D σ)) ℓ₁
          (fun _ b => b = true) =
        evalSimProb (zkSim s₀ pk >>= fun σ => SimAlgo.ofPAlgo (D_zk σ)) (projInr ℓ₁)
          (fun _ b => b = true) := by
      rw [evalSimProb_bind, evalSimProb_bind]
      exact (evalSimMean.congr _ ℓ₁ fun ℓ₂ σ =>
        (evalSimProb_ofPAlgo (D σ) ℓ₂ _).trans (hemul_prob ℓ₂ σ)).trans
        ((evalSimMean_liftInrSim (O₁ := O₁) (zkSim s₀ pk) ℓ₁
          (fun ℓ₁' ℓ₂_zk σ => evalProb (emulateInl ℓ₁' (D σ) >>= fun r => Pure.pure r.2) ℓ₂_zk
            (fun _ b => b = true))).trans
          (evalSimMean.congr _ (projInr ℓ₁) fun ℓ₂_zk σ =>
            (evalSimProb_ofPAlgo (D_zk σ) ℓ₂_zk _).symm))
    have hpost :
        postWorkFrom (liftRate εPost) (liftInrSim (zkSim s₀ pk)) ℓ₁ D =
          postWorkFrom εPost (zkSim s₀ pk) (projInr ℓ₁) D_zk := by
      unfold postWorkFrom
      exact (evalSimMean.congr _ ℓ₁ fun ℓ₂ σ => by
        simp only [totalWork_liftRate]
        exact hemul ℓ₂ σ (fun ℓ₃_zk _ => totalWork εPost ℓ₃_zk - totalWork εPost (projInr ℓ₂))).trans
        (evalSimMean_liftInrSim (O₁ := O₁) (zkSim s₀ pk) ℓ₁
          (fun ℓ₁' ℓ₂_zk σ => evalMean (emulateInl ℓ₁' (D σ) >>= fun r => Pure.pure r.2) ℓ₂_zk
            (fun ℓ₃_zk _ => totalWork εPost ℓ₃_zk - totalWork εPost ℓ₂_zk)))
    rw [hreal, hsim, hpost, totalWork_liftRate]
    exact hzk s₀ pk sk hkey (projInr ℓ₁) (nodupKeys_projInr hnd₁) D_zk
  unfold sign sim evalProb evalSimProb postWorkFrom
  erw [bind_assoc, bind_assoc, evalMean_call_step, evalSimMean_call_step, evalSimMean_call_step]
  cases hlook : Log.lookup ℓ₀ (Sum.inl ()) (pk, m) with
  | some s₀ =>
      dsimp only
      exact hbranch s₀ ℓ₀ hnd
  | none =>
      dsimp only
      erw [← (Draw.uniform Seed).mean_sub]
      refine ((Draw.uniform Seed).abs_mean_le _).trans ?_
      calc
        (Draw.uniform Seed).mean (fun s₀ =>
            |evalMean (PAlgo.lift (Oracles.inr O₁ O_zk) (zkProve s₀ pk sk) >>= D)
               (Log.snoc ℓ₀ (Sum.inl ()) (pk, m) s₀)
               (fun _ b => @ite ℝ (b = true) (Classical.propDecidable (b = true)) 1 0) -
             evalSimMean (liftInrSim (zkSim s₀ pk) >>= fun σ => SimAlgo.ofPAlgo (D σ))
               (Log.snoc ℓ₀ (Sum.inl ()) (pk, m) s₀)
               (fun _ b => @ite ℝ (b = true) (Classical.propDecidable (b = true)) 1 0)|)
            ≤ (Draw.uniform Seed).mean (fun s₀ =>
                (εStat + totalWork (liftRate εPre) ℓ₀) +
                  postWorkFrom (liftRate εPost) (liftInrSim (zkSim s₀ pk))
                    (Log.snoc ℓ₀ (Sum.inl ()) (pk, m) s₀) D) := by
              refine (Draw.uniform Seed).mean_mono fun s₀ _ => ?_
              have hb := hbranch s₀ (Log.snoc ℓ₀ (Sum.inl ()) (pk, m) s₀)
                (Log.nodupKeys_snoc_fresh s₀ hnd hlook)
              unfold evalProb evalSimProb at hb
              simpa only [totalWork_liftRate, projInr_snoc_inl, add_assoc] using hb
        _ = εStat + totalWork (liftRate εPre) ℓ₀ +
              (Draw.uniform Seed).mean (fun s₀ =>
                evalSimMean (liftInrSim (zkSim s₀ pk))
                  (Log.snoc ℓ₀ (Sum.inl ()) (pk, m) s₀) (fun ℓ₁ π =>
                    evalMean (D π) ℓ₁ (fun ℓ₂ _ =>
                      totalWork (liftRate εPost) ℓ₂ - totalWork (liftRate εPost) ℓ₁))) := by
              erw [(Draw.uniform Seed).mean_add, (Draw.uniform Seed).mean_const]
              rfl

end SeededSig

/-! ## 6. Chained-Sponge Cross-Seed Non-Malleability (`Chained`) -/

namespace Chained

/-- All `.fs` input chaining states `cv : Digest` appearing in a patch log `patches`. -/
def patchStates {Base : Oracles} {Digest Block Out : Type} {SQ : SqueezeSpec Digest Out}
    (patches : Log (realOracles Base Block SQ)) : Finset Digest :=
  (patches.filterMap fun e =>
    match e with
    | ⟨.fs, (cv, _), _⟩ => some cv
    | ⟨.base _, _, _⟩ => none).toFinset

/-- Every entry in `patches` targets the `.fs` oracle (never `.base`). -/
def OnlyFSPatches {Base : Oracles} {Digest Block Out : Type} {SQ : SqueezeSpec Digest Out}
    (patches : Log (realOracles Base Block SQ)) : Prop :=
  ∀ e ∈ patches, e.idx = .fs

private theorem mem_patchStates_of_mem_keysOf {Base : Oracles} {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {patches : Log (realOracles Base Block SQ)}
    {cv : Digest} {blk : Block}
    (hmem : (⟨.fs, (cv, blk)⟩ : Oracles.Key (realOracles Base Block SQ)) ∈ Log.keysOf patches) :
    cv ∈ patchStates patches := by
  simp only [Log.keysOf, List.mem_toFinset, List.mem_map] at hmem
  rcases hmem with ⟨⟨idx, inp, out⟩, he, hk⟩
  cases idx with
  | base _ => cases hk
  | fs =>
      simp only [Log.entryKey, Sigma.mk.inj_iff, heq_eq_eq] at hk
      rcases inp with ⟨cv', blk'⟩
      rcases Prod.mk.inj hk.2 with ⟨rfl, rfl⟩
      simp only [patchStates, List.mem_toFinset, List.mem_filterMap]
      exact ⟨⟨.fs, (cv', blk'), out⟩, he, rfl⟩

private theorem not_mem_keysOf_base_of_onlyFS {Base : Oracles} {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {patches : Log (realOracles Base Block SQ)}
    (hfs : OnlyFSPatches patches) (i : Base.Idx) (x : Base.In i) :
    (⟨.base i, x⟩ : Oracles.Key (realOracles Base Block SQ)) ∉ Log.keysOf patches := by
  simp only [Log.keysOf, List.mem_toFinset, List.mem_map]
  rintro ⟨e, he, hk⟩
  have h := hfs e he
  rcases e with ⟨idx, _, _⟩
  dsimp at h
  subst h
  cases hk

private theorem touchesKeys_bind {O : Oracles} {α β : Type}
    {B : Finset (Oracles.Key O)} {ℓ : Log O} {v : VAlgo O α} {f : α → VAlgo O β}
    (h : VAlgo.TouchesKeys B ℓ (v >>= f)) :
    VAlgo.TouchesKeys B ℓ v ∨
      ∃ a, Log.runOnLog ℓ v = some a ∧ VAlgo.TouchesKeys B ℓ (f a) := by
  induction v with
  | pure a => exact Or.inr ⟨a, rfl, h⟩
  | query i x k ih =>
      rcases h with hmem | ⟨y, hlook, hcont⟩
      · exact Or.inl (Or.inl hmem)
      · rcases ih y hcont with hv | ⟨a, hrun, hf⟩
        · exact Or.inl (Or.inr ⟨y, hlook, hv⟩)
        · exact Or.inr ⟨a, by simp [Log.runOnLog, hlook, hrun], hf⟩

private theorem touchesKeys_liftBase_false {Base : Oracles} {Digest Block Out α : Type}
    {SQ : SqueezeSpec Digest Out} {patches : Log (realOracles Base Block SQ)}
    (hfs : OnlyFSPatches patches) (ℓ : Log (realOracles Base Block SQ)) (v : VAlgo Base α) :
    ¬ VAlgo.TouchesKeys (Log.keysOf patches) ℓ (VAlgo.lift (baseHom Base Block SQ) v) := by
  induction v with
  | pure _ => exact id
  | query i x k ih =>
      rintro (hmem | ⟨y, _, hcont⟩)
      · exact not_mem_keysOf_base_of_onlyFS hfs i x hmem
      · exact ih y hcont

private theorem touchesKeys_runAbsorbPrefix {Base : Oracles} {Digest Block Out : Type}
    (SQ : SqueezeSpec Digest Out) {patches ℓ : Log (realOracles Base Block SQ)}
    (L : ℕ) (blks : Fin (L + 1) → Block) (cv : Digest)
    (h : VAlgo.TouchesKeys (Log.keysOf patches) ℓ (SpongePlan.runAbsorbPrefix SQ L blks cv)) :
    cv ∈ patchStates patches ∨
      ∃ (cv₀ : Digest) (blk₀ : Block) (out₀ : Out),
        (⟨.fs, (cv₀, blk₀)⟩ : Oracles.Key (realOracles Base Block SQ)) ∉ Log.keysOf patches ∧
        Log.lookup ℓ .fs (cv₀, blk₀) = some out₀ ∧
        SQ.nextState out₀ ∈ patchStates patches := by
  induction L generalizing cv with
  | zero => cases h
  | succ L' ih =>
      unfold SpongePlan.runAbsorbPrefix at h
      rcases h with hmem | ⟨out₀, hlook, hcont⟩
      · exact Or.inl (mem_patchStates_of_mem_keysOf hmem)
      · by_cases hmem₀ : (⟨.fs, (cv, blks 0)⟩ : Oracles.Key (realOracles Base Block SQ)) ∈
            Log.keysOf patches
        · exact Or.inl (mem_patchStates_of_mem_keysOf hmem₀)
        · rcases ih (fun j => blks j.succ) (SQ.nextState out₀) hcont with hhit | hstep
          · exact Or.inr ⟨cv, blks 0, out₀, hmem₀, hlook, hhit⟩
          · exact Or.inr hstep

private theorem touchesKeys_runSqueeze {Base : Oracles} {Digest Block Out : Type}
    (SQ : SqueezeSpec Digest Out) {patches ℓ : Log (realOracles Base Block SQ)}
    (S : ℕ) (contBlk : Fin S → Block) (cv : Digest) (blk : Block)
    (h : VAlgo.TouchesKeys (Log.keysOf patches) ℓ (SpongePlan.runSqueeze SQ S contBlk cv blk)) :
    cv ∈ patchStates patches ∨
      ∃ (cv₀ : Digest) (blk₀ : Block) (out₀ : Out),
        (⟨.fs, (cv₀, blk₀)⟩ : Oracles.Key (realOracles Base Block SQ)) ∉ Log.keysOf patches ∧
        Log.lookup ℓ .fs (cv₀, blk₀) = some out₀ ∧
        SQ.nextState out₀ ∈ patchStates patches := by
  induction S generalizing cv blk with
  | zero =>
      unfold SpongePlan.runSqueeze at h
      rcases h with hmem | ⟨_, _, hfalse⟩
      · exact Or.inl (mem_patchStates_of_mem_keysOf hmem)
      · cases hfalse
  | succ S' ih =>
      unfold SpongePlan.runSqueeze at h
      rcases touchesKeys_bind h with hhead | ⟨out₀, hrun₀, htail⟩
      · rcases hhead with hmem | ⟨_, _, hfalse⟩
        · exact Or.inl (mem_patchStates_of_mem_keysOf hmem)
        · cases hfalse
      · simp only [VAlgo.call, Log.runOnLog] at hrun₀
        cases hlook : Log.lookup ℓ .fs (cv, blk) with
        | none => rw [hlook] at hrun₀; cases hrun₀
        | some y =>
            rw [hlook] at hrun₀; injection hrun₀ with hy; subst hy
            rcases touchesKeys_bind htail with hrec | ⟨_, _, hfalse⟩
            · by_cases hmem₀ : (⟨.fs, (cv, blk)⟩ : Oracles.Key (realOracles Base Block SQ)) ∈
                  Log.keysOf patches
              · exact Or.inl (mem_patchStates_of_mem_keysOf hmem₀)
              · rcases ih (fun j => contBlk j.succ) (SQ.nextState y) (contBlk 0) hrec with hhit | hstep
                · exact Or.inr ⟨cv, blk, y, hmem₀, hlook, hhit⟩
                · exact Or.inr hstep
            · cases hfalse

private theorem runAbsorbPrefix_cv_chain {Base : Oracles} {Digest Block Out : Type}
    (SQ : SqueezeSpec Digest Out) {patches ℓ : Log (realOracles Base Block SQ)}
    (L : ℕ) (blks : Fin (L + 1) → Block) (cv cvOut : Digest) (lastBlk : Block)
    (hnot : ¬ VAlgo.TouchesKeys (Log.keysOf patches) ℓ (SpongePlan.runAbsorbPrefix SQ L blks cv))
    (hrun : Log.runOnLog ℓ (SpongePlan.runAbsorbPrefix SQ L blks cv) = some (cvOut, lastBlk)) :
    cvOut = cv ∨
      ∃ (cv₀ : Digest) (blk₀ : Block) (out₀ : Out),
        (⟨.fs, (cv₀, blk₀)⟩ : Oracles.Key (realOracles Base Block SQ)) ∉ Log.keysOf patches ∧
        Log.lookup ℓ .fs (cv₀, blk₀) = some out₀ ∧
        SQ.nextState out₀ = cvOut := by
  induction L generalizing cv with
  | zero =>
      simp only [SpongePlan.runAbsorbPrefix, Pure.pure, Log.runOnLog] at hrun
      injection hrun with hp
      exact Or.inl (Prod.mk.inj hp).1.symm
  | succ L' ih =>
      unfold SpongePlan.runAbsorbPrefix at hrun hnot
      have hmem₀ : (⟨.fs, (cv, blks 0)⟩ : Oracles.Key (realOracles Base Block SQ)) ∉
          Log.keysOf patches := fun hm => hnot (Or.inl hm)
      rw [Log.runOnLog_bind] at hrun
      simp only [VAlgo.call, Log.runOnLog] at hrun
      cases hlook : Log.lookup ℓ .fs (cv, blks 0) with
      | none => rw [hlook] at hrun; cases hrun
      | some out₀ =>
          rw [hlook, Option.bind_some] at hrun
          have hnot_next : ¬ VAlgo.TouchesKeys (Log.keysOf patches) ℓ
              (SpongePlan.runAbsorbPrefix SQ L' (fun j => blks j.succ) (SQ.nextState out₀)) :=
            fun ht => hnot (Or.inr ⟨out₀, hlook, ht⟩)
          rcases ih (fun j => blks j.succ) (SQ.nextState out₀) hnot_next hrun with rfl | hstep
          · exact Or.inr ⟨cv, blks 0, out₀, hmem₀, hlook, rfl⟩
          · exact Or.inr hstep

private theorem runSqueeze_cv_chain {Base : Oracles} {Digest Block Out : Type}
    (SQ : SqueezeSpec Digest Out) {patches ℓ : Log (realOracles Base Block SQ)}
    (S : ℕ) (contBlk : Fin S → Block) (cv : Digest) (blk : Block)
    (outs : Fin (S + 1) → Out) (cvNext : Digest)
    (hnot : ¬ VAlgo.TouchesKeys (Log.keysOf patches) ℓ (SpongePlan.runSqueeze SQ S contBlk cv blk))
    (hrun : Log.runOnLog ℓ (SpongePlan.runSqueeze SQ S contBlk cv blk) = some (outs, cvNext)) :
    ∃ (cv₀ : Digest) (blk₀ : Block) (out₀ : Out),
      (⟨.fs, (cv₀, blk₀)⟩ : Oracles.Key (realOracles Base Block SQ)) ∉ Log.keysOf patches ∧
      Log.lookup ℓ .fs (cv₀, blk₀) = some out₀ ∧
      SQ.nextState out₀ = cvNext := by
  induction S generalizing cv blk with
  | zero =>
      unfold SpongePlan.runSqueeze at hrun hnot
      have hmem₀ : (⟨.fs, (cv, blk)⟩ : Oracles.Key (realOracles Base Block SQ)) ∉
          Log.keysOf patches := fun hm => hnot (Or.inl hm)
      simp only [VAlgo.call, Bind.bind, VAlgo.bind, Pure.pure, Log.runOnLog] at hrun
      cases hlook : Log.lookup ℓ .fs (cv, blk) with
      | none => rw [hlook] at hrun; cases hrun
      | some out₀ =>
          rw [hlook] at hrun
          injection hrun with hp
          exact ⟨cv, blk, out₀, hmem₀, hlook, (Prod.mk.inj hp).2⟩
  | succ S' ih =>
      unfold SpongePlan.runSqueeze at hrun hnot
      rw [Log.runOnLog_bind] at hrun
      simp only [VAlgo.call, Log.runOnLog] at hrun
      cases hlook : Log.lookup ℓ .fs (cv, blk) with
      | none => rw [hlook] at hrun; cases hrun
      | some y₀ =>
          rw [hlook, Option.bind_some, Log.runOnLog_bind] at hrun
          cases hrun_tail : Log.runOnLog ℓ
              (SpongePlan.runSqueeze SQ S' (fun j => contBlk j.succ) (SQ.nextState y₀) (contBlk 0)) with
          | none => rw [hrun_tail] at hrun; cases hrun
          | some p_tail =>
              rw [hrun_tail, Option.bind_some] at hrun
              simp only [Pure.pure, Log.runOnLog] at hrun
              injection hrun with hp
              have hcv_eq : p_tail.2 = cvNext := (Prod.mk.inj hp).2
              subst hcv_eq
              have hnot_tail : ¬ VAlgo.TouchesKeys (Log.keysOf patches) ℓ
                  (SpongePlan.runSqueeze SQ S' (fun j => contBlk j.succ) (SQ.nextState y₀) (contBlk 0)) := by
                intro ht
                apply hnot
                change VAlgo.TouchesKeys (Log.keysOf patches) ℓ
                  (VAlgo.query (O := realOracles Base Block SQ) .fs (cv, blk) fun (out₀ : Out) =>
                    SpongePlan.runSqueeze SQ S' (fun j => contBlk j.succ) (SQ.nextState out₀) (contBlk 0) >>=
                      fun (r : (Fin (S' + 1) → Out) × Digest) =>
                        Pure.pure (Fin.cons (α := fun _ => Out) out₀ r.1, r.2))
                exact Or.inr ⟨y₀, hlook, VAlgo.touchesKeys_bind_left _ ht⟩
              exact ih (fun j => contBlk j.succ) (SQ.nextState y₀) (contBlk 0)
                p_tail.1 hnot_tail hrun_tail

/-- **Headline Theorem (`Chained.streamVerifyAt_touchesKeys_fs`):**
Chained-Sponge Non-Malleability Theorem! For **any** `SpongePlan` verifier starting from seed `s*`
and **any** `.fs`-only simulator patch table `patches`, if `streamVerifyAt SQ s* sp π` touches any
key in `patches`, then **either**:
1. `s* ∈ patchStates patches` (the starting seed `s*` itself collided into a patched state), **or**
2. There is an unpatched `.fs` query `(cv₀, blk₀) ∉ keysOf patches` in `ℓ` whose output `out₀`
   satisfies `SQ.nextState out₀ ∈ patchStates patches` (a real `.fs` squeeze collided into `patchStates`)! -/
theorem streamVerifyAt_touchesKeys_fs {Base : Oracles} {Digest Block Out Proof α : Type}
    (SQ : SqueezeSpec Digest Out) {p : Interact Base α}
    (sp : SpongePlan Block Out SQ Proof p)
    {patches ℓ : Log (realOracles Base Block SQ)}
    (hfs : OnlyFSPatches patches)
    (sStar : Digest) (π : Proof)
    (htouch : VAlgo.TouchesKeys (Log.keysOf patches) ℓ (sp.streamVerifyAt SQ sStar π)) :
    sStar ∈ patchStates patches ∨
      ∃ (cv₀ : Digest) (blk₀ : Block) (out₀ : Out),
        (⟨.fs, (cv₀, blk₀)⟩ : Oracles.Key (realOracles Base Block SQ)) ∉ Log.keysOf patches ∧
        Log.lookup ℓ .fs (cv₀, blk₀) = some out₀ ∧
        SQ.nextState out₀ ∈ patchStates patches := by
  induction p generalizing Proof sStar with
  | ret _ => cases htouch
  | check chk k ih =>
      unfold SpongePlan.streamVerifyAt at htouch
      rcases touchesKeys_bind htouch with hchk | ⟨ok, _, hcont⟩
      · exact False.elim (touchesKeys_liftBase_false hfs ℓ _ hchk)
      · split_ifs at hcont with hok
        · exact ih sp.2.2 sStar (sp.2.1.down π).2 hcont
        · cases hcont
  | round d accept k ih =>
      unfold SpongePlan.streamVerifyAt at htouch
      let rp := sp.2.1
      let m := (sp.2.2.1.down π).1.1
      let raw := (sp.2.2.1.down π).1.2
      let π' := (sp.2.2.1.down π).2
      dsimp only at htouch
      rcases touchesKeys_bind htouch with habs | ⟨⟨cv_L, lastBlk⟩, hrun_abs, hrest⟩
      · exact touchesKeys_runAbsorbPrefix SQ rp.L (rp.encode m raw) sStar habs
      · dsimp only at hrest
        by_cases habs_touch : VAlgo.TouchesKeys (Log.keysOf patches) ℓ
            (SpongePlan.runAbsorbPrefix SQ rp.L (rp.encode m raw) sStar)
        · exact touchesKeys_runAbsorbPrefix SQ rp.L (rp.encode m raw) sStar habs_touch
        · rcases touchesKeys_bind hrest with hsq | ⟨⟨outs, cvNext⟩, hrun_sq, htail⟩
          · rcases touchesKeys_runSqueeze SQ rp.S rp.contBlock cv_L lastBlk hsq with hcvL | hstep
            · rcases runAbsorbPrefix_cv_chain SQ rp.L (rp.encode m raw) sStar cv_L lastBlk
                  habs_touch hrun_abs with rfl | ⟨cv₀, blk₀, out₀, hnm, hlk, hnx⟩
              · exact Or.inl hcvL
              · exact Or.inr ⟨cv₀, blk₀, out₀, hnm, hlk, hnx ▸ hcvL⟩
            · exact Or.inr hstep
          · dsimp only at htail
            by_cases hsq_touch : VAlgo.TouchesKeys (Log.keysOf patches) ℓ
                (SpongePlan.runSqueeze SQ rp.S rp.contBlock cv_L lastBlk)
            · rcases touchesKeys_runSqueeze SQ rp.S rp.contBlock cv_L lastBlk hsq_touch with hcvL | hstep
              · rcases runAbsorbPrefix_cv_chain SQ rp.L (rp.encode m raw) sStar cv_L lastBlk
                    habs_touch hrun_abs with rfl | ⟨cv₀, blk₀, out₀, hnm, hlk, hnx⟩
                · exact Or.inl hcvL
                · exact Or.inr ⟨cv₀, blk₀, out₀, hnm, hlk, hnx ▸ hcvL⟩
              · exact Or.inr hstep
            · split_ifs at htail with hpow
              · rcases ih m (rp.decode outs) (sp.2.2.2 m (rp.decode outs)) cvNext π' htail with hcvNext | hstep
                · rcases runSqueeze_cv_chain SQ rp.S rp.contBlock cv_L lastBlk outs cvNext
                      hsq_touch hrun_sq with ⟨cv₀, blk₀, out₀, hnm, hlk, hnx⟩
                  exact Or.inr ⟨cv₀, blk₀, out₀, hnm, hlk, hnx ▸ hcvNext⟩
                · exact Or.inr hstep
              · cases htail

/-- Boolean `verifyBool` corollary of `streamVerifyAt_touchesKeys_fs`. -/
theorem verifyBool_touchesKeys_fs {Base : Oracles} {Digest Block Out Proof α : Type}
    (SQ : SqueezeSpec Digest Out) {p : Interact Base α}
    (sp : SpongePlan Block Out SQ Proof p)
    {patches ℓ : Log (realOracles Base Block SQ)}
    (hfs : OnlyFSPatches patches)
    (sStar : Digest) (π : Proof)
    (htouch : VAlgo.TouchesKeys (Log.keysOf patches) ℓ (sp.verifyBool SQ sStar π)) :
    sStar ∈ patchStates patches ∨
      ∃ (cv₀ : Digest) (blk₀ : Block) (out₀ : Out),
        (⟨.fs, (cv₀, blk₀)⟩ : Oracles.Key (realOracles Base Block SQ)) ∉ Log.keysOf patches ∧
        Log.lookup ℓ .fs (cv₀, blk₀) = some out₀ ∧
        SQ.nextState out₀ ∈ patchStates patches := by
  unfold SpongePlan.verifyBool SpongePlan.streamVerify at htouch
  rcases touchesKeys_bind htouch with hsv | ⟨opt, _, hret⟩
  · exact streamVerifyAt_touchesKeys_fs SQ sp hfs sStar π hsv
  · cases opt <;> cases hret

private theorem touchesKeys_projInr_of_lift {O₁ O₂ : Oracles} {α : Type}
    {patches ℓ : Log (O₁ ⊕ₒ O₂)} {v : VAlgo O₂ α}
    (htouch : VAlgo.TouchesKeys (Log.keysOf patches) ℓ (VAlgo.lift (Oracles.inr O₁ O₂) v)) :
    VAlgo.TouchesKeys (Log.keysOf (SeededSig.projInr patches)) (SeededSig.projInr ℓ) v := by
  induction v with
  | pure _ => exact htouch
  | query j x k ih =>
      rcases htouch with hmem | ⟨y, hlk, hrec⟩
      · refine Or.inl ?_
        clear ih k ℓ
        induction patches with
        | nil => simp [Log.keysOf] at hmem
        | cons e rest ihp =>
            rcases e with ⟨i | j', x', y'⟩
            · simp only [Log.keysOf, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hmem
              rcases hmem with hk | hr
              · cases (Sigma.mk.inj_iff.mp hk).1
              · exact ihp hr
            · simp only [SeededSig.projInr, Log.keysOf, List.map_cons, List.toFinset_cons,
                Finset.mem_insert] at hmem ⊢
              rcases hmem with hk | hr
              · rcases Sigma.mk.inj_iff.mp hk with ⟨hidx, hx⟩
                injection hidx with hj
                subst hj
                cases eq_of_heq hx
                exact Or.inl rfl
              · exact Or.inr (ihp hr)
      · exact Or.inr ⟨y, (SeededSig.lookup_projInr ℓ j x).trans hlk, ih y hrec⟩

/-- **Seeded Chained-Sponge Non-Malleability (`Chained.seededVerify_touchesKeys_fs`):**
In the seeded signature ROM `SeededSig.sigOracles PK Msg Digest (realOracles Base Block SQ)`,
if `patches` contains only `.inr` entries whose `projInr` is `.fs`-only, and
`SeededSig.verify (fun s₀ pk' σ => (sp pk').verifyBool SQ s₀ σ) pk mStar σStar` touches
`Log.keysOf patches` on `ℓ`, then `(pk, mStar)` resolved to some `sStar : Digest` in `ℓ` such that
either `sStar ∈ patchStates (SeededSig.projInr patches)` or an unpatched `.fs` entry in
`SeededSig.projInr ℓ` outputs `SQ.nextState out₀ ∈ patchStates (SeededSig.projInr patches)`! -/
theorem seededVerify_touchesKeys_fs {Base : Oracles} {PK Msg Digest Block Out Proof : Type}
    {α : PK → Type} [Fintype Digest] [Nonempty Digest]
    (SQ : SqueezeSpec Digest Out) {p : ∀ pk : PK, Interact Base (α pk)}
    (sp : ∀ pk : PK, SpongePlan Block Out SQ Proof (p pk))
    {patches ℓ : Log (SeededSig.sigOracles PK Msg Digest (realOracles Base Block SQ))}
    (hnoInl : ∀ e ∈ patches, ∃ j, e.idx = Sum.inr j)
    (hfs : OnlyFSPatches (SeededSig.projInr patches))
    (pk : PK) (mStar : Msg) (σStar : Proof)
    (htouch : VAlgo.TouchesKeys (Log.keysOf patches) ℓ
      (SeededSig.verify (fun s₀ pk' σ => (sp pk').verifyBool SQ s₀ σ) pk mStar σStar)) :
    ∃ sStar : Digest,
      Log.lookup ℓ (Sum.inl ()) (pk, mStar) = some sStar ∧
      (sStar ∈ patchStates (SeededSig.projInr patches) ∨
        ∃ (cv₀ : Digest) (blk₀ : Block) (out₀ : Out),
          (⟨.fs, (cv₀, blk₀)⟩ : Oracles.Key (realOracles Base Block SQ)) ∉
            Log.keysOf (SeededSig.projInr patches) ∧
          Log.lookup (SeededSig.projInr ℓ) .fs (cv₀, blk₀) = some out₀ ∧
          SQ.nextState out₀ ∈ patchStates (SeededSig.projInr patches)) := by
  rcases htouch with hmemInl | ⟨sStar, hlook, hcont⟩
  · simp only [Log.keysOf, List.mem_toFinset, List.mem_map] at hmemInl
    rcases hmemInl with ⟨e, he, hk⟩
    rcases hnoInl e he with ⟨j, hj⟩
    have hidx : e.idx = Sum.inl () := (Sigma.mk.inj_iff.mp hk).1
    rw [hj] at hidx
    cases hidx
  · let sStar' : Digest := sStar
    exact ⟨sStar', hlook,
      verifyBool_touchesKeys_fs SQ (sp pk) hfs sStar' σStar
        (touchesKeys_projInr_of_lift hcont)⟩

/-- **End-to-End Chained-Sponge Signature Security (`Chained.spongeSig_eufCma_le_owf`):**
Combines `SpongePlan.withStatement` + `SpongePlan.adaptiveKnowledgeSound` + `eufCma_le_owf`
over `realOracles Base Block SQ`: absorbing `(pk, m)` from `configSeed` across `L_init + 1` blocks
automatically discharges straight-line `AdaptiveKnowledgeSound` with `spongeError`! -/
theorem spongeSig_eufCma_le_owf {Base : Oracles} {PK SK Msg Digest Block Out Proof α : Type}
    [DecidableEq PK] [DecidableEq Msg]
    (skDist : Draw SK) (F : SK → PK)
    (BaseH : DigestHash Base Digest) (blockRefs : Block → Finset Digest)
    (SQ : SqueezeSpec Digest Out)
    {hMax rMax : ℕ}
    (hHash : ∀ i, BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ hMax)
    (hBlk : ∀ blk, 1 + (blockRefs blk).card ≤ hMax)
    (hOther : ∀ i, ¬ BaseH.IsHash i → ∀ k, (BaseH.refs i k).card ≤ rMax)
    (configSeed : Digest)
    (L_init : ℕ) (encodeInit : (PK × Msg) → Fin (L_init + 1) → Block)
    (encodeInit_inj : Function.Injective encodeInit)
    (stmtDigests : PK → Finset Digest)
    (hstmtDigests : ∀ pm : PK × Msg,
      stmtDigests pm.1 ⊆ Finset.univ.biUnion (fun j : Fin (L_init + 1) => blockRefs (encodeInit pm j)))
    {rateFS : ℝ} (hrate0 : 0 ≤ rateFS)
    {outRoots : PK → α → Finset Digest} {Q_pot : PK → α → Pot Base}
    (hQ_fr : ∀ pk a, (Q_pot pk a).Frozen BaseH (outRoots pk a))
    {p : PK → Interact Base α}
    (sc : ∀ pk : PK, SoundCert BaseH (stmtDigests pk) (outRoots pk) Pot.zero (Q_pot pk) (p pk))
    (sp : ∀ pk : PK, SpongePlan Block Out SQ Proof (p pk))
    (halign : ∀ pk : PK, SpongeAligned blockRefs rateFS (sc pk) (sp pk))
    (extractA : PK → α → Log Base → Option SK)
    (hQ_pot : ∀ (pk : PK) (a : α) (ℓB : Log Base),
      Log.NodupKeys ℓB → Merkle.Clean BaseH ℓB →
      (¬ ∃ sk, extractA pk a ℓB = some sk ∧ F sk = pk) → 1 ≤ (Q_pot pk a).σ ℓB)
    (sign : PK → SK → Msg → PAlgo (realOracles Base Block SQ) Proof)
    (sim : PK → Msg → SimAlgo (realOracles Base Block SQ) Proof)
    {εStat : ℝ} {εPre εPost : (realOracles Base Block SQ).Idx → ℝ}
    (hzk : ZeroKnowledgeFrom (fun pm : PK × Msg => fun sk : SK => F sk = pm.1)
      (fun pm sk => sign pm.1 sk pm.2) (fun pm => sim pm.1 pm.2) εStat εPre εPost)
    {ratePre ratePost simPreCap provePostCap verPostCap : ℝ}
    (hratePre0 : 0 ≤ ratePre) (hratePost0 : 0 ≤ ratePost)
    (hsimCap0 : 0 ≤ simPreCap) (hproveCap0 : 0 ≤ provePostCap)
    (hεStat0 : 0 ≤ εStat) (hverCap0 : 0 ≤ verPostCap)
    (hεPre0 : ∀ i, 0 ≤ εPre i)
    (hεPre : ∀ i, εPre i ≤ ratePre)
    (hεPost : ∀ i, εPost i ≤ ratePost)
    (hsim_pre : ∀ pk m ℓ₀, Log.NodupKeys ℓ₀ →
      evalSimMean (sim pk m) ℓ₀ (fun ℓ₁ _ => totalWork εPre ℓ₁ - totalWork εPre ℓ₀) ≤ simPreCap)
    (hprove_post : ∀ pk sk m ℓ₀, F sk = pk → Log.NodupKeys ℓ₀ →
      evalMean (sign pk sk m) ℓ₀ (fun ℓ₁ _ => totalWork εPost ℓ₁ - totalWork εPost ℓ₀) ≤ provePostCap)
    (hver_post :
      let spUniv := SpongePlan.withStatement L_init encodeInit encodeInit_inj
        (fun pm : PK × Msg => sp pm.1)
      ∀ pk m σ ℓ₀, Log.NodupKeys ℓ₀ →
        evalMean (spUniv.verifyBool SQ configSeed ((pk, m), σ) : PAlgo (realOracles Base Block SQ) Bool) ℓ₀
          (fun ℓ₁ _ => totalWork εPost ℓ₁ - totalWork εPost ℓ₀) ≤ verPostCap)
    {q Q : ℕ} (adv : PK → CmaAdv (realOracles Base Block SQ) Msg Proof (Msg × Proof))
    (hq : ∀ pk, (adv pk).MaxSigns q)
    (hQ : ∀ pk, (adv pk).MaxQueries Q) :
    let spUniv := SpongePlan.withStatement L_init encodeInit encodeInit_inj
      (fun pm : PK × Msg => sp pm.1)
    let verify : PK → Msg → Proof → VAlgo (realOracles Base Block SQ) Bool :=
      fun pk m σ => spUniv.verifyBool SQ configSeed ((pk, m), σ)
    let extract : PK → Msg → Proof → Log (realOracles Base Block SQ) → Option SK :=
      fun pk m σ ℓ => SpongePlan.adaptiveExtract SQ configSeed spUniv
        (fun pm => extractA pm.1) (pk, m) σ ℓ
    evalProb (eufCmaGame skDist F sign verify adv) [] (fun _ b => b = true) ≤
      evalProb (owfGame skDist F (owfInverter skDist sim verify extract adv)) []
        (fun _ b => b = true) +
      cmaZkBound q Q εStat verPostCap ratePre ratePost simPreCap provePostCap 0 +
      skDist.mean (fun sk =>
        evalMean (virtCmaBody sim verify adv (F sk)) []
          (fun ℓ' _ => spongeError BaseH blockRefs SQ hMax rMax rateFS ℓ')) +
      skDist.mean (fun sk =>
        evalProb (virtCmaBody sim verify adv (F sk)) [] (CrossPatchEvent verify (F sk))) := by
  intro spUniv verify extract
  have hsound : AdaptiveKnowledgeSound
      (fun pm : PK × Msg => fun sk : SK => F sk = pm.1)
      (fun pm => verify pm.1 pm.2)
      (fun pm => extract pm.1 pm.2)
      (spongeError BaseH blockRefs SQ hMax rMax rateFS) :=
    SpongePlan.adaptiveKnowledgeSound
      (fun pm : PK × Msg => fun sk : SK => F sk = pm.1)
      BaseH blockRefs SQ hHash hBlk hOther configSeed
      L_init encodeInit encodeInit_inj
      (fun pm => stmtDigests pm.1) hstmtDigests hrate0
      (fun pm a => hQ_fr pm.1 a)
      (fun pm => sc pm.1) (fun pm => sp pm.1) (fun pm => halign pm.1)
      (fun pm => extractA pm.1) (fun pm a ℓB hnd hcl hno => hQ_pot pm.1 a ℓB hnd hcl hno)
  exact eufCma_le_owf skDist F sign verify sim extract hzk hsound
    hratePre0 hratePost0 hsimCap0 hproveCap0 hεStat0 hverCap0
    hεPre0 hεPre hεPost hsim_pre hprove_post hver_post adv hq hQ

end Chained

end
end Drift.Core
