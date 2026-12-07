import Drift.Core.Interact
import Drift.Core.Merkle

/-!
# Compositional Potential Calculus for `Interact` (`Drift.Core.SoundSpec`)

Attaches Hoare-style score/risk potentials `Pot Base` externally to any `Interact Base α`
effect tree via `SoundCert H inRoots outRoots P Q proto`:

1. **Zero-Injectivity Return (`SoundCert.ret`):**
   Pure return transformations (even many-to-one compressions like `compilePads`) need only
   monotonicity `Q a ≤ P` and root containment `outRoots a ⊆ inRoots` — **zero injectivity**.
2. **Higher-Order Monadic Composition (`SoundCert.bind`, `SoundCert.loop`, `SoundCert.dloop`):**
   Grafts `∀ a, SoundCert H (outRoots₁ a) outRoots₂ (Q a) R (f a)` directly onto
   `SoundCert H inRoots outRoots₁ P Q m`, unlocking `do`-notation, domain-halving loops,
   and black-box higher-order protocols (`outerWithApp`).
3. **Frozen-Validity Gating (`Pot.zeroWhen`, `SoundCert.zeroWhen`):**
   Turns any subprotocol proved in the positive `[0, 1]` agreement convention (`Drift.Coding`,
   ending at `Pot.accept`) into a cheat-score certificate zeroed out on valid extracted trees!
4. **Automatic Merkle Freezing & Clean-Backward Stability:**
   `extractNode_frozen_avoiding`, `verifyPath_backward_avoiding`, and
   `verifyMultiproof_backward_avoiding` hold for every `root ∈ inRoots` (including fake roots
   absorbed into Fiat–Shamir that have zero base Merkle preimages).
-/

namespace Drift.Core

open Finset
open scoped BigOperators Classical

noncomputable section

/-! ## 1. Clean Steps Avoiding Committed Roots & Potentials (`Pot`) -/

/-- A fresh query `(i, k, y)` on `Base` that preserves `Merkle.Clean H` and avoids colliding
with any already-committed digest in `roots` (such as Merkle roots absorbed into Fiat–Shamir). -/
def CleanStepAvoiding {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (ℓ : Log Base) (i : Base.Idx) (k : Base.In i) (y : Base.Out i) : Prop :=
  Log.NodupKeys ℓ ∧ Log.lookup ℓ i k = none ∧
  Merkle.Clean H (Log.snoc ℓ i k y) ∧
  ∀ hi : H.IsHash i, H.outDigest i hi y ∉ roots

theorem CleanStepAvoiding.mono {Base : Oracles} {Digest : Type}
    {H : DigestHash Base Digest} {r₁ r₂ : Finset Digest} (hsub : r₁ ⊆ r₂)
    {ℓ : Log Base} {i : Base.Idx} {k : Base.In i} {y : Base.Out i}
    (h : CleanStepAvoiding H r₂ ℓ i k y) :
    CleanStepAvoiding H r₁ ℓ i k y :=
  ⟨h.1, h.2.1, h.2.2.1, fun hi hmem => h.2.2.2 hi (hsub hmem)⟩

/-- A log predicate `V : Log Base → Prop` is frozen once all digests in `roots` are committed. -/
def PropFrozen {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest) (V : Log Base → Prop) : Prop :=
  ∀ ℓ i k y, CleanStepAvoiding H roots ℓ i k y → (V (Log.snoc ℓ i k y) ↔ V ℓ)

theorem PropFrozen.mono {Base : Oracles} {Digest : Type}
    {H : DigestHash Base Digest} {r₁ r₂ : Finset Digest} (hsub : r₁ ⊆ r₂)
    {V : Log Base → Prop} (h : PropFrozen H r₁ V) :
    PropFrozen H r₂ V :=
  fun ℓ i k y hc => h ℓ i k y (hc.mono hsub)

theorem propFrozen_const {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest) (P : Prop) :
    PropFrozen H roots (fun _ => P) :=
  fun _ _ _ _ _ => Iff.rfl

/-- Score `σ ≥ 0` and carried Doob risk `δ ≥ 0` indexed over a base-oracle log `Log Base`. -/
structure Pot (Base : Oracles) where
  σ : Log Base → ℝ
  δ : Log Base → ℝ := fun _ => 0
  σ_nonneg : ∀ ℓ, 0 ≤ σ ℓ
  δ_nonneg : ∀ ℓ, 0 ≤ δ ℓ := by intros; exact le_rfl

namespace Pot

variable {Base : Oracles} {Digest : Type}

/-- Zero potential (`σ = 0`, `δ = 0`). -/
def zero : Pot Base where
  σ := fun _ => 0
  δ := fun _ => 0
  σ_nonneg := fun _ => le_rfl
  δ_nonneg := fun _ => le_rfl

/-- Terminal accepting potential (`σ = 1`, `δ = 0`). -/
def accept : Pot Base where
  σ := fun _ => 1
  δ := fun _ => 0
  σ_nonneg := fun _ => zero_le_one
  δ_nonneg := fun _ => le_rfl

/-- Oracle-independent constant potential `(σ, δ)`. -/
def pure (σ : ℝ) (δ : ℝ := 0)
    (hσ : 0 ≤ σ := by first | positivity | (split_ifs <;> norm_num))
    (hδ : 0 ≤ δ := by first | positivity | (split_ifs <;> norm_num)) : Pot Base where
  σ := fun _ => σ
  δ := fun _ => δ
  σ_nonneg := fun _ => hσ
  δ_nonneg := fun _ => hδ

/-- Indicator potential of a log predicate `P : Log Base → Prop` (`1` if `P ℓ`, else `0`). -/
def bool (P : Log Base → Prop) : Pot Base where
  σ ℓ := if P ℓ then 1 else 0
  δ := fun _ => 0
  σ_nonneg _ := by split_ifs <;> norm_num
  δ_nonneg _ := le_rfl

/-- Construct a `Pot` with automatic nonnegativity discharge where possible. -/
def ofScore (σ : Log Base → ℝ) (δ : Log Base → ℝ := fun _ => 0)
    (hσ : ∀ ℓ, 0 ≤ σ ℓ := by intros; first | positivity | (split_ifs <;> norm_num))
    (hδ : ∀ ℓ, 0 ≤ δ ℓ := by intros; first | positivity | (split_ifs <;> norm_num)) :
    Pot Base where
  σ := σ
  δ := δ
  σ_nonneg := hσ
  δ_nonneg := hδ

/-- Replace the carried risk `δ` of an existing `Pot` without altering `σ`. -/
def withRisk (P : Pot Base) (δ : Log Base → ℝ)
    (hδ : ∀ ℓ, 0 ≤ δ ℓ := by intros; first | positivity | (split_ifs <;> norm_num)) :
    Pot Base where
  σ := P.σ
  δ := δ
  σ_nonneg := P.σ_nonneg
  δ_nonneg := hδ

/-- Gate `P` to `0` whenever `V ℓ` holds (`if V ℓ then 0 else P`). -/
def zeroWhen (V : Log Base → Prop) (P : Pot Base) : Pot Base where
  σ ℓ := if V ℓ then 0 else P.σ ℓ
  δ ℓ := if V ℓ then 0 else P.δ ℓ
  σ_nonneg ℓ := by split_ifs; exact le_rfl; exact P.σ_nonneg ℓ
  δ_nonneg ℓ := by split_ifs; exact le_rfl; exact P.δ_nonneg ℓ

/-- Carry an already-established bad-event envelope `B : Log Base → Prop` (`σ = 1, δ = 0` when `B ℓ`)
across any `Pot Base` without increasing drift on `B ℓ` branches. -/
def orBool (B : Log Base → Prop) (P : Pot Base) : Pot Base where
  σ ℓ := if B ℓ then 1 else P.σ ℓ
  δ ℓ := if B ℓ then 0 else P.δ ℓ
  σ_nonneg ℓ := by split_ifs; exact zero_le_one; exact P.σ_nonneg ℓ
  δ_nonneg ℓ := by split_ifs; exact le_rfl; exact P.δ_nonneg ℓ

/-- Combined Hoare ambient frame: bad-event envelope `B` (`σ = 1` when `B ℓ`) outside
valid-witness gating `V` (`σ = 0, δ = 0` when `¬ B ℓ ∧ V ℓ`). -/
def frame (B V : Log Base → Prop) (P : Pot Base) : Pot Base :=
  orBool B (zeroWhen V P)

/-- `(P.σ, P.δ)` is invariant across all clean fresh `Base` queries avoiding `roots`. -/
def Frozen (H : DigestHash Base Digest) (roots : Finset Digest) (P : Pot Base) : Prop :=
  ∀ ℓ i k y, CleanStepAvoiding H roots ℓ i k y →
    P.σ (Log.snoc ℓ i k y) = P.σ ℓ ∧ P.δ (Log.snoc ℓ i k y) = P.δ ℓ

theorem Frozen.mono {H : DigestHash Base Digest} {r₁ r₂ : Finset Digest} (hsub : r₁ ⊆ r₂)
    {P : Pot Base} (h : P.Frozen H r₁) : P.Frozen H r₂ :=
  fun ℓ i k y hc => h ℓ i k y (hc.mono hsub)

theorem zero_frozen (H : DigestHash Base Digest) (roots : Finset Digest) :
    (Pot.zero : Pot Base).Frozen H roots :=
  fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem accept_frozen (H : DigestHash Base Digest) (roots : Finset Digest) :
    (Pot.accept : Pot Base).Frozen H roots :=
  fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem pure_frozen (H : DigestHash Base Digest) (roots : Finset Digest)
    (σ δ : ℝ) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) :
    (Pot.pure σ δ hσ hδ : Pot Base).Frozen H roots :=
  fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem bool_frozen {H : DigestHash Base Digest} {roots : Finset Digest}
    {V : Log Base → Prop} (hV : PropFrozen H roots V) :
    (Pot.bool V).Frozen H roots := by
  intro ℓ i k y hc
  have hiff := hV ℓ i k y hc
  exact ⟨by dsimp [Pot.bool]; simp [hiff], rfl⟩

theorem zeroWhen_frozen {H : DigestHash Base Digest} {roots : Finset Digest}
    {V : Log Base → Prop} {P : Pot Base}
    (hV : PropFrozen H roots V) (hP : P.Frozen H roots) :
    (Pot.zeroWhen V P).Frozen H roots := by
  intro ℓ i k y hc
  have hiff := hV ℓ i k y hc
  have ⟨hσ, hδ⟩ := hP ℓ i k y hc
  dsimp [Pot.zeroWhen]
  exact ⟨by simp [hiff, hσ], by simp [hiff, hδ]⟩

theorem orBool_frozen {H : DigestHash Base Digest} {roots : Finset Digest}
    {B : Log Base → Prop} {P : Pot Base}
    (hB : PropFrozen H roots B) (hP : P.Frozen H roots) :
    (Pot.orBool B P).Frozen H roots := by
  intro ℓ i k y hc
  have hiff := hB ℓ i k y hc
  have ⟨hσ, hδ⟩ := hP ℓ i k y hc
  dsimp [Pot.orBool]
  exact ⟨by simp [hiff, hσ], by simp [hiff, hδ]⟩

theorem frame_frozen {H : DigestHash Base Digest} {roots : Finset Digest}
    {B V : Log Base → Prop} {P : Pot Base}
    (hB : PropFrozen H roots B) (hV : PropFrozen H roots V) (hP : P.Frozen H roots) :
    (Pot.frame B V P).Frozen H roots :=
  orBool_frozen hB (zeroWhen_frozen hV hP)

theorem orBool_drift_le_prob {Ω : Type*} {B_ev : Ω → Log Base → Prop}
    (d : Draw Ω) (filt : Ω → Bool) (P : Pot Base) (ℓ : Log Base)
    (hδ0 : P.δ ℓ = 0) :
    d.mean (fun ω =>
      if filt ω then
        max ((Pot.orBool (B_ev ω) P).σ ℓ - P.σ ℓ) 0 + (Pot.orBool (B_ev ω) P).δ ℓ
      else 0) ≤
    d.prob (fun ω => B_ev ω ℓ) := by
  unfold Draw.prob
  refine d.mean_mono fun ω _ => ?_
  dsimp only [Pot.orBool]
  by_cases hb : B_ev ω ℓ
  · simp only [hb, ↓reduceIte, add_zero]
    split_ifs
    · exact max_le (sub_le_self 1 (P.σ_nonneg ℓ)) zero_le_one
    · exact zero_le_one
  · simp only [hb, ↓reduceIte, hδ0, sub_self, max_self, add_zero, ite_self]
    exact le_rfl

theorem empty_frozen (roots : Finset Digest) (P : Pot Oracles.empty) :
    P.Frozen (DigestHash.empty Digest) roots :=
  fun _ i => i.elim

end Pot

/-! ## 2. Merkle Extraction Freezing & Clean-Backward Stability on `inRoots` -/

section MerkleAvoiding

variable {Base : Oracles} {Digest Val : Type}

private theorem lookupPreimage_eq_none_of_not_seen (H : DigestHash Base Digest)
    {ℓ : Log Base} {d : Digest} (hnot : d ∉ Merkle.seen H ℓ) :
    Merkle.lookupPreimage H ℓ d = none := by
  cases h : Merkle.lookupPreimage H ℓ d with
  | none => rfl
  | some e =>
      rcases Merkle.lookupPreimage_eq_some_spec H h with ⟨hmem, hi, hdig⟩
      exfalso
      apply hnot
      exact (Merkle.mem_seen_iff H ℓ d).mpr ⟨e, hmem, by simp [Merkle.entryDigests, hi, hdig]⟩

/-- Straight-line Merkle leaf extraction from any `root ∈ roots` is frozen across all
`CleanStepAvoiding H roots` steps — even if `root` has zero base Merkle preimages! -/
theorem extractNode_frozen_avoiding {H : DigestHash Base Digest} (T : Merkle.TreeSpec H Val)
    {roots : Finset Digest} {root : Digest} (hroot : root ∈ roots)
    {d : ℕ} {ℓ : Log Base} {i : Base.Idx} {k : Base.In i} {y : Base.Out i}
    (hc : CleanStepAvoiding H roots ℓ i k y) :
    Merkle.extractNode T (Log.snoc ℓ i k y) root = (Merkle.extractNode T ℓ root : BitPath d → Option Val) := by
  funext p
  by_cases hseen : root ∈ Merkle.seen H ℓ
  · exact Merkle.extractNode_stable T ℓ i k y hc.2.2.1 root hseen p
  · have hnone : Merkle.lookupPreimage H ℓ root = none :=
      lookupPreimage_eq_none_of_not_seen H hseen
    have hnone' : Merkle.lookupPreimage H (Log.snoc ℓ i k y) root = none := by
      rw [Merkle.lookupPreimage_snoc_ne H ℓ i k y root fun hi heq =>
        hc.2.2.2 hi (heq.symm ▸ hroot)]
      exact hnone
    cases p with
    | nil => simp [Merkle.extractNode, hnone, hnone']
    | cons _ _ => simp [Merkle.extractNode, hnone, hnone']

/-- Any `Pot` whose `σ` and `δ` depend on `ℓ` solely through `Merkle.extractNode T ℓ root`
for `root ∈ roots` is automatically `Pot.Frozen H roots`. -/
theorem Pot.frozen_of_extractNode {H : DigestHash Base Digest} (T : Merkle.TreeSpec H Val)
    {roots : Finset Digest} {root : Digest} (hroot : root ∈ roots) {d : ℕ}
    (σf δf : (BitPath d → Option Val) → ℝ)
    (hσ : ∀ w, 0 ≤ σf w) (hδ : ∀ w, 0 ≤ δf w) :
    (Pot.ofScore (fun ℓ => σf (Merkle.extractNode T ℓ root))
      (fun ℓ => δf (Merkle.extractNode T ℓ root))
      (fun _ => hσ _) (fun _ => hδ _)).Frozen H roots := by
  intro ℓ i k y hc
  have hex := extractNode_frozen_avoiding (d := d) T hroot hc
  exact ⟨congrArg σf hex, congrArg δf hex⟩

/-- Single-path `Merkle.verifyPath` satisfies clean-backward stability for any `root ∈ roots`. -/
theorem verifyPath_backward_avoiding {H : DigestHash Base Digest} (T : Merkle.TreeSpec H Val)
    {roots : Finset Digest} {root : Digest} (hroot : root ∈ roots)
    {d : ℕ} {ℓ : Log Base} {i : Base.Idx} {k : Base.In i} {y : Base.Out i}
    (hc : CleanStepAvoiding H roots ℓ i k y)
    {p : BitPath d} {v : Val} {pf : MerkleProof Digest d}
    (hver : Log.runOnLog (Log.snoc ℓ i k y) (Merkle.verifyPath T root p v pf) = some true) :
    Log.runOnLog ℓ (Merkle.verifyPath T root p v pf) = some true := by
  by_cases hseen : root ∈ Merkle.seen H ℓ
  · exact Merkle.verifyPath_clean_backward T hc.1 hc.2.2.1 hseen hver
  · exfalso
    have hcons := Merkle.verifyPath_consistent T hc.2.2.1 hver
    rw [congrFun (extractNode_frozen_avoiding T hroot hc) p] at hcons
    have hnone := lookupPreimage_eq_none_of_not_seen H hseen
    cases p with
    | nil => simp [Merkle.extractNode, hnone] at hcons
    | cons _ _ => simp [Merkle.extractNode, hnone] at hcons

/-- Deduplicated `Merkle.verifyMultiproof` satisfies clean-backward stability for any `root ∈ roots`. -/
theorem verifyMultiproof_backward_avoiding {H : DigestHash Base Digest} (T : Merkle.TreeSpec H Val)
    {roots : Finset Digest} {root : Digest} (hroot : root ∈ roots)
    {d : ℕ} {ℓ : Log Base} {i : Base.Idx} {k : Base.In i} {y : Base.Out i}
    (hc : CleanStepAvoiding H roots ℓ i k y)
    {entries : List (ℕ × Val)} {siblings : List Digest}
    (hver : Log.runOnLog (Log.snoc ℓ i k y) (Merkle.verifyMultiproof T d root entries siblings) = some true) :
    Log.runOnLog ℓ (Merkle.verifyMultiproof T d root entries siblings) = some true := by
  cases entries with
  | nil => exact hver
  | cons hd tl =>
      by_cases hseen : root ∈ Merkle.seen H ℓ
      · exact Merkle.verifyMultiproof_clean_backward T hc.1 hc.2.2.1 hseen hver
      · exfalso
        have hcons := (Merkle.verifyMultiproof_consistent T hc.2.2.1 hver hd.1 hd.2 List.mem_cons_self).2
        rw [congrFun (extractNode_frozen_avoiding T hroot hc) (BitPath.ofNat d hd.1)] at hcons
        have hnone := lookupPreimage_eq_none_of_not_seen H hseen
        cases hp : BitPath.ofNat d hd.1 with
        | nil => rw [hp] at hcons; simp [Merkle.extractNode, hnone] at hcons
        | cons _ _ => rw [hp] at hcons; simp [Merkle.extractNode, hnone] at hcons

end MerkleAvoiding

/-! ## 3. Inductive Soundness Certificates (`SoundCert`) -/

/-- External Hoare-style soundness certificate over an `Interact Base α` effect tree. -/
inductive SoundCert {Base : Oracles} {Digest : Type} (H : DigestHash Base Digest) :
    {α : Type} → (inRoots : Finset Digest) → (outRoots : α → Finset Digest) →
    Pot Base → (α → Pot Base) → Interact Base α → Type 1 where
  | ret {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
      {P : Pot Base} {Q : α → Pot Base} (a : α)
      (hroots : outRoots a ⊆ inRoots)
      (hfrozen : P.Frozen H inRoots)
      (hle : ∀ ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ →
        (Q a).σ ℓ ≤ P.σ ℓ ∧ (Q a).δ ℓ ≤ P.δ ℓ) :
      SoundCert H inRoots outRoots P Q (.ret a)
  | round {Msg Chal α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
      {P : Pot Base} {Q : α → Pot Base}
      {d : Draw Chal} {accept : Chal → Bool} {k : Msg → Chal → Interact Base α}
      (ε : ℝ) (hε : 0 ≤ ε)
      (digests : Msg → Finset Digest)
      (PM : Msg → Chal → Pot Base)
      (δ_msg : Log Base → Msg → ℝ)
      (hδ_nonneg : ∀ ℓ m, 0 ≤ δ_msg ℓ m)
      (hδ_sum : ∀ ℓ (S : Finset Msg), Log.NodupKeys ℓ → Merkle.Clean H ℓ →
        ∑ m ∈ S, δ_msg ℓ m ≤ P.δ ℓ)
      (hδ_frozen : ∀ m ℓ i x y,
        CleanStepAvoiding H (inRoots ∪ digests m) ℓ i x y →
        δ_msg (Log.snoc ℓ i x y) m = δ_msg ℓ m)
      (hfrozen : P.Frozen H inRoots)
      (hdrift : ∀ ℓ m, Log.NodupKeys ℓ → Merkle.Clean H ℓ →
        d.mean (fun c =>
          if accept c then max ((PM m c).σ ℓ - P.σ ℓ) 0 + (PM m c).δ ℓ else 0) ≤
        ε + δ_msg ℓ m)
      (hcont : ∀ m c,
        SoundCert H (inRoots ∪ digests m) outRoots (PM m c) Q (k m c)) :
      SoundCert H inRoots outRoots P Q (.round d accept k)
  | check {Aux α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
      {P : Pot Base} {Q : α → Pot Base}
      {chk : Aux → VAlgo Base Bool} {k : Interact Base α}
      (PM : Pot Base)
      (hfrozen : P.Frozen H inRoots)
      (hbackward : ∀ ℓ i x y aux,
        CleanStepAvoiding H inRoots ℓ i x y →
        Log.runOnLog (Log.snoc ℓ i x y) (chk aux) = some true →
        Log.runOnLog ℓ (chk aux) = some true)
      (hle : ∀ ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ →
        (∃ aux : Aux, Log.runOnLog ℓ (chk aux) = some true) →
        PM.σ ℓ ≤ P.σ ℓ ∧ PM.δ ℓ ≤ P.δ ℓ)
      (hcont : SoundCert H inRoots outRoots PM Q k) :
      SoundCert H inRoots outRoots P Q (.check chk k)

namespace SoundCert

variable {Base : Oracles} {Digest : Type} {H : DigestHash Base Digest}

/-! ## 4. Ergonomic Constructors & Structural Combinators -/

/-- Extract the top-level `Frozen` invariant directly from any `SoundCert`. -/
theorem frozen {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (c : SoundCert H inRoots outRoots P Q p) : P.Frozen H inRoots := by
  cases c with
  | ret _ _ hf _ => exact hf
  | round _ _ _ _ _ _ _ _ hf _ _ => exact hf
  | check _ hf _ _ _ => exact hf

/-- Standard `.round` constructor with `δ_msg = 0` (covers ordinary sumcheck, batching, and openings). -/
def simpleRound {Msg Chal α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base}
    {d : Draw Chal} {accept : Chal → Bool} {k : Msg → Chal → Interact Base α}
    (ε : ℝ) (hε : 0 ≤ ε)
    (digests : Msg → Finset Digest)
    (PM : Msg → Chal → Pot Base)
    (hfrozen : P.Frozen H inRoots)
    (hdrift : ∀ ℓ m, Log.NodupKeys ℓ → Merkle.Clean H ℓ →
      d.mean (fun c =>
        if accept c then max ((PM m c).σ ℓ - P.σ ℓ) 0 + (PM m c).δ ℓ else 0) ≤ ε)
    (hcont : ∀ m c, SoundCert H (inRoots ∪ digests m) outRoots (PM m c) Q (k m c)) :
    SoundCert H inRoots outRoots P Q (.round d accept k) :=
  .round ε hε digests PM (fun _ _ => 0)
    (fun _ _ => le_rfl)
    (fun ℓ _ _ _ => by simp [P.δ_nonneg ℓ])
    (fun _ _ _ _ _ _ => rfl)
    hfrozen
    (fun ℓ m hnd hcl => (hdrift ℓ m hnd hcl).trans_eq (add_zero ε).symm)
    hcont

/-- Pure boolean (`{0, 1}` predicate) round constructor: if `¬ ValidIn ℓ`, the probability over
`c ~ d` that `accept c` holds AND `ValidOut m c ℓ` becomes true is at most `ε`! -/
def boolRound {Msg Chal : Type} {inRoots : Finset Digest}
    {ValidIn : Log Base → Prop} {ValidOut : Msg → Chal → Log Base → Prop}
    {d : Draw Chal} {accept : Chal → Bool}
    (ε : ℝ) (hε : 0 ≤ ε)
    (digests : Msg → Finset Digest)
    (hfrozenIn : PropFrozen H inRoots ValidIn)
    (hfrozenOut : ∀ m c, PropFrozen H (inRoots ∪ digests m) (ValidOut m c))
    (herr : ∀ ℓ m, Log.NodupKeys ℓ → Merkle.Clean H ℓ → ¬ ValidIn ℓ →
      d.prob (fun c => accept c = true ∧ ValidOut m c ℓ) ≤ ε) :
    SoundCert H inRoots (fun mc => inRoots ∪ digests mc.1)
      (Pot.bool ValidIn) (fun mc => Pot.bool (ValidOut mc.1 mc.2))
      (Interact.sendDraw Msg d accept) := by
  refine simpleRound ε hε digests (fun m c => Pot.bool (ValidOut m c))
    (Pot.bool_frozen hfrozenIn) (fun ℓ m hnd hcl => ?_) (fun m c => ?_)
  · by_cases hv : ValidIn ℓ
    · refine le_trans ?_ hε
      refine le_of_eq ((d.mean_congr fun c _ => ?_).trans (d.mean_const 0))
      dsimp [Pot.bool]
      by_cases ha : accept c = true <;> by_cases ho : ValidOut m c ℓ <;> simp [hv, ha, ho]
    · refine le_trans ?_ (herr ℓ m hnd hcl hv)
      unfold Draw.prob
      refine d.mean_mono fun c _ => ?_
      dsimp [Pot.bool]
      by_cases ha : accept c = true <;> by_cases ho : ValidOut m c ℓ <;> simp [hv, ha, ho]
  · exact .ret (m, c) Subset.rfl (Pot.bool_frozen (hfrozenOut m c)) fun _ _ _ => ⟨le_rfl, le_rfl⟩

/-- Certificate for `Interact.guard ok`: when `ok = true`, `(Q ()).σ ≤ P.σ ∧ (Q ()).δ ≤ P.δ`. -/
def ofGuard {inRoots : Finset Digest} {P : Pot Base} {Q : Unit → Pot Base}
    (ok : Bool) (hfrozen : P.Frozen H inRoots) (hQ : (Q ()).Frozen H inRoots)
    (hok : ok = true → ∀ ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ →
      (Q ()).σ ℓ ≤ P.σ ℓ ∧ (Q ()).δ ℓ ≤ P.δ ℓ) :
    SoundCert H inRoots (fun _ => inRoots) P Q (Interact.guard ok) :=
  .check (Q ()) hfrozen
    (fun _ _ _ _ _ _ h => h)
    (fun ℓ hnd hcl ⟨_, h⟩ => by
      simp only [Pure.pure, Log.runOnLog, Option.some.injEq] at h
      exact hok h ℓ hnd hcl)
    (.ret () Subset.rfl hQ fun _ _ _ => ⟨le_rfl, le_rfl⟩)

/-- Monotonicity in committed input roots (`r₁ ⊆ r₂`). -/
def monoIn {α : Type} {r₁ r₂ : Finset Digest} (hsub : r₁ ⊆ r₂)
    {outRoots : α → Finset Digest} {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α} :
    SoundCert H r₁ outRoots P Q p → SoundCert H r₂ outRoots P Q p
  | .ret a hroots hfrozen hle =>
      .ret a (hroots.trans hsub) (hfrozen.mono hsub) hle
  | .round ε hε digests PM δ_msg hδ_nn hδ_sum hδ_fr hfrozen hdrift hcont =>
      .round ε hε digests PM δ_msg hδ_nn hδ_sum
        (fun m ℓ i x y hc =>
          hδ_fr m ℓ i x y (hc.mono (Finset.union_subset_union_left hsub)))
        (hfrozen.mono hsub) hdrift
        (fun m c => monoIn (Finset.union_subset_union_left hsub) (hcont m c))
  | .check PM hfrozen hbackward hle hcont =>
      .check PM (hfrozen.mono hsub)
        (fun ℓ i x y aux hc => hbackward ℓ i x y aux (hc.mono hsub))
        hle (monoIn hsub hcont)

/-- Strengthen the precondition `P' ≤ P` (`P` has larger or equal score/risk allowance). -/
def conseqPre {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P P' : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (hfrozen : P.Frozen H inRoots)
    (hleP : ∀ ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ → P'.σ ℓ ≤ P.σ ℓ ∧ P'.δ ℓ ≤ P.δ ℓ)
    (c : SoundCert H inRoots outRoots P' Q p) : SoundCert H inRoots outRoots P Q p :=
  match p, c with
  | .ret a, .ret _ hroots _ hle =>
      .ret a hroots hfrozen fun ℓ hnd hcl =>
        ⟨(hle ℓ hnd hcl).1.trans (hleP ℓ hnd hcl).1,
         (hle ℓ hnd hcl).2.trans (hleP ℓ hnd hcl).2⟩
  | .round d _ _, .round ε hε digests PM δ_msg hδ_nn hδ_sum hδ_fr _ hdrift hcont =>
      .round ε hε digests PM δ_msg hδ_nn
        (fun ℓ S hnd hcl => (hδ_sum ℓ S hnd hcl).trans (hleP ℓ hnd hcl).2)
        hδ_fr hfrozen
        (fun ℓ m hnd hcl => by
          have hp := (hleP ℓ hnd hcl).1
          refine (d.mean_mono fun c _ => ?_).trans (hdrift ℓ m hnd hcl)
          split_ifs
          · have hmax : max ((PM m c).σ ℓ - P.σ ℓ) 0 ≤ max ((PM m c).σ ℓ - P'.σ ℓ) 0 :=
              max_le_max_right 0 (by linarith)
            linarith
          · exact le_rfl)
        hcont
  | .check _ _, .check PM _ hbackward hle hcont =>
      .check PM hfrozen hbackward
        (fun ℓ hnd hcl hex =>
          ⟨(hle ℓ hnd hcl hex).1.trans (hleP ℓ hnd hcl).1,
           (hle ℓ hnd hcl hex).2.trans (hleP ℓ hnd hcl).2⟩)
        hcont

/-- Weaken the postcondition `Q' ≤ Q` and/or shrink `outRoots' a ⊆ outRoots a`. -/
def conseqPost {α : Type} {inRoots : Finset Digest}
    {outRoots outRoots' : α → Finset Digest}
    {P : Pot Base} {Q Q' : α → Pot Base} {p : Interact Base α}
    (hroots' : ∀ a, outRoots' a ⊆ outRoots a)
    (hleQ : ∀ a ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ → (Q' a).σ ℓ ≤ (Q a).σ ℓ ∧ (Q' a).δ ℓ ≤ (Q a).δ ℓ) :
    SoundCert H inRoots outRoots P Q p → SoundCert H inRoots outRoots' P Q' p
  | .ret a hroots hfrozen hle =>
      .ret a ((hroots' a).trans hroots) hfrozen fun ℓ hnd hcl =>
        ⟨(hleQ a ℓ hnd hcl).1.trans (hle ℓ hnd hcl).1,
         (hleQ a ℓ hnd hcl).2.trans (hle ℓ hnd hcl).2⟩
  | .round ε hε digests PM δ_msg hδ_nn hδ_sum hδ_fr hfrozen hdrift hcont =>
      .round ε hε digests PM δ_msg hδ_nn hδ_sum hδ_fr hfrozen hdrift
        (fun m c => conseqPost hroots' hleQ (hcont m c))
  | .check PM hfrozen hbackward hle hcont =>
      .check PM hfrozen hbackward hle (conseqPost hroots' hleQ hcont)

/-- Combined Hoare rule of consequence (`P' ≤ P` and `Q' ≤ Q`). -/
def conseq {α : Type} {inRoots : Finset Digest}
    {outRoots outRoots' : α → Finset Digest}
    {P P' : Pot Base} {Q Q' : α → Pot Base} {p : Interact Base α}
    (hfrozen : P.Frozen H inRoots)
    (hleP : ∀ ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ → P'.σ ℓ ≤ P.σ ℓ ∧ P'.δ ℓ ≤ P.δ ℓ)
    (hroots' : ∀ a, outRoots' a ⊆ outRoots a)
    (hleQ : ∀ a ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ → (Q' a).σ ℓ ≤ (Q a).σ ℓ ∧ (Q' a).δ ℓ ≤ (Q a).δ ℓ)
    (c : SoundCert H inRoots outRoots P' Q p) :
    SoundCert H inRoots outRoots' P Q' p :=
  conseqPre hfrozen hleP (conseqPost hroots' hleQ c)

/-- **Higher-Order Monadic Composition (`SoundCert.bind`):**
composes a certificate for `m : Interact Base α` with a family of certificates for
`f : α → Interact Base β` along `m >>= f`! -/
def bind {α β : Type} {inRoots : Finset Digest}
    {midRoots : α → Finset Digest} {outRoots : β → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {R : β → Pot Base}
    {m : Interact Base α} {f : α → Interact Base β}
    (cm : SoundCert H inRoots midRoots P Q m)
    (cf : ∀ a, SoundCert H (midRoots a) outRoots (Q a) R (f a)) :
    SoundCert H inRoots outRoots P R (m >>= f) :=
  match cm with
  | .ret a hroots hfrozen hle =>
      conseqPre hfrozen hle (monoIn hroots (cf a))
  | .round ε hε digests PM δ_msg hδ_nn hδ_sum hδ_fr hfrozen hdrift hcont =>
      .round ε hε digests PM δ_msg hδ_nn hδ_sum hδ_fr hfrozen hdrift
        (fun msg c => bind (hcont msg c) cf)
  | .check PM hfrozen hbackward hle hcont =>
      .check PM hfrozen hbackward hle (bind hcont cf)

/-- Compositional soundness for `Interact.loop n step s₀`. -/
def loop {S : Type} :
    (n : ℕ) →
    {roots : Fin (n + 1) → S → Finset Digest} →
    {P : Fin (n + 1) → S → Pot Base} →
    {step : Fin n → S → Interact Base S} →
    (hlast : ∀ s, (P (Fin.last n) s).Frozen H (roots (Fin.last n) s)) →
    (hstep : ∀ (i : Fin n) (s : S),
      SoundCert H (roots i.castSucc s) (roots i.succ) (P i.castSucc s) (P i.succ) (step i s)) →
    (s₀ : S) →
    SoundCert H (roots 0 s₀) (roots (Fin.last n)) (P 0 s₀) (P (Fin.last n))
      (Interact.loop n step s₀)
  | 0, _, _, _, hlast, _, s₀ =>
      .ret s₀ Subset.rfl (hlast s₀) fun _ _ _ => ⟨le_rfl, le_rfl⟩
  | n + 1, roots, P, step, hlast, hstep, s₀ =>
      bind (hstep 0 s₀) fun s₁ =>
        loop n (roots := fun i => roots i.succ) (P := fun i => P i.succ)
          (step := fun i => step i.succ)
          (fun s => hlast s)
          (fun i s => hstep i.succ s) s₁

/-- Compositional soundness for dependently-indexed `Interact.dloop step n x`. -/
def dloop {X : ℕ → Type}
    (roots : (k : ℕ) → X k → Finset Digest)
    (P : (k : ℕ) → X k → Pot Base)
    (step : (k : ℕ) → X (k + 1) → Interact Base (X k))
    (h0 : ∀ x : X 0, (P 0 x).Frozen H (roots 0 x))
    (hstep : ∀ (k : ℕ) (x : X (k + 1)),
      SoundCert H (roots (k + 1) x) (roots k) (P (k + 1) x) (P k) (step k x)) :
    (n : ℕ) → (x : X n) →
    SoundCert H (roots n x) (roots 0) (P n x) (P 0) (Interact.dloop step n x)
  | 0, x => .ret x Subset.rfl (h0 x) fun _ _ _ => ⟨le_rfl, le_rfl⟩
  | k + 1, x => bind (hstep k x) (dloop roots P step h0 hstep k)

/-- **Frozen-Validity Gating (`SoundCert.zeroWhen`):**
gates every potential in `c` to `0` whenever a `PropFrozen` validity predicate `V` holds!
Turns any subprotocol ending at `Pot.accept` into a cheat-score certificate ending at
`Pot.zeroWhen V Pot.accept` (`= 1` iff `¬ V ℓ`, `= 0` on valid trees). -/
def zeroWhen {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (V : Log Base → Prop) (hV : PropFrozen H inRoots V)
    (c : SoundCert H inRoots outRoots P Q p) :
    SoundCert H inRoots outRoots (Pot.zeroWhen V P) (fun a => Pot.zeroWhen V (Q a)) p :=
  match p, c with
  | .ret a, .ret _ hroots hfrozen hle =>
      .ret a hroots (Pot.zeroWhen_frozen hV hfrozen) fun ℓ hnd hcl => by
        dsimp [Pot.zeroWhen]
        by_cases hv : V ℓ
        · simp [hv]
        · simp [hv, (hle ℓ hnd hcl).1, (hle ℓ hnd hcl).2]
  | .round d _ _, .round ε hε digests PM δ_msg hδ_nn hδ_sum hδ_fr hfrozen hdrift hcont =>
      .round ε hε digests (fun m ch => Pot.zeroWhen V (PM m ch))
        (fun ℓ m => if V ℓ then 0 else δ_msg ℓ m)
        (fun _ m => by split_ifs; exact le_rfl; exact hδ_nn _ m)
        (fun ℓ S hnd hcl => by
          dsimp [Pot.zeroWhen]
          by_cases hv : V ℓ
          · simp [hv]
          · simp [hv, hδ_sum ℓ S hnd hcl])
        (fun m ℓ i x y hc => by
          have hiff := hV ℓ i x y (hc.mono Finset.subset_union_left)
          have hdf := hδ_fr m ℓ i x y hc
          by_cases hv : V ℓ <;> simp [hiff, hv, hdf])
        (Pot.zeroWhen_frozen hV hfrozen)
        (fun ℓ m hnd hcl => by
          dsimp [Pot.zeroWhen]
          by_cases hv : V ℓ
          · simp only [hv, ↓reduceIte, sub_self, max_self, add_zero, ite_self, Draw.mean_const]
            exact hε
          · simp only [hv, ↓reduceIte]
            exact hdrift ℓ m hnd hcl)
        (fun m ch => zeroWhen V (hV.mono Finset.subset_union_left) (hcont m ch))
  | .check _ _, .check PM hfrozen hbackward hle hcont =>
      .check (Pot.zeroWhen V PM) (Pot.zeroWhen_frozen hV hfrozen) hbackward
        (fun ℓ hnd hcl hex => by
          dsimp [Pot.zeroWhen]
          by_cases hv : V ℓ
          · simp [hv]
          · simp [hv, (hle ℓ hnd hcl hex).1, (hle ℓ hnd hcl hex).2])
        (zeroWhen V hV hcont)

/-- **Bad-Event Envelope Framing (`SoundCert.orBool`):**
transports any `SoundCert` under `Pot.orBool B` for a `PropFrozen` bad-event predicate `B`! -/
def orBool {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (B : Log Base → Prop) (hB : PropFrozen H inRoots B)
    (c : SoundCert H inRoots outRoots P Q p) :
    SoundCert H inRoots outRoots (Pot.orBool B P) (fun a => Pot.orBool B (Q a)) p :=
  match p, c with
  | .ret a, .ret _ hroots hfrozen hle =>
      .ret a hroots (Pot.orBool_frozen hB hfrozen) fun ℓ hnd hcl => by
        dsimp [Pot.orBool]
        by_cases hb : B ℓ
        · simp [hb]
        · simp [hb, (hle ℓ hnd hcl).1, (hle ℓ hnd hcl).2]
  | .round d _ _, .round ε hε digests PM δ_msg hδ_nn hδ_sum hδ_fr hfrozen hdrift hcont =>
      .round ε hε digests (fun m ch => Pot.orBool B (PM m ch))
        (fun ℓ m => if B ℓ then 0 else δ_msg ℓ m)
        (fun _ m => by split_ifs; exact le_rfl; exact hδ_nn _ m)
        (fun ℓ S hnd hcl => by
          dsimp [Pot.orBool]
          by_cases hb : B ℓ
          · simp [hb]
          · simp [hb, hδ_sum ℓ S hnd hcl])
        (fun m ℓ i x y hc => by
          have hiff := hB ℓ i x y (hc.mono Finset.subset_union_left)
          have hdf := hδ_fr m ℓ i x y hc
          by_cases hb : B ℓ <;> simp [hiff, hb, hdf])
        (Pot.orBool_frozen hB hfrozen)
        (fun ℓ m hnd hcl => by
          dsimp [Pot.orBool]
          by_cases hb : B ℓ
          · simp only [hb, ↓reduceIte, sub_self, max_self, add_zero, ite_self, Draw.mean_const]
            exact hε
          · simp only [hb, ↓reduceIte]
            exact hdrift ℓ m hnd hcl)
        (fun m ch => orBool B (hB.mono Finset.subset_union_left) (hcont m ch))
  | .check _ _, .check PM hfrozen hbackward hle hcont =>
      .check (Pot.orBool B PM) (Pot.orBool_frozen hB hfrozen) hbackward
        (fun ℓ hnd hcl hex => by
          dsimp [Pot.orBool]
          by_cases hb : B ℓ
          · simp [hb]
          · simp [hb, (hle ℓ hnd hcl hex).1, (hle ℓ hnd hcl hex).2])
        (orBool B hB hcont)

/-- **Unified Hoare Frame Rule (`SoundCert.frame`):**
simultaneously frames a `SoundCert` with a `PropFrozen` bad-event envelope `B` and a
`PropFrozen` valid-witness gate `V` (`Pot.frame B V = Pot.orBool B ∘ Pot.zeroWhen V`). -/
def frame {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (B V : Log Base → Prop)
    (hB : PropFrozen H inRoots B) (hV : PropFrozen H inRoots V)
    (c : SoundCert H inRoots outRoots P Q p) :
    SoundCert H inRoots outRoots (Pot.frame B V P) (fun a => Pot.frame B V (Q a)) p :=
  orBool B hB (zeroWhen V hV c)

/-- Lift an oracle-free `Pot Oracles.empty` to any `Base : Oracles`. -/
def liftEmptyPot (P : Pot Oracles.empty) : Pot Base where
  σ _ := P.σ []
  δ _ := P.δ []
  σ_nonneg _ := P.σ_nonneg []
  δ_nonneg _ := P.δ_nonneg []

private def emptyHom (Base : Oracles) : Oracles.Hom Oracles.empty Base :=
  ⟨PEmpty.elim, fun i => i.elim, fun i => i.elim⟩

private theorem runOnLog_liftEmpty {α : Type} (ℓ : Log Base) (v : VAlgo Oracles.empty α) :
    Log.runOnLog ℓ (VAlgo.lift (emptyHom Base) v) = Log.runOnLog [] v := by
  cases v with
  | pure _ => rfl
  | query i _ _ => exact i.elim

/-- **Oracle-Free Lifting (`SoundCert.ofEmpty`):**
lifts any pure algebraic certificate over `Oracles.empty` directly into `SoundCert H`
over **any** base oracle family `(Base, H)` with zero proof obligations! -/
def ofEmpty {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Oracles.empty} {Q : α → Pot Oracles.empty} {p : Interact Oracles.empty α} :
    SoundCert (DigestHash.empty Digest) inRoots outRoots P Q p →
    SoundCert H inRoots outRoots (liftEmptyPot P) (fun a => liftEmptyPot (Q a))
      (Interact.ofEmpty p)
  | .ret a hroots _ hle =>
      .ret a hroots (fun _ _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ _ =>
        hle [] Log.nodupKeys_nil trivial
  | .round ε hε digests PM δ_msg hδ_nn hδ_sum _ _ hdrift hcont =>
      .round ε hε digests (fun m c => liftEmptyPot (PM m c))
        (fun _ m => δ_msg [] m)
        (fun _ m => hδ_nn [] m)
        (fun _ S _ _ => hδ_sum [] S Log.nodupKeys_nil trivial)
        (fun _ _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
        (fun _ m _ _ => hdrift [] m Log.nodupKeys_nil trivial)
        (fun m c => ofEmpty (hcont m c))
  | .check PM _ _ hle hcont =>
      .check (liftEmptyPot PM) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
        (fun ℓ i x y _ _ h => by
          change Log.runOnLog (Log.snoc ℓ i x y) (VAlgo.lift (emptyHom Base) _) = some true at h
          change Log.runOnLog ℓ (VAlgo.lift (emptyHom Base) _) = some true
          rw [runOnLog_liftEmpty] at h ⊢
          exact h)
        (fun ℓ _ _ ⟨aux, h⟩ => by
          change Log.runOnLog ℓ (VAlgo.lift (emptyHom Base) _) = some true at h
          exact hle [] Log.nodupKeys_nil trivial ⟨aux, by rwa [runOnLog_liftEmpty] at h⟩)
        (ofEmpty hcont)

/-- 1-call `SoundCert` for an untracked `t`-position single-path Merkle opening of `root ∈ inRoots`! -/
def merklePathsOpen {Val : Type} (T : Merkle.TreeSpec H Val)
    {inRoots : Finset Digest} {root : Digest} (hroot : root ∈ inRoots)
    {d t : ℕ} (pos : Fin t → BitPath d) (expected : Fin t → Val)
    {P Q : Pot Base} (hfrozen : P.Frozen H inRoots) (hQ : Q.Frozen H inRoots)
    (hopen : ∀ ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ →
      (∀ r : Fin t, Merkle.extractNode T ℓ root (pos r) = some (expected r)) →
      Q.σ ℓ ≤ P.σ ℓ ∧ Q.δ ℓ ≤ P.δ ℓ) :
    SoundCert H inRoots (fun _ => inRoots) P (fun _ => Q)
      (Interact.untracked (Fin t → MerkleProof Digest d)
        (fun pfs => VAlgo.checkAll fun r => Merkle.verifyPath T root (pos r) (expected r) (pfs r))) :=
  .check Q hfrozen
    (fun ℓ i x y pfs hc hver => by
      rw [Log.runOnLog_checkAll_eq_true] at hver ⊢
      exact fun r => verifyPath_backward_avoiding T hroot hc (hver r))
    (fun ℓ hnd hcl ⟨pfs, hver⟩ => by
      rw [Log.runOnLog_checkAll_eq_true] at hver
      exact hopen ℓ hnd hcl fun r => Merkle.verifyPath_consistent T hcl (hver r))
    (.ret () Subset.rfl hQ fun _ _ _ => ⟨le_rfl, le_rfl⟩)

/-- 1-call `SoundCert` for an untracked deduplicated `Merkle.verifyMultiproof` opening of `root ∈ inRoots`! -/
def merkleMultiproofOpen {Val : Type} (T : Merkle.TreeSpec H Val)
    {inRoots : Finset Digest} {root : Digest} (hroot : root ∈ inRoots)
    (d : ℕ) (entries : List (ℕ × Val))
    {P Q : Pot Base} (hfrozen : P.Frozen H inRoots) (hQ : Q.Frozen H inRoots)
    (hopen : ∀ ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ →
      (∀ idx v, (idx, v) ∈ entries →
        idx < 2 ^ d ∧ Merkle.extractNode T ℓ root (BitPath.ofNat d idx) = some v) →
      Q.σ ℓ ≤ P.σ ℓ ∧ Q.δ ℓ ≤ P.δ ℓ) :
    SoundCert H inRoots (fun _ => inRoots) P (fun _ => Q)
      (Interact.untracked (List Digest)
        (fun sibs => Merkle.verifyMultiproof T d root entries sibs)) :=
  .check Q hfrozen
    (fun _ _ _ _ _ hc hver => verifyMultiproof_backward_avoiding T hroot hc hver)
    (fun ℓ hnd hcl ⟨_, hver⟩ =>
      hopen ℓ hnd hcl (Merkle.verifyMultiproof_consistent T hcl hver))
    (.ret () Subset.rfl hQ fun _ _ _ => ⟨le_rfl, le_rfl⟩)

end SoundCert

/-! ## 5. Typeclass-Driven Freezing Automation (`MemRoots`, `IsValFrozen`, `IsPropFrozen`, `IsPotFrozen`) -/

/-- Structural Finset root-membership synthesis for committed Merkle digests. -/
class MemRoots {Digest : Type} (root : Digest) (roots : Finset Digest) : Prop where
  mem : root ∈ roots

instance instMemRootsSingleton {Digest : Type} (root : Digest) :
    MemRoots root ({root} : Finset Digest) where
  mem := Finset.mem_singleton_self root

instance instMemRootsInsertHere {Digest : Type} [DecidableEq Digest]
    (root : Digest) (s : Finset Digest) :
    MemRoots root (insert root s) where
  mem := Finset.mem_insert_self root s

instance instMemRootsInsertThere {Digest : Type} [DecidableEq Digest]
    (root d : Digest) (s : Finset Digest) [h : MemRoots root s] :
    MemRoots root (insert d s) where
  mem := Finset.mem_insert_of_mem h.mem

instance instMemRootsUnionLeft {Digest : Type} [DecidableEq Digest]
    (root : Digest) (r₁ r₂ : Finset Digest) [h : MemRoots root r₁] :
    MemRoots root (r₁ ∪ r₂) where
  mem := Finset.mem_union_left r₂ h.mem

instance instMemRootsUnionRight {Digest : Type} [DecidableEq Digest]
    (root : Digest) (r₁ r₂ : Finset Digest) [h : MemRoots root r₂] :
    MemRoots root (r₁ ∪ r₂) where
  mem := Finset.mem_union_right r₁ h.mem

/-- Typeclass witnessing that `f : Log Base → α` is invariant across all `CleanStepAvoiding H roots` steps. -/
class IsValFrozen {Base : Oracles} {Digest α : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest) (f : Log Base → α) : Prop where
  val_frozen : ∀ ℓ i k y, CleanStepAvoiding H roots ℓ i k y → f (Log.snoc ℓ i k y) = f ℓ

instance instIsValFrozenConst {Base : Oracles} {Digest α : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest) (c : α) :
    IsValFrozen H roots (fun _ => c) where
  val_frozen _ _ _ _ _ := rfl

instance instIsValFrozenMap {Base : Oracles} {Digest α β : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (g : α → β) (f : Log Base → α) [hf : IsValFrozen H roots f] :
    IsValFrozen H roots (fun ℓ => g (f ℓ)) where
  val_frozen ℓ i k y hc := congrArg g (hf.val_frozen ℓ i k y hc)

instance instIsValFrozenMap2 {Base : Oracles} {Digest α β γ : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (g : α → β → γ) (f₁ : Log Base → α) (f₂ : Log Base → β)
    [hf₁ : IsValFrozen H roots f₁] [hf₂ : IsValFrozen H roots f₂] :
    IsValFrozen H roots (fun ℓ => g (f₁ ℓ) (f₂ ℓ)) where
  val_frozen ℓ i k y hc :=
    congrArg₂ g (hf₁.val_frozen ℓ i k y hc) (hf₂.val_frozen ℓ i k y hc)

instance instIsValFrozenExtractNode {Base : Oracles} {Digest Val : Type}
    {H : DigestHash Base Digest} (T : Merkle.TreeSpec H Val)
    (roots : Finset Digest) (root : Digest) [hr : MemRoots root roots] (d : ℕ) :
    IsValFrozen H roots (fun ℓ => (Merkle.extractNode T ℓ root : BitPath d → Option Val)) where
  val_frozen _ _ _ _ hc := extractNode_frozen_avoiding T hr.mem hc

/-- Typeclass witnessing `PropFrozen H roots V`. -/
class IsPropFrozen {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest) (V : Log Base → Prop) : Prop where
  prop_frozen : PropFrozen H roots V

instance instIsPropFrozenConst {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest) (P : Prop) :
    IsPropFrozen H roots (fun _ => P) where
  prop_frozen := propFrozen_const H roots P

instance instIsPropFrozenOfVal {Base : Oracles} {Digest α : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (P : α → Prop) (f : Log Base → α) [hf : IsValFrozen H roots f] :
    IsPropFrozen H roots (fun ℓ => P (f ℓ)) where
  prop_frozen ℓ i k y hc := iff_of_eq (congrArg P (hf.val_frozen ℓ i k y hc))

instance instIsPropFrozenNot {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (V : Log Base → Prop) [hV : IsPropFrozen H roots V] :
    IsPropFrozen H roots (fun ℓ => ¬ V ℓ) where
  prop_frozen ℓ i k y hc := not_congr (hV.prop_frozen ℓ i k y hc)

instance instIsPropFrozenAnd {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (V₁ V₂ : Log Base → Prop) [h₁ : IsPropFrozen H roots V₁] [h₂ : IsPropFrozen H roots V₂] :
    IsPropFrozen H roots (fun ℓ => V₁ ℓ ∧ V₂ ℓ) where
  prop_frozen ℓ i k y hc := and_congr (h₁.prop_frozen ℓ i k y hc) (h₂.prop_frozen ℓ i k y hc)

instance instIsPropFrozenOr {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (V₁ V₂ : Log Base → Prop) [h₁ : IsPropFrozen H roots V₁] [h₂ : IsPropFrozen H roots V₂] :
    IsPropFrozen H roots (fun ℓ => V₁ ℓ ∨ V₂ ℓ) where
  prop_frozen ℓ i k y hc := or_congr (h₁.prop_frozen ℓ i k y hc) (h₂.prop_frozen ℓ i k y hc)

/-- Typeclass witnessing `P.Frozen H roots`. -/
class IsPotFrozen {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest) (P : Pot Base) : Prop where
  pot_frozen : P.Frozen H roots

instance instIsPotFrozenZero {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest) :
    IsPotFrozen H roots (Pot.zero : Pot Base) where
  pot_frozen := Pot.zero_frozen H roots

instance instIsPotFrozenAccept {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest) :
    IsPotFrozen H roots (Pot.accept : Pot Base) where
  pot_frozen := Pot.accept_frozen H roots

instance instIsPotFrozenPure {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (σ δ : ℝ) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) :
    IsPotFrozen H roots (Pot.pure σ δ hσ hδ : Pot Base) where
  pot_frozen := Pot.pure_frozen H roots σ δ hσ hδ

instance instIsPotFrozenBool {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (V : Log Base → Prop) [hV : IsPropFrozen H roots V] :
    IsPotFrozen H roots (Pot.bool V) where
  pot_frozen := Pot.bool_frozen hV.prop_frozen

instance instIsPotFrozenZeroWhen {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (V : Log Base → Prop) (P : Pot Base)
    [hV : IsPropFrozen H roots V] [hP : IsPotFrozen H roots P] :
    IsPotFrozen H roots (Pot.zeroWhen V P) where
  pot_frozen := Pot.zeroWhen_frozen hV.prop_frozen hP.pot_frozen

instance instIsPotFrozenOrBool {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (B : Log Base → Prop) (P : Pot Base)
    [hB : IsPropFrozen H roots B] [hP : IsPotFrozen H roots P] :
    IsPotFrozen H roots (Pot.orBool B P) where
  pot_frozen := Pot.orBool_frozen hB.prop_frozen hP.pot_frozen

instance instIsPotFrozenFrame {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (B V : Log Base → Prop) (P : Pot Base)
    [hB : IsPropFrozen H roots B] [hV : IsPropFrozen H roots V] [hP : IsPotFrozen H roots P] :
    IsPotFrozen H roots (Pot.frame B V P) where
  pot_frozen := Pot.frame_frozen hB.prop_frozen hV.prop_frozen hP.pot_frozen

instance instIsPotFrozenLiftEmpty {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest) (P : Pot Oracles.empty) :
    IsPotFrozen H roots (SoundCert.liftEmptyPot (Base := Base) P) where
  pot_frozen _ _ _ _ _ := ⟨rfl, rfl⟩

instance instIsPotFrozenEmpty {Digest : Type}
    (roots : Finset Digest) (P : Pot Oracles.empty) :
    IsPotFrozen (DigestHash.empty Digest) roots P where
  pot_frozen := Pot.empty_frozen roots P

instance instIsPotFrozenOfScoreVal {Base : Oracles} {Digest α : Type}
    (H : DigestHash Base Digest) (roots : Finset Digest)
    (f : Log Base → α) [hf : IsValFrozen H roots f]
    (σf δf : α → ℝ) (hσ : ∀ l, 0 ≤ σf (f l)) (hδ : ∀ l, 0 ≤ δf (f l)) :
    IsPotFrozen H roots (Pot.ofScore (fun ℓ => σf (f ℓ)) (fun ℓ => δf (f ℓ)) hσ hδ) where
  pot_frozen ℓ i k y hc :=
    ⟨congrArg σf (hf.val_frozen ℓ i k y hc), congrArg δf (hf.val_frozen ℓ i k y hc)⟩

namespace SoundCert

variable {Base : Oracles} {Digest : Type} {H : DigestHash Base Digest}

/-- Typeclass-automated `.ret` constructor synthesizing `P.Frozen H inRoots` automatically. -/
def retAuto {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} (a : α) [hf : IsPotFrozen H inRoots P]
    (hroots : outRoots a ⊆ inRoots)
    (hle : ∀ ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ →
      (Q a).σ ℓ ≤ P.σ ℓ ∧ (Q a).δ ℓ ≤ P.δ ℓ) :
    SoundCert H inRoots outRoots P Q (.ret a) :=
  .ret a hroots hf.pot_frozen hle

/-- Typeclass-automated `simpleRound` synthesizing `P.Frozen H inRoots` automatically. -/
def simpleRoundAuto {Msg Chal α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} [hf : IsPotFrozen H inRoots P]
    {d : Draw Chal} {accept : Chal → Bool} {k : Msg → Chal → Interact Base α}
    (ε : ℝ) (hε : 0 ≤ ε)
    (digests : Msg → Finset Digest)
    (PM : Msg → Chal → Pot Base)
    (hdrift : ∀ ℓ m, Log.NodupKeys ℓ → Merkle.Clean H ℓ →
      d.mean (fun c =>
        if accept c then max ((PM m c).σ ℓ - P.σ ℓ) 0 + (PM m c).δ ℓ else 0) ≤ ε)
    (hcont : ∀ m c, SoundCert H (inRoots ∪ digests m) outRoots (PM m c) Q (k m c)) :
    SoundCert H inRoots outRoots P Q (.round d accept k) :=
  simpleRound ε hε digests PM hf.pot_frozen hdrift hcont

/-- Typeclass-automated `conseqPre` synthesizing `P.Frozen H inRoots` automatically. -/
def conseqPreAuto {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P P' : Pot Base} {Q : α → Pot Base} {p : Interact Base α} [hf : IsPotFrozen H inRoots P]
    (hleP : ∀ ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ → P'.σ ℓ ≤ P.σ ℓ ∧ P'.δ ℓ ≤ P.δ ℓ)
    (c : SoundCert H inRoots outRoots P' Q p) : SoundCert H inRoots outRoots P Q p :=
  conseqPre hf.pot_frozen hleP c

/-- Typeclass-automated `zeroWhen` synthesizing `PropFrozen H inRoots V` automatically. -/
def zeroWhenAuto {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (V : Log Base → Prop) [hV : IsPropFrozen H inRoots V]
    (c : SoundCert H inRoots outRoots P Q p) :
    SoundCert H inRoots outRoots (Pot.zeroWhen V P) (fun a => Pot.zeroWhen V (Q a)) p :=
  zeroWhen V hV.prop_frozen c

/-- Typeclass-automated `orBool` synthesizing `PropFrozen H inRoots B` automatically. -/
def orBoolAuto {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (B : Log Base → Prop) [hB : IsPropFrozen H inRoots B]
    (c : SoundCert H inRoots outRoots P Q p) :
    SoundCert H inRoots outRoots (Pot.orBool B P) (fun a => Pot.orBool B (Q a)) p :=
  orBool B hB.prop_frozen c

/-- Typeclass-automated `frame` synthesizing both `PropFrozen` obligations automatically. -/
def frameAuto {α : Type} {inRoots : Finset Digest} {outRoots : α → Finset Digest}
    {P : Pot Base} {Q : α → Pot Base} {p : Interact Base α}
    (B V : Log Base → Prop) [hB : IsPropFrozen H inRoots B] [hV : IsPropFrozen H inRoots V]
    (c : SoundCert H inRoots outRoots P Q p) :
    SoundCert H inRoots outRoots (Pot.frame B V P) (fun a => Pot.frame B V (Q a)) p :=
  frame B V hB.prop_frozen hV.prop_frozen c

/-- Typeclass-automated `merklePathsOpen` synthesizing root-membership & freezing automatically. -/
def merklePathsOpenAuto {Val : Type} (T : Merkle.TreeSpec H Val)
    {inRoots : Finset Digest} (root : Digest) [hr : MemRoots root inRoots]
    {d t : ℕ} (pos : Fin t → BitPath d) (expected : Fin t → Val)
    {P Q : Pot Base} [hP : IsPotFrozen H inRoots P] [hQ : IsPotFrozen H inRoots Q]
    (hopen : ∀ ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ →
      (∀ r : Fin t, Merkle.extractNode T ℓ root (pos r) = some (expected r)) →
      Q.σ ℓ ≤ P.σ ℓ ∧ Q.δ ℓ ≤ P.δ ℓ) :
    SoundCert H inRoots (fun _ => inRoots) P (fun _ => Q)
      (Interact.untracked (Fin t → MerkleProof Digest d)
        (fun pfs => VAlgo.checkAll fun r => Merkle.verifyPath T root (pos r) (expected r) (pfs r))) :=
  merklePathsOpen T hr.mem pos expected hP.pot_frozen hQ.pot_frozen hopen

/-- Typeclass-automated `merkleMultiproofOpen` synthesizing root-membership & freezing automatically. -/
def merkleMultiproofOpenAuto {Val : Type} (T : Merkle.TreeSpec H Val)
    {inRoots : Finset Digest} (root : Digest) [hr : MemRoots root inRoots]
    (d : ℕ) (entries : List (ℕ × Val))
    {P Q : Pot Base} [hP : IsPotFrozen H inRoots P] [hQ : IsPotFrozen H inRoots Q]
    (hopen : ∀ ℓ, Log.NodupKeys ℓ → Merkle.Clean H ℓ →
      (∀ idx v, (idx, v) ∈ entries →
        idx < 2 ^ d ∧ Merkle.extractNode T ℓ root (BitPath.ofNat d idx) = some v) →
      Q.σ ℓ ≤ P.σ ℓ ∧ Q.δ ℓ ≤ P.δ ℓ) :
    SoundCert H inRoots (fun _ => inRoots) P (fun _ => Q)
      (Interact.untracked (List Digest)
        (fun sibs => Merkle.verifyMultiproof T d root entries sibs)) :=
  merkleMultiproofOpen T hr.mem d entries hP.pot_frozen hQ.pot_frozen hopen

end SoundCert
end
end Drift.Core
