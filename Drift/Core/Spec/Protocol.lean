import Drift.Core.Spec.ROM

/-!
# Trusted Non-Interactive ROM Protocol Security Specification (`Drift.Core.Spec.Protocol`)

Minimal human-auditable security definitions for non-interactive Random Oracle Model (ROM)
proof systems, parameterized directly by a deterministic ROM verifier
`verify : X → Proof → VAlgo O Bool` (with zero intermediate reduction/martingale scaffolding):

- `completenessGame`, `DistCompleteFrom`, `DistComplete`, `Complete`: honest prover completeness when
  `prove x w` is followed by `verify x π` in the shared ROM.
- `verifyGame`, `adaptiveVerifyGame`: ROM soundness experiments where the adversary outputs
  `π` (or `(x, π)` adaptively) and the verifier executes `verify x π` on the same random oracle.
- `KnowledgeSound`, `AdaptiveKnowledgeSound`: straight-line ROM knowledge soundness with
  deterministic witness extractor `extract : (x : X) → Proof → Log O → Option (W x)`.
- `Sound`, `AdaptiveSound`: ROM language soundness corollaries.
-/

namespace Drift.Core
open scoped BigOperators Classical

noncomputable section

/-! ## 1. Honest Prover Completeness -/

/-- Execute `prove x w` followed by the deterministic verifier `verify x π` in the shared ROM. -/
def completenessGame {O : Oracles} {X : Type} {W : X → Type} {Proof : Type}
    (verify : X → Proof → VAlgo O Bool)
    (prove : (x : X) → W x → PAlgo O Proof)
    (x : X) (w : W x) : PAlgo O Bool := do
  let π ← prove x w
  (verify x π : PAlgo O Bool)

/-- Composable distributional completeness from any duplicate-free starting log `ℓ₀`,
accounting for prior-query collision budget `totalWork εPre ℓ₀` (mirroring `ZeroKnowledgeFrom`). -/
def DistCompleteFrom {O : Oracles} {X : Type} {W : X → Type} {Proof : Type}
    (Rel : (x : X) → W x → Prop)
    (verify : X → Proof → VAlgo O Bool)
    (prove : (x : X) → W x → PAlgo O Proof)
    (κ : ℝ) (εPre : O.Idx → ℝ) : Prop :=
  ∀ (x : X) (w : W x), Rel x w →
    ∀ (ℓ₀ : Log O), Log.NodupKeys ℓ₀ →
      1 - (κ + totalWork εPre ℓ₀) ≤
        evalProb (completenessGame verify prove x w) ℓ₀ (fun _ ok => ok = true)

/-- Distributional ROM completeness starting from `[]` with completeness error at most `κ`. -/
def DistComplete {O : Oracles} {X : Type} {W : X → Type} {Proof : Type}
    (Rel : (x : X) → W x → Prop)
    (verify : X → Proof → VAlgo O Bool)
    (prove : (x : X) → W x → PAlgo O Proof)
    (κ : ℝ) : Prop :=
  ∀ (x : X) (w : W x), Rel x w →
    1 - κ ≤ evalProb (completenessGame verify prove x w) [] (fun _ ok => ok = true)

theorem DistCompleteFrom.toDistComplete {O : Oracles} {X : Type} {W : X → Type} {Proof : Type}
    {Rel : (x : X) → W x → Prop}
    {verify : X → Proof → VAlgo O Bool}
    {prove : (x : X) → W x → PAlgo O Proof}
    {κ : ℝ} {εPre : O.Idx → ℝ}
    (h : DistCompleteFrom Rel verify prove κ εPre) :
    DistComplete Rel verify prove κ := by
  intro x w hRel
  have h0 := h x w hRel [] List.nodup_nil
  simpa [totalWork] using h0

/-- Perfect completeness (`κ = 0`). -/
def Complete {O : Oracles} {X : Type} {W : X → Type} {Proof : Type}
    (Rel : (x : X) → W x → Prop)
    (verify : X → Proof → VAlgo O Bool)
    (prove : (x : X) → W x → PAlgo O Proof) : Prop :=
  DistComplete Rel verify prove 0

/-! ## 2. Straight-Line ROM Knowledge Soundness & Language Soundness -/

/-- Fixed-statement ROM soundness experiment: `adv` interacts with `O` to produce `π`, and
the verifier then runs `verify x π` against the same random oracle `O`. -/
def verifyGame {O : Oracles} {X Proof : Type}
    (verify : X → Proof → VAlgo O Bool)
    (x : X) (adv : PAlgo O Proof) : PAlgo O (Proof × Bool) := do
  let π ← adv
  let ok ← (verify x π : PAlgo O Bool)
  pure (π, ok)

/-- Adaptive-statement ROM soundness experiment: `adv` interacts with `O` to produce `(x, π)`,
and the verifier then runs `verify x π` against the same random oracle `O`. -/
def adaptiveVerifyGame {O : Oracles} {X Proof : Type}
    (verify : X → Proof → VAlgo O Bool)
    (adv : PAlgo O (X × Proof)) : PAlgo O (X × Proof × Bool) := do
  let (x, π) ← adv
  let ok ← (verify x π : PAlgo O Bool)
  pure (x, π, ok)

/-- Straight-line ROM knowledge soundness for every fixed statement `x : X`. -/
def KnowledgeSound {O : Oracles} {X : Type} {W : X → Type} {Proof : Type}
    (Rel : (x : X) → W x → Prop)
    (verify : X → Proof → VAlgo O Bool)
    (extract : (x : X) → Proof → Log O → Option (W x))
    (ε : Log O → ℝ) : Prop :=
  ∀ (x : X) (adv : PAlgo O Proof),
    evalProb (verifyGame verify x adv) [] (fun ℓ' res =>
      res.2 = true ∧ ¬ ∃ w, extract x res.1 ℓ' = some w ∧ Rel x w) ≤
    evalMean (verifyGame verify x adv) [] (fun ℓ' _ => ε ℓ')

/-- Adaptive straight-line ROM knowledge soundness (adversary chooses `(x, π)` adaptively). -/
def AdaptiveKnowledgeSound {O : Oracles} {X : Type} {W : X → Type} {Proof : Type}
    (Rel : (x : X) → W x → Prop)
    (verify : X → Proof → VAlgo O Bool)
    (extract : (x : X) → Proof → Log O → Option (W x))
    (ε : Log O → ℝ) : Prop :=
  ∀ (adv : PAlgo O (X × Proof)),
    evalProb (adaptiveVerifyGame verify adv) [] (fun ℓ' res =>
      res.2.2 = true ∧ ¬ ∃ w, extract res.1 res.2.1 ℓ' = some w ∧ Rel res.1 w) ≤
    evalMean (adaptiveVerifyGame verify adv) [] (fun ℓ' _ => ε ℓ')

/-- Fixed-statement ROM language soundness (`x ∉ Lang` yet `verify x π` accepts). -/
def Sound {O : Oracles} {X Proof : Type}
    (Lang : X → Prop)
    (verify : X → Proof → VAlgo O Bool)
    (ε : Log O → ℝ) : Prop :=
  ∀ (x : X), ¬ Lang x → ∀ (adv : PAlgo O Proof),
    evalProb (verifyGame verify x adv) [] (fun _ res => res.2 = true) ≤
    evalMean (verifyGame verify x adv) [] (fun ℓ' _ => ε ℓ')

/-- Adaptive-statement ROM language soundness (`adv` outputs `(x, π)` with `x ∉ Lang` that accepts). -/
def AdaptiveSound {O : Oracles} {X Proof : Type}
    (Lang : X → Prop)
    (verify : X → Proof → VAlgo O Bool)
    (ε : Log O → ℝ) : Prop :=
  ∀ (adv : PAlgo O (X × Proof)),
    evalProb (adaptiveVerifyGame verify adv) [] (fun _ res =>
      res.2.2 = true ∧ ¬ Lang res.1) ≤
    evalMean (adaptiveVerifyGame verify adv) [] (fun ℓ' _ => ε ℓ')

private theorem evalMean_map_pure {O : Oracles} {α β : Type}
    (p : PAlgo O α) (g : α → β) (ℓ : Log O) (f : Log O → β → ℝ) :
    evalMean (p >>= fun a => pure (g a)) ℓ f = evalMean p ℓ (fun ℓ' a => f ℓ' (g a)) := by
  induction p generalizing ℓ with
  | pure a => rfl
  | query i x k ih =>
      simp only [Bind.bind, PAlgo.bind, evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none =>
          exact Finset.sum_congr rfl fun y _ => congrArg _ (ih y (Log.snoc ℓ i x y))
  | sample d k ih =>
      simp only [Bind.bind, PAlgo.bind, evalMean]
      exact Finset.sum_congr rfl fun b _ => congrArg _ (ih b ℓ)

private theorem adaptiveVerifyGame_fixed {O : Oracles} {X Proof : Type}
    (verify : X → Proof → VAlgo O Bool) (x : X) (adv : PAlgo O Proof)
    (ℓ : Log O) (f : Log O → X × Proof × Bool → ℝ) :
    evalMean (adaptiveVerifyGame verify (adv >>= fun π => pure (x, π))) ℓ f =
      evalMean (verifyGame verify x adv) ℓ (fun ℓ' res => f ℓ' (x, res.1, res.2)) := by
  have hbind : adaptiveVerifyGame verify (adv >>= fun π => pure (x, π)) =
      (verifyGame verify x adv >>= fun res => pure (x, res.1, res.2)) := by
    unfold adaptiveVerifyGame verifyGame
    induction adv with
    | pure π =>
        simp only [Bind.bind, PAlgo.bind, Pure.pure]
        induction (verify x π : PAlgo O Bool) with
        | pure ok => rfl
        | query i k cont ihv => exact congrArg (PAlgo.query i k) (funext ihv)
        | sample d cont ihv => exact congrArg (PAlgo.sample d) (funext ihv)
    | query i k cont ih => exact congrArg (PAlgo.query i k) (funext ih)
    | sample d cont ih => exact congrArg (PAlgo.sample d) (funext ih)
  rw [hbind, evalMean_map_pure]

/-- `AdaptiveKnowledgeSound` immediately implies fixed-statement `KnowledgeSound`. -/
theorem AdaptiveKnowledgeSound.toKnowledgeSound {O : Oracles} {X : Type} {W : X → Type}
    {Proof : Type} {Rel : (x : X) → W x → Prop} {verify : X → Proof → VAlgo O Bool}
    {extract : (x : X) → Proof → Log O → Option (W x)} {ε : Log O → ℝ}
    (h : AdaptiveKnowledgeSound Rel verify extract ε) :
    KnowledgeSound Rel verify extract ε := by
  intro x adv
  have hadv := h (adv >>= fun π => pure (x, π))
  unfold evalProb at hadv ⊢
  rwa [adaptiveVerifyGame_fixed, adaptiveVerifyGame_fixed] at hadv

private theorem evalMean_mono_nonneg {O : Oracles} {α : Type}
    (p : PAlgo O α) (ℓ : Log O) {f g : Log O → α → ℝ}
    (hle : ∀ ℓ' a, f ℓ' a ≤ g ℓ' a) :
    evalMean p ℓ f ≤ evalMean p ℓ g := by
  induction p generalizing ℓ with
  | pure a => exact hle ℓ a
  | query i x k ih =>
      simp only [evalMean]
      cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none =>
          exact Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (ih y (Log.snoc ℓ i x y)) ((O.dist i x).nonneg y hy)
  | sample d k ih =>
      simp only [evalMean]
      exact Finset.sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_left (ih b ℓ) (d.nonneg b hb)

/-- `AdaptiveKnowledgeSound` immediately implies `AdaptiveSound` for `Lang x := ∃ w, Rel x w`. -/
theorem AdaptiveKnowledgeSound.toAdaptiveSound {O : Oracles} {X : Type} {W : X → Type}
    {Proof : Type} {Rel : (x : X) → W x → Prop} {verify : X → Proof → VAlgo O Bool}
    {extract : (x : X) → Proof → Log O → Option (W x)} {ε : Log O → ℝ}
    (h : AdaptiveKnowledgeSound Rel verify extract ε) :
    AdaptiveSound (fun x => ∃ w, Rel x w) verify ε := by
  intro adv
  refine le_trans ?_ (h adv)
  exact evalMean_mono_nonneg _ [] fun ℓ' res => by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 ⟨h1.1, fun ⟨w, _, hr⟩ => h1.2 ⟨w, hr⟩⟩)
    · exact zero_le_one
    · exact le_rfl

/-- `KnowledgeSound` immediately implies `Sound` for `Lang x := ∃ w, Rel x w`. -/
theorem KnowledgeSound.toSound {O : Oracles} {X : Type} {W : X → Type}
    {Proof : Type} {Rel : (x : X) → W x → Prop} {verify : X → Proof → VAlgo O Bool}
    {extract : (x : X) → Proof → Log O → Option (W x)} {ε : Log O → ℝ}
    (h : KnowledgeSound Rel verify extract ε) :
    Sound (fun x => ∃ w, Rel x w) verify ε := by
  intro x hnot adv
  refine le_trans ?_ (h x adv)
  exact evalMean_mono_nonneg _ [] fun ℓ' res => by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 ⟨h1, fun ⟨w, _, hr⟩ => hnot ⟨w, hr⟩⟩)
    · exact zero_le_one
    · exact le_rfl

end
end Drift.Core
