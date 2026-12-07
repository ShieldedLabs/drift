import Drift.Core.Spec.ROM

/-!
# Trusted ROM Signature & OWF Specification (`Drift.Core.Spec.Signature`)

Minimal human-auditable security definitions for digital signatures and one-way preimage functions
in the Random Oracle Model (ROM), parameterized directly over `Drift.Core.Spec.ROM` (with zero
simulator, sponge, or martingale scaffolding inside the trusted specification):

- `owfGame`: preimage-inversion experiment for `F : SK → PK` on `sk ~ skDist`.
- `CmaAdv O Msg Proof α`: adaptive chosen-message adversary interleaving random-oracle queries,
  internal randomness, and adaptive signing queries `.sign m`, interpreted via `CmaAdv.runReal`.
- `sigCompletenessGame`, `SigDistComplete`, `SigComplete`: honest signature completeness.
- `eufCmaGame`: Existential Unforgeability under Adaptive Chosen-Message Attack (`EUF-CMA`).
-/

namespace Drift.Core
open scoped BigOperators Classical

/-! ## 1. One-Way Preimage Hardness (`owfGame`) -/

/-- Preimage-inversion experiment for `F : SK → PK` under secret-key distribution `skDist`:
sample `sk ~ skDist`, pass `pk := F sk` to `inv`, and accept iff `F sk' = pk`
(any valid preimage `sk'` of `pk` wins, whether or not `sk' = sk`). -/
def owfGame {O : Oracles} {SK PK : Type} [DecidableEq PK]
    (skDist : Draw SK) (F : SK → PK) (inv : PK → PAlgo O SK) : PAlgo O Bool := do
  let sk ← PAlgo.draw skDist
  let pk := F sk
  let sk' ← inv pk
  pure (decide (F sk' = pk))

/-! ## 2. Adaptive Chosen-Message Adversaries (`CmaAdv`) -/

/-- An adaptive chosen-message adversary over random oracle family `O` with access to a signing
oracle accepting messages `Msg` and returning signatures `Proof`. -/
inductive CmaAdv (O : Oracles) (Msg Proof : Type) : Type → Type 1 where
  | pure : {α : Type} → α → CmaAdv O Msg Proof α
  | query : {α : Type} → (i : O.Idx) → (x : O.In i) →
      (O.Out i → CmaAdv O Msg Proof α) → CmaAdv O Msg Proof α
  | sample : {α β : Type} → Draw β → (β → CmaAdv O Msg Proof α) → CmaAdv O Msg Proof α
  | sign : {α : Type} → Msg → (Proof → CmaAdv O Msg Proof α) → CmaAdv O Msg Proof α

namespace CmaAdv

variable {O : Oracles} {Msg Proof α β γ : Type}

def bind : CmaAdv O Msg Proof α → (α → CmaAdv O Msg Proof β) → CmaAdv O Msg Proof β
  | .pure a, f => f a
  | .query i x k, f => .query i x (fun y => bind (k y) f)
  | .sample d k, f => .sample d (fun b => bind (k b) f)
  | .sign m k, f => .sign m (fun σ => bind (k σ) f)

instance : Monad (CmaAdv O Msg Proof) where
  pure := CmaAdv.pure
  bind := CmaAdv.bind

instance : LawfulMonad (CmaAdv O Msg Proof) := LawfulMonad.mk'
  (id_map := by
    intro α c
    induction c with
    | pure _ => rfl
    | query i x _ ih => exact congrArg (CmaAdv.query i x) (funext ih)
    | sample d _ ih => exact congrArg (CmaAdv.sample d) (funext ih)
    | sign m _ ih => exact congrArg (CmaAdv.sign m) (funext ih))
  (pure_bind := by intros; rfl)
  (bind_assoc := by
    intro α β γ c f g
    induction c with
    | pure _ => rfl
    | query i x _ ih => exact congrArg (CmaAdv.query i x) (funext ih)
    | sample d _ ih => exact congrArg (CmaAdv.sample d) (funext ih)
    | sign m _ ih => exact congrArg (CmaAdv.sign m) (funext ih))

/-- Issue a random-oracle query `(i, x)`. -/
def call (i : O.Idx) (x : O.In i) : CmaAdv O Msg Proof (O.Out i) :=
  .query i x .pure

/-- Sample internal randomness from `d`. -/
def draw (d : Draw β) : CmaAdv O Msg Proof β :=
  .sample d .pure

/-- Query the signing oracle on message `m`. -/
def askSign (m : Msg) : CmaAdv O Msg Proof Proof :=
  .sign m .pure

/-- Lift a standalone `PAlgo O α` (making zero signing queries) into `CmaAdv`. -/
def ofPAlgo : PAlgo O α → CmaAdv O Msg Proof α
  | .pure a => .pure a
  | .query i x k => .query i x (fun y => ofPAlgo (k y))
  | .sample d k => .sample d (fun b => ofPAlgo (k b))

/-- Execute `c` against a concrete signing oracle `signOracle : Msg → PAlgo O Proof` in the
shared ROM `O`, returning `(queried, a)` where `queried : List Msg` records all signed messages. -/
def runReal (signOracle : Msg → PAlgo O Proof) :
    CmaAdv O Msg Proof α → PAlgo O (List Msg × α)
  | .pure a => Pure.pure ([], a)
  | .query i x k => .query i x (fun y => runReal signOracle (k y))
  | .sample d k => .sample d (fun b => runReal signOracle (k b))
  | .sign m k => do
      let σ ← signOracle m
      let (ms, a) ← runReal signOracle (k σ)
      Pure.pure (m :: ms, a)

/-- Worst-case cap `q` on the number of `.sign` queries along every execution branch. -/
def MaxSigns : ℕ → CmaAdv O Msg Proof α → Prop
  | _, .pure _ => True
  | q, .query _ _ k => ∀ y, MaxSigns q (k y)
  | q, .sample _ k => ∀ b, MaxSigns q (k b)
  | 0, .sign _ _ => False
  | q + 1, .sign _ k => ∀ σ, MaxSigns q (k σ)

/-- Worst-case cap `Q` on the number of direct `.query` calls along every execution branch. -/
def MaxQueries : ℕ → CmaAdv O Msg Proof α → Prop
  | _, .pure _ => True
  | 0, .query _ _ _ => False
  | Q + 1, .query _ _ k => ∀ y, MaxQueries Q (k y)
  | Q, .sample _ k => ∀ b, MaxQueries Q (k b)
  | Q, .sign _ k => ∀ σ, MaxQueries Q (k σ)

end CmaAdv

/-! ## 3. Signature Completeness & EUF-CMA Security -/

noncomputable section

/-- Execute `sign pk sk m` followed by `verify pk m σ` in the shared ROM. -/
def sigCompletenessGame {O : Oracles} {PK SK Msg Proof : Type}
    (sign : PK → SK → Msg → PAlgo O Proof)
    (verify : PK → Msg → Proof → VAlgo O Bool)
    (pk : PK) (sk : SK) (m : Msg) : PAlgo O Bool := do
  let σ ← sign pk sk m
  (verify pk m σ : PAlgo O Bool)

/-- Composable distributional signature completeness from any duplicate-free starting log `ℓ₀`,
accounting for prior-query collision budget `totalWork εPre ℓ₀` (mirroring `DistCompleteFrom`). -/
def SigDistCompleteFrom {O : Oracles} {PK SK Msg Proof : Type}
    (F : SK → PK)
    (sign : PK → SK → Msg → PAlgo O Proof)
    (verify : PK → Msg → Proof → VAlgo O Bool)
    (κ : ℝ) (εPre : O.Idx → ℝ) : Prop :=
  ∀ (sk : SK) (m : Msg) (ℓ₀ : Log O), Log.NodupKeys ℓ₀ →
    1 - (κ + totalWork εPre ℓ₀) ≤
      evalProb (sigCompletenessGame sign verify (F sk) sk m) ℓ₀ (fun _ ok => ok = true)

/-- Distributional signature completeness starting from `[]` with error at most `κ`. -/
def SigDistComplete {O : Oracles} {PK SK Msg Proof : Type}
    (F : SK → PK)
    (sign : PK → SK → Msg → PAlgo O Proof)
    (verify : PK → Msg → Proof → VAlgo O Bool)
    (κ : ℝ) : Prop :=
  ∀ (sk : SK) (m : Msg),
    1 - κ ≤ evalProb (sigCompletenessGame sign verify (F sk) sk m) [] (fun _ ok => ok = true)

theorem SigDistCompleteFrom.toSigDistComplete {O : Oracles} {PK SK Msg Proof : Type}
    {F : SK → PK}
    {sign : PK → SK → Msg → PAlgo O Proof}
    {verify : PK → Msg → Proof → VAlgo O Bool}
    {κ : ℝ} {εPre : O.Idx → ℝ}
    (h : SigDistCompleteFrom F sign verify κ εPre) :
    SigDistComplete F sign verify κ := by
  intro sk m
  have h0 := h sk m [] List.nodup_nil
  simpa [totalWork] using h0

/-- Perfect signature completeness (`κ = 0`). -/
def SigComplete {O : Oracles} {PK SK Msg Proof : Type}
    (F : SK → PK)
    (sign : PK → SK → Msg → PAlgo O Proof)
    (verify : PK → Msg → Proof → VAlgo O Bool) : Prop :=
  SigDistComplete F sign verify 0

/-- Existential Unforgeability under Adaptive Chosen-Message Attack (`EUF-CMA`) experiment:
sample `sk ~ skDist`, set `pk := F sk`, execute `adv pk` with access to `O` and `sign pk sk`,
and accept iff `mStar ∉ queried` and `verify pk mStar σStar = true`. -/
def eufCmaGame {O : Oracles} {PK SK Msg Proof : Type} [DecidableEq Msg]
    (skDist : Draw SK) (F : SK → PK)
    (sign : PK → SK → Msg → PAlgo O Proof)
    (verify : PK → Msg → Proof → VAlgo O Bool)
    (adv : PK → CmaAdv O Msg Proof (Msg × Proof)) : PAlgo O Bool := do
  let sk ← PAlgo.draw skDist
  let pk := F sk
  let (queried, res) ← CmaAdv.runReal (sign pk sk) (adv pk)
  let ok ← (verify pk res.1 res.2 : PAlgo O Bool)
  pure (decide (res.1 ∉ queried) && ok)

end

end Drift.Core
