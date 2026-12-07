import Drift.Core.Spec.ROM

/-!
# Trusted ROM Zero-Knowledge Specification (`Drift.Core.Spec.ZK`)

Minimal human-auditable specification of programmable-ROM simulators and
work-normalized zero knowledge over `Drift.Core.Spec.ROM`:
- `SimAlgo O α`: programmable-ROM simulator trees (`pure`, `query`, `sample`, `program`).
- `evalSimMean`, `evalSimProb`: exact lazy-caching programmable-ROM semantics.
- `realGame`, `idealGame`, `preWork`, `postWorkFrom`, `postWork`.
- `ZeroKnowledgeFrom`, `ZeroKnowledge`: work-normalized programmable-ROM zero knowledge
  (charging **only** adversary queries `D₁` and `D₂`, never honest prover or simulator queries).
-/

namespace Drift.Core
open Finset
open scoped BigOperators Classical

/-! ## 1. Programmable-ROM simulators (`SimAlgo`) -/

/-- A randomized, adaptive programmable-ROM simulator over `O` returning `α`.
`.program i x y k` programs `(i, x) ↦ y` into the log iff `(i, x)` is not yet present. -/
inductive SimAlgo (O : Oracles) : Type → Type 1 where
  | pure : {α : Type} → α → SimAlgo O α
  | query : {α : Type} → (i : O.Idx) → (x : O.In i) →
      (O.Out i → SimAlgo O α) → SimAlgo O α
  | sample : {α β : Type} → Draw β → (β → SimAlgo O α) → SimAlgo O α
  | program : {α : Type} → (i : O.Idx) → (x : O.In i) → O.Out i →
      SimAlgo O α → SimAlgo O α

namespace SimAlgo

variable {O : Oracles} {α β : Type}

def bind : SimAlgo O α → (α → SimAlgo O β) → SimAlgo O β
  | .pure a, f => f a
  | .query i x k, f => .query i x (fun y => bind (k y) f)
  | .sample d k, f => .sample d (fun b => bind (k b) f)
  | .program i x y k, f => .program i x y (bind k f)

instance : Monad (SimAlgo O) where
  pure := SimAlgo.pure
  bind := SimAlgo.bind

def call (i : O.Idx) (x : O.In i) : SimAlgo O (O.Out i) :=
  .query i x .pure

def draw (d : Draw β) : SimAlgo O β :=
  .sample d .pure

def patch (i : O.Idx) (x : O.In i) (y : O.Out i) : SimAlgo O Unit :=
  .program i x y (.pure ())

def patchLog : Log O → SimAlgo O Unit
  | [] => .pure ()
  | Entry.mk i x y :: rest => .program i x y (patchLog rest)

def ofPAlgo : PAlgo O α → SimAlgo O α
  | .pure a => .pure a
  | .query i x k => .query i x (fun y => ofPAlgo (k y))
  | .sample d k => .sample d (fun b => ofPAlgo (k b))

def ofVAlgo (v : VAlgo O α) : SimAlgo O α :=
  ofPAlgo (PAlgo.ofVAlgo v)

instance : Coe (PAlgo O α) (SimAlgo O α) := ⟨ofPAlgo⟩

def map (f : α → β) (s : SimAlgo O α) : SimAlgo O β :=
  s >>= fun a => .pure (f a)

end SimAlgo

/-! ## 2. Programmable-ROM expectation and Zero-Knowledge definitions -/

noncomputable section

def evalSimMean {O : Oracles} {α : Type} (s : SimAlgo O α) (ℓ : Log O)
    (f : Log O → α → ℝ) : ℝ :=
  match s with
  | .pure a => f ℓ a
  | .sample d k => d.mean (fun b => evalSimMean (k b) ℓ f)
  | .query i x k =>
      match Log.lookup ℓ i x with
      | some y => evalSimMean (k y) ℓ f
      | none => (O.dist i x).mean (fun y => evalSimMean (k y) (Log.snoc ℓ i x y) f)
  | .program i x y k =>
      match Log.lookup ℓ i x with
      | some _ => evalSimMean k ℓ f
      | none => evalSimMean k (Log.snoc ℓ i x y) f

def evalSimProb {O : Oracles} {α : Type} (s : SimAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : ℝ :=
  evalSimMean s ℓ (fun ℓ' a => if P ℓ' a then 1 else 0)

def realGame {O : Oracles} {St Proof : Type}
    (real : PAlgo O Proof) (D₁ : PAlgo O St) (D₂ : St → Proof → PAlgo O Bool) : ℝ :=
  evalProb (do let st ← D₁; let π ← real; D₂ st π) [] (fun _ b => b = true)

def idealGame {O : Oracles} {St Proof : Type}
    (ideal : SimAlgo O Proof) (D₁ : PAlgo O St) (D₂ : St → Proof → PAlgo O Bool) : ℝ :=
  evalSimProb
    (do let st ← SimAlgo.ofPAlgo D₁; let π ← ideal; SimAlgo.ofPAlgo (D₂ st π))
    [] (fun _ b => b = true)

def preWork {O : Oracles} {St : Type} (work : O.Idx → ℝ) (D₁ : PAlgo O St) : ℝ :=
  evalMean D₁ [] (fun ℓ₀ _ => totalWork work ℓ₀)

def postWorkFrom {O : Oracles} {Proof : Type}
    (work : O.Idx → ℝ) (ideal : SimAlgo O Proof)
    (ℓ₀ : Log O) (D : Proof → PAlgo O Bool) : ℝ :=
  evalSimMean ideal ℓ₀ (fun ℓ₁ π =>
    evalMean (D π) ℓ₁ (fun ℓ₂ _ => totalWork work ℓ₂ - totalWork work ℓ₁))

def postWork {O : Oracles} {St Proof : Type}
    (work : O.Idx → ℝ) (ideal : SimAlgo O Proof)
    (D₁ : PAlgo O St) (D₂ : St → Proof → PAlgo O Bool) : ℝ :=
  evalMean D₁ [] (fun ℓ₀ st => postWorkFrom work ideal ℓ₀ (D₂ st))

/-- Composable ROM Zero Knowledge from any duplicate-free starting log `ℓ₀`. -/
def ZeroKnowledgeFrom {O : Oracles} {X Proof : Type} {W : X → Type}
    (Rel : (x : X) → W x → Prop)
    (prove : (x : X) → W x → PAlgo O Proof)
    (sim : X → SimAlgo O Proof)
    (εStat : ℝ) (εPre εPost : O.Idx → ℝ) : Prop :=
  ∀ (x : X) (w : W x), Rel x w →
    ∀ (ℓ₀ : Log O), Log.NodupKeys ℓ₀ →
      ∀ (D : Proof → PAlgo O Bool),
        |evalProb (prove x w >>= D) ℓ₀ (fun _ b => b = true) -
          evalSimProb (sim x >>= fun π => SimAlgo.ofPAlgo (D π)) ℓ₀ (fun _ b => b = true)| ≤
        εStat + totalWork εPre ℓ₀ + postWorkFrom εPost (sim x) ℓ₀ D

/-- Two-phase programmable-ROM Zero Knowledge starting from `[]`. -/
def ZeroKnowledge {O : Oracles} {X Proof : Type} {W : X → Type}
    (Rel : (x : X) → W x → Prop)
    (prove : (x : X) → W x → PAlgo O Proof)
    (sim : X → SimAlgo O Proof)
    (εStat : ℝ) (εPre εPost : O.Idx → ℝ) : Prop :=
  ∀ (x : X) (w : W x), Rel x w →
    ∀ (St : Type) (D₁ : PAlgo O St) (D₂ : St → Proof → PAlgo O Bool),
      |realGame (prove x w) D₁ D₂ - idealGame (sim x) D₁ D₂| ≤
        εStat + preWork εPre D₁ + postWork εPost (sim x) D₁ D₂

end
end Drift.Core
