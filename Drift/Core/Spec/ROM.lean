import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Trusted ROM Specification (`Drift.Core.Spec.ROM`)

Minimal human-auditable semantics for the Random Oracle Model (ROM):
- `Draw Ω`: finitely supported discrete probability distributions (`pmf`, `mean`, `uniform`, `prob`).
- `Oracles`: typed family of independent random oracles (`Idx`, `In`, `Out`, `dist`).
- `VAlgo O α` & `PAlgo O α`: deterministic verifier and randomized adaptive prover/adversary trees.
- `Entry`, `Log`, `lookup`, `runOnLog`, `freshCount`, `totalWork`: cached query-log semantics.
- `evalMean`, `evalProb`, `EveryLeaf`: exact lazy-sampling expectation, probability, and leaf bounds.
-/

namespace Drift.Core
open Finset
open scoped BigOperators Classical

/-! ## 1. Finite probability distributions (`Draw`) -/

/-- A finitely supported probability distribution over `Ω` (`Ω` itself need not be finite). -/
structure Draw (Ω : Type*) where
  support : Finset Ω
  mass : Ω → ℝ
  nonneg : ∀ a ∈ support, 0 ≤ mass a
  total : ∑ a ∈ support, mass a = 1

namespace Draw

variable {Ω : Type*}

/-- Point mass function: `d.mass a` on `d.support`, `0` outside. -/
noncomputable def pmf (d : Draw Ω) (a : Ω) : ℝ :=
  if a ∈ d.support then d.mass a else 0

/-- Expectation `𝔼_{a ~ d}[f a]` as an exact finite sum over `d.support`. -/
def mean (d : Draw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ a ∈ d.support, d.mass a * f a

/-- Point mass (Dirac distribution) at `a`. -/
def pure (a : Ω) : Draw Ω where
  support := {a}
  mass := fun _ => 1
  nonneg := fun _ _ => zero_le_one
  total := by simp

/-- Uniform distribution on a finite nonempty type `Ω`. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Draw Ω where
  support := univ
  mass := fun _ => (Fintype.card Ω : ℝ)⁻¹
  nonneg := fun _ _ => by positivity
  total := by simp [Fintype.card_ne_zero]

/-- Probability of an event `P : Ω → Prop` under `d`. -/
noncomputable def prob (d : Draw Ω) (P : Ω → Prop) : ℝ :=
  d.mean (fun a => if P a then 1 else 0)

end Draw

/-! ## 2. Typed random oracle families (`Oracles`) -/

/-- A family of independent typed random oracles indexed by `Idx`. -/
structure Oracles where
  Idx : Type
  In : Idx → Type
  Out : Idx → Type
  dist : (i : Idx) → In i → Draw (Out i)

namespace Oracles

/-- The empty oracle family (no oracles). -/
@[reducible] def empty : Oracles where
  Idx := PEmpty
  In := PEmpty.elim
  Out := PEmpty.elim
  dist := fun i => i.elim

/-- A single typed oracle with input `In`, output `Out`, and law `dist`. -/
@[reducible] def single (In Out : Type) (dist : In → Draw Out) : Oracles where
  Idx := Unit
  In := fun _ => In
  Out := fun _ => Out
  dist := fun _ => dist

/-- Disjoint sum of two independent oracle families. -/
@[reducible] def sum (O₁ O₂ : Oracles) : Oracles where
  Idx := O₁.Idx ⊕ O₂.Idx
  In := Sum.elim O₁.In O₂.In
  Out := Sum.elim O₁.Out O₂.Out
  dist := fun
    | .inl i, x => O₁.dist i x
    | .inr j, x => O₂.dist j x

infixl:65 " ⊕ₒ " => Oracles.sum

/-- A morphism embedding/projecting `O₁` inside `O₂`. -/
structure Hom (O₁ O₂ : Oracles) where
  mapIdx : O₁.Idx → O₂.Idx
  mapIn : ∀ i, O₁.In i → O₂.In (mapIdx i)
  mapOut : ∀ i, O₂.Out (mapIdx i) → O₁.Out i

@[reducible] def inl (O₁ O₂ : Oracles) : Hom O₁ (O₁ ⊕ₒ O₂) where
  mapIdx := Sum.inl
  mapIn := fun _ x => x
  mapOut := fun _ y => y

@[reducible] def inr (O₁ O₂ : Oracles) : Hom O₂ (O₁ ⊕ₒ O₂) where
  mapIdx := Sum.inr
  mapIn := fun _ x => x
  mapOut := fun _ y => y

@[reducible] def Hom.id (O : Oracles) : Hom O O where
  mapIdx := _root_.id
  mapIn := fun _ x => x
  mapOut := fun _ y => y

@[reducible] def Hom.comp {O₁ O₂ O₃ : Oracles} (g : Hom O₂ O₃) (f : Hom O₁ O₂) : Hom O₁ O₃ where
  mapIdx := g.mapIdx ∘ f.mapIdx
  mapIn := fun i x => g.mapIn (f.mapIdx i) (f.mapIn i x)
  mapOut := fun i y => f.mapOut i (g.mapOut (f.mapIdx i) y)

/-- A typed query key `(i, x)`. -/
abbrev Key (O : Oracles) : Type := (i : O.Idx) × O.In i

/-- A complete fixed random oracle table. -/
abbrev Table (O : Oracles) : Type := (k : Key O) → O.Out k.1

end Oracles

/-! ## 3. Deterministic verifiers (`VAlgo`) and adaptive adversaries (`PAlgo`) -/

/-- A deterministic oracle algorithm over `O` returning `α`. -/
inductive VAlgo (O : Oracles) : Type → Type 1 where
  | pure : {α : Type} → α → VAlgo O α
  | query : {α : Type} → (i : O.Idx) → (x : O.In i) →
      (O.Out i → VAlgo O α) → VAlgo O α

namespace VAlgo

variable {O O' : Oracles} {α β : Type}

def bind : VAlgo O α → (α → VAlgo O β) → VAlgo O β
  | .pure a, f => f a
  | .query i x k, f => .query i x (fun y => bind (k y) f)

instance : Monad (VAlgo O) where
  pure := VAlgo.pure
  bind := VAlgo.bind

def call (i : O.Idx) (x : O.In i) : VAlgo O (O.Out i) :=
  .query i x .pure

def lift (φ : Oracles.Hom O O') : VAlgo O α → VAlgo O' α
  | .pure a => .pure a
  | .query i x k => .query (φ.mapIdx i) (φ.mapIn i x) (fun y => lift φ (k (φ.mapOut i y)))

def runOnTable (H : Oracles.Table O) : VAlgo O α → α
  | .pure a => a
  | .query i x k => runOnTable H (k (H ⟨i, x⟩))

end VAlgo

/-- A randomized, adaptive oracle algorithm over `O` returning `α`. -/
inductive PAlgo (O : Oracles) : Type → Type 1 where
  | pure : {α : Type} → α → PAlgo O α
  | query : {α : Type} → (i : O.Idx) → (x : O.In i) →
      (O.Out i → PAlgo O α) → PAlgo O α
  | sample : {α β : Type} → Draw β → (β → PAlgo O α) → PAlgo O α

namespace PAlgo

variable {O O' : Oracles} {α β : Type}

def bind : PAlgo O α → (α → PAlgo O β) → PAlgo O β
  | .pure a, f => f a
  | .query i x k, f => .query i x (fun y => bind (k y) f)
  | .sample d k, f => .sample d (fun b => bind (k b) f)

instance : Monad (PAlgo O) where
  pure := PAlgo.pure
  bind := PAlgo.bind

def call (i : O.Idx) (x : O.In i) : PAlgo O (O.Out i) :=
  .query i x .pure

def draw (d : Draw β) : PAlgo O β :=
  .sample d .pure

def ofVAlgo : VAlgo O α → PAlgo O α
  | .pure a => .pure a
  | .query i x k => .query i x (fun y => ofVAlgo (k y))

instance : Coe (VAlgo O α) (PAlgo O α) := ⟨ofVAlgo⟩

def lift (φ : Oracles.Hom O O') : PAlgo O α → PAlgo O' α
  | .pure a => .pure a
  | .query i x k => .query (φ.mapIdx i) (φ.mapIn i x) (fun y => lift φ (k (φ.mapOut i y)))
  | .sample d k => .sample d (fun b => lift φ (k b))

end PAlgo

/-! ## 4. Chronological query logs (`Log`) and lazy-caching ROM semantics -/

/-- A recorded fresh query entry `(idx, input, output)`. -/
structure Entry (O : Oracles) : Type where
  idx : O.Idx
  input : O.In idx
  output : O.Out idx

/-- Chronological list of distinct fresh oracle queries. -/
abbrev Log (O : Oracles) : Type := List (Entry O)

namespace Log

variable {O : Oracles}

def entryKey (e : Entry O) : Oracles.Key O := ⟨e.idx, e.input⟩

def snoc (ℓ : Log O) (i : O.Idx) (x : O.In i) (y : O.Out i) : Log O :=
  ℓ ++ [Entry.mk i x y]

noncomputable def keysOf (ℓ : Log O) : Finset (Oracles.Key O) :=
  (ℓ.map entryKey).toFinset

def NodupKeys (ℓ : Log O) : Prop :=
  (ℓ.map entryKey).Nodup

noncomputable def lookup : Log O → (i : O.Idx) → O.In i → Option (O.Out i)
  | [], _, _ => none
  | Entry.mk j x' y :: rest, i, x =>
      if h : j = i then
        if h ▸ x' = x then some (h ▸ y) else lookup rest i x
      else
        lookup rest i x

noncomputable def runOnLog {α : Type} (ℓ : Log O) : VAlgo O α → Option α
  | .pure a => some a
  | .query i x k =>
      match lookup ℓ i x with
      | some y => runOnLog ℓ (k y)
      | none => none

noncomputable def freshCount (i : O.Idx) (ℓ : Log O) : ℕ :=
  (ℓ.filter (fun e => decide (e.idx = i))).length

end Log

noncomputable section

/-- Exact expectation of `f ℓ' a` when running `p` from starting log `ℓ` under lazy caching. -/
def evalMean {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (f : Log O → α → ℝ) : ℝ :=
  match p with
  | .pure a => f ℓ a
  | .sample d k => d.mean (fun b => evalMean (k b) ℓ f)
  | .query i x k =>
      match Log.lookup ℓ i x with
      | some y => evalMean (k y) ℓ f
      | none => (O.dist i x).mean (fun y => evalMean (k y) (Log.snoc ℓ i x y) f)

/-- Exact probability of event `P ℓ' a` when running `p` from log `ℓ`. -/
def evalProb {O : Oracles} {α : Type} (p : PAlgo O α) (ℓ : Log O)
    (P : Log O → α → Prop) : ℝ :=
  evalMean p ℓ (fun ℓ' a => if P ℓ' a then 1 else 0)

end

/-- Predicate asserting every reachable terminal leaf `(ℓ', a)` of `p` from `ℓ` satisfies `P`. -/
def EveryLeaf {O : Oracles} {α : Type} :
    PAlgo O α → Log O → (Log O → α → Prop) → Prop
  | .pure a, ℓ, P => P ℓ a
  | .sample d k, ℓ, P => ∀ b ∈ d.support, EveryLeaf (k b) ℓ P
  | .query i x k, ℓ, P =>
      match Log.lookup ℓ i x with
      | some y => EveryLeaf (k y) ℓ P
      | none => ∀ y ∈ (O.dist i x).support, EveryLeaf (k y) (Log.snoc ℓ i x y) P

/-- Total weighted query work across all fresh oracle queries recorded in `ℓ`. -/
def totalWork {O : Oracles} (work : O.Idx → ℝ) (ℓ : Log O) : ℝ :=
  (ℓ.map (fun e => work e.idx)).sum

end Drift.Core
