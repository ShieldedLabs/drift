module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.BigOperators.Expect

/-! Affine lines in a vector space. The sharp counting proof is adapted from
    Epoch's Codex/drift/Drift/Coding/Triples.lean. This module uses only Mathlib.
    The first two points determine the reply. A third point off their line
    forces a nonzero vector into the probe kernel. -/
@[expose] public section
namespace Drift.Coding
open Finset
open scoped BigOperators Classical
noncomputable section

/-- A codeword line `(u, v)` evaluated at scalar `r` gives `u + r • v`. -/
def onCodeLine {F V : Type*} [SMul F V] [Add V] (line : V × V) (r : F) (v : V) : Prop :=
  line.1 + r • line.2 = v

/-- Unique line passing through `(a, v)` and `(b, w)` when `b ≠ a`. -/
def through {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (a b : F) (v w : V) : V × V :=
  let slope := (b - a)⁻¹ • (w - v)
  (v - a • slope, slope)

/-- Indicator (`0` or `1`) of a triple `(i, j, k)` through which no codeword line passes. -/
def offLine {F V I : Type*} [SMul F V] [Add V] (r : I → F) (v : I → V) (i j k : I) : ℕ :=
  if ∃ l, onCodeLine l (r i) (v i) ∧ onCodeLine l (r j) (v j) ∧ onCodeLine l (r k) (v k)
  then 0 else 1

/-- The sharp triple factor: `3 B (B - 1)` once `B ≥ 6`, and `B (B - 1)` for `1 < B < 6`. -/
def tripleFactor (B : ℝ) : ℝ :=
  if 6 ≤ B then 3 * B * (B - 1) else B * (B - 1)

/-! ## 3. One shared OOD probe: weighted triples summed over all replies -/

abbrev Three (X : Type*) := X × X × X

def entries {X Y : Type*} (f : X → Y) (t : Three X) : Three Y :=
  (f t.1, f t.2.1, f t.2.2)

def distinctScalars {F : Type*} (r : Three F) : Prop :=
  r.2.1 ≠ r.1 ∧ r.2.2 ≠ r.1 ∧ r.2.2 ≠ r.2.1

/-- Discrepancy of the third child from the line through the first two children. -/
def discrepancy {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (r : Three F) (h : Three M) : M :=
  h.2.2 - (h.1 + (r.2.2 - r.1) • ((r.2.1 - r.1)⁻¹ • (h.2.1 - h.1)))

def onReply {F M Y : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup Y] [Module F Y]
    (φ : M →ₗ[F] Y) (p : Y × Y) (r : Three F) (h : Three M) : Prop :=
  p.1 + r.1 • p.2 = φ h.1 ∧ p.1 + r.2.1 • p.2 = φ h.2.1 ∧ p.1 + r.2.2 • p.2 = φ h.2.2

def pointWeight {F M : Type*} (ω : F → M → ℝ) (r : Three F) (h : Three M) : ℝ :=
  ω r.1 h.1 * ω r.2.1 h.2.1 * ω r.2.2 h.2.2

end
end Drift.Coding
