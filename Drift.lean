import Drift.Core
import Drift.Coding
import Drift.LinearZK

/-! # Drift (v2) — Lean 4 Random-Oracle & Proximity-Proof Security Framework

Umbrella module re-exporting all three layers of Drift v2:
- `Drift.Core`: Trusted `Spec` boundary (`ROM`, `Protocol`, `Merkle`, `ZK`), supermartingale drift
  & sequential order engine, adaptive Merkle & overlap-capable chained Fiat–Shamir soundness,
  deduplicated bottom-up multiproofs, and programmable ROM zero-knowledge simulation.
- `Drift.Coding`: Partial-word Reed–Solomon & multilinear Schwartz–Zippel foundations, continuous
  Johnson agreement-mass bounds, sharp `3 B (B - 1)` weighted code-line triples & 1-shared-OOD-probe
  charges, PoW tags, claim batching, and hypergeometric `OpeningSet` query error bounds.
- `Drift.LinearZK`: Running-kernel affine coset disintegration, unsalted position-indexed `1 / |F|`
  Merkle hiding, and the unified multi-stage chained Fiat–Shamir + PoW + Merkle ROM ZK compiler.
-/
