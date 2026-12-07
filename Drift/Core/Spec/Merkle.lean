import Drift.Core.Spec.ROM

/-!
# Trusted Binary Merkle Tree Specification (`Drift.Core.Spec.Merkle`)

Minimal human-auditable specification of digest-producing hash oracles and binary
Merkle trees (supporting both single-path `MerkleProof` openings and deduplicated
bottom-up `verifyMultiproof` openings, with zero per-leaf salt):

- `BitPath d` (`toNat`, `ofNat`) and `MerkleProof Digest d`.
- `DigestHash O Digest`: declares digest-producing hash indices, referenced digests `refs`,
  and marginal collision bound `pMax` (`digest_prob_le`).
- `TreeSpec H Val`: leaf/node oracle indices (`leafIdx` and `nodeIdx` may coincide or be
  separated by header flags) and injective encoders.
- `Merkle.evalPath`, `Merkle.verifyPath`, `Merkle.verifyMultiproof`, `Merkle.commitTree`.
- `Merkle.hashCount`, `Merkle.otherCount`, `Merkle.collisionBound`.
-/

namespace Drift.Core
open Finset
open scoped BigOperators Classical

/-! ## 1. Binary tree coordinates and sibling openings -/

/-- Root-to-leaf binary path of depth `d` (`2^d` leaves; head = top split, last = bottom bit). -/
inductive BitPath : ℕ → Type where
  | nil : BitPath 0
  | cons {d : ℕ} (goRight : Bool) (rest : BitPath d) : BitPath (d + 1)
  deriving DecidableEq

/-- Sibling authentication path of length `d` (head = top sibling, last = leaf-level sibling). -/
inductive MerkleProof (Digest : Type) : ℕ → Type where
  | nil : MerkleProof Digest 0
  | cons {d : ℕ} (sib : Digest) (rest : MerkleProof Digest d) :
      MerkleProof Digest (d + 1)
  deriving DecidableEq

namespace BitPath

def toFun : {d : ℕ} → BitPath d → (Fin d → Bool)
  | 0, .nil => Fin.elim0
  | _ + 1, .cons b rest => Fin.cons b rest.toFun

def ofFun : {d : ℕ} → (Fin d → Bool) → BitPath d
  | 0, _ => .nil
  | _ + 1, f => .cons (f 0) (ofFun (fun i => f i.succ))

def equivFinFun (d : ℕ) : BitPath d ≃ (Fin d → Bool) where
  toFun := toFun
  invFun := ofFun
  left_inv p := by
    induction p with
    | nil => rfl
    | cons b rest ih =>
        simp only [toFun, ofFun, Fin.cons_zero, Fin.cons_succ]
        exact congrArg (cons b) ih
  right_inv f := by
    induction d with
    | zero => funext i; exact Fin.elim0 i
    | succ _ ih =>
        funext i
        cases i using Fin.cases with
        | zero => simp [toFun, ofFun]
        | succ j =>
            simp only [toFun, ofFun, Fin.cons_succ]
            exact congrFun (ih (fun k => f k.succ)) j

/-- Leaf index in `0 .. 2^d - 1` (head of `BitPath` is MSB `2^(d-1)`, last bit is LSB `1`). -/
def toNat : {d : ℕ} → BitPath d → ℕ
  | 0, .nil => 0
  | d + 1, .cons goRight rest => (if goRight then 2 ^ d else 0) + rest.toNat

/-- Inverse conversion from `idx < 2^d` to `BitPath d`. -/
def ofNat : (d : ℕ) → ℕ → BitPath d
  | 0, _ => .nil
  | d + 1, idx => .cons (decide (2 ^ d ≤ idx % 2 ^ (d + 1))) (ofNat d (idx % 2 ^ d))

end BitPath

instance (d : ℕ) : Fintype (BitPath d) :=
  Fintype.ofEquiv (Fin d → Bool) (BitPath.equivFinFun d).symm

instance (d : ℕ) : Nonempty (BitPath d) :=
  ⟨BitPath.ofFun (fun _ => false)⟩

/-! ## 2. Digest-hash family (`DigestHash`) and binary tree encoding (`TreeSpec`) -/

/-- A family of digest-producing hash oracles inside `O : Oracles`.
Uses a single marginal collision bound `digest_prob_le`, directly supporting both 256-bit
Merkle hashes and 512-bit-to-256-bit chained compression outputs. -/
structure DigestHash (O : Oracles) (Digest : Type) where
  IsHash : O.Idx → Prop
  outDigest : (i : O.Idx) → IsHash i → O.Out i → Digest
  refs : (i : O.Idx) → O.In i → Finset Digest
  pMax : ℝ
  pMax_nonneg : 0 ≤ pMax
  digest_prob_le : ∀ i (hi : IsHash i) (k : O.In i) (d : Digest),
    (O.dist i k).prob (fun y => outDigest i hi y = d) ≤ pMax

namespace Merkle

variable {O : Oracles} {Digest : Type}

noncomputable def hashCount (H : DigestHash O Digest) (ℓ : Log O) : ℕ :=
  (ℓ.filter (fun e => decide (H.IsHash e.idx))).length

noncomputable def otherCount (H : DigestHash O Digest) (ℓ : Log O) : ℕ :=
  (ℓ.filter (fun e => !decide (H.IsHash e.idx))).length

/-- Closed-form hash collision/cycle bound on log `ℓ` when hash inputs reference `≤ hMax`
digests (`2` for binary Merkle) and non-hash inputs reference `≤ rMax` digests. -/
noncomputable def collisionBound (H : DigestHash O Digest) (hMax rMax : ℕ) (ℓ : Log O) : ℝ :=
  (((hMax : ℝ) + 1) * ((hashCount H ℓ : ℝ) * ((hashCount H ℓ : ℝ) + 1) / 2) +
    (rMax : ℝ) * (hashCount H ℓ : ℝ) * (otherCount H ℓ : ℝ)) * H.pMax

/-- Encoding for a binary Merkle tree of leaves `Val` inside `H : DigestHash O Digest`. -/
structure TreeSpec (H : DigestHash O Digest) (Val : Type) where
  leafIdx : O.Idx
  leafIdx_hash : H.IsHash leafIdx
  encodeLeaf : Val → O.In leafIdx
  encodeLeaf_inj : Function.Injective encodeLeaf
  nodeIdx : O.Idx
  nodeIdx_hash : H.IsHash nodeIdx
  encodeNode : Digest × Digest → O.In nodeIdx
  encodeNode_inj : Function.Injective encodeNode
  node_refs : ∀ hL hR,
    hL ∈ H.refs nodeIdx (encodeNode (hL, hR)) ∧
    hR ∈ H.refs nodeIdx (encodeNode (hL, hR))

/-- Compute the Merkle root digest bottom-up from leaf `(p, v)` and sibling path `pf`. -/
noncomputable def evalPath {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val) :
    {d : ℕ} → BitPath d → Val → MerkleProof Digest d → VAlgo O Digest
  | 0, .nil, v, .nil => do
      let y ← VAlgo.call T.leafIdx (T.encodeLeaf v)
      pure (H.outDigest T.leafIdx T.leafIdx_hash y)
  | _ + 1, .cons goRight rest, v, .cons sib sibs => do
      let child ← evalPath T rest v sibs
      let y ← VAlgo.call T.nodeIdx (T.encodeNode (if goRight then (sib, child) else (child, sib)))
      pure (H.outDigest T.nodeIdx T.nodeIdx_hash y)

/-- Deterministic single-leaf Merkle opening verifier. -/
noncomputable def verifyPath {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {d : ℕ} (root : Digest) (p : BitPath d) (v : Val) (pf : MerkleProof Digest d) :
    VAlgo O Bool := do
  let h ← evalPath T p v pf
  pure (decide (h = root))

/-- One bottom-up level fold of a deduplicated Merkle multiproof over sorted `(idx, digest)` pairs,
consuming sibling digests from `sibs` only when a node's sibling is not already active. -/
noncomputable def stepMultiLevel {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val) :
    List (ℕ × Digest) → List Digest → VAlgo O (Option (List (ℕ × Digest) × List Digest))
  | [], sibs => pure (some ([], sibs))
  | [_], [] => pure none
  | [(idx, dg)], sib :: sibs => do
      let pair := if idx % 2 = 0 then (dg, sib) else (sib, dg)
      let y ← VAlgo.call T.nodeIdx (T.encodeNode pair)
      pure (some ([(idx / 2, H.outDigest T.nodeIdx T.nodeIdx_hash y)], sibs))
  | (idx₁, dg₁) :: (idx₂, dg₂) :: rest, sibs =>
      if idx₁ % 2 = 0 && idx₂ = idx₁ + 1 then do
        let y ← VAlgo.call T.nodeIdx (T.encodeNode (dg₁, dg₂))
        let parent := (idx₁ / 2, H.outDigest T.nodeIdx T.nodeIdx_hash y)
        match ← stepMultiLevel T rest sibs with
        | none => pure none
        | some (tailOut, sibs') => pure (some (parent :: tailOut, sibs'))
      else
        match sibs with
        | [] => pure none
        | sib :: sibsRest => do
            let pair := if idx₁ % 2 = 0 then (dg₁, sib) else (sib, dg₁)
            let y ← VAlgo.call T.nodeIdx (T.encodeNode pair)
            let parent := (idx₁ / 2, H.outDigest T.nodeIdx T.nodeIdx_hash y)
            match ← stepMultiLevel T ((idx₂, dg₂) :: rest) sibsRest with
            | none => pure none
            | some (tailOut, sibs') => pure (some (parent :: tailOut, sibs'))

/-- Fold `d` tree levels of a deduplicated Merkle multiproof. -/
noncomputable def foldMultiLevels {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val) :
    ℕ → List (ℕ × Digest) → List Digest → VAlgo O (Option (List (ℕ × Digest) × List Digest))
  | 0, cur, sibs => pure (some (cur, sibs))
  | d + 1, cur, sibs => do
      match ← stepMultiLevel T cur sibs with
      | none => pure none
      | some (next, sibs') => foldMultiLevels T d next sibs'

/-- Strictly increasing indices bounded by `< bound`. -/
def SortedLt (bound : ℕ) : List ℕ → Bool
  | [] => true
  | [x] => decide (x < bound)
  | x :: y :: rest => decide (x < y) && SortedLt bound (y :: rest)

/-- Hash all opened leaves `(idx, val)` in order. -/
noncomputable def hashMultiLeaves {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val) :
    List (ℕ × Val) → VAlgo O (List (ℕ × Digest))
  | [] => pure []
  | (idx, v) :: rest => do
      let y ← VAlgo.call T.leafIdx (T.encodeLeaf v)
      let tail ← hashMultiLeaves T rest
      pure ((idx, H.outDigest T.leafIdx T.leafIdx_hash y) :: tail)

/-- Deterministic deduplicated bottom-up Merkle multiproof verifier (matching `core::merkle::verify_multiproof`). -/
noncomputable def verifyMultiproof {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    (d : ℕ) (root : Digest) (entries : List (ℕ × Val)) (siblings : List Digest) :
    VAlgo O Bool :=
  match entries with
  | [] => pure (decide (siblings = []))
  | _ =>
      if !SortedLt (2 ^ d) (entries.map Prod.fst) then pure false
      else do
        let leaves ← hashMultiLeaves T entries
        match ← foldMultiLevels T d leaves siblings with
        | some ([(_, top)], []) => pure (decide (top = root))
        | _ => pure false

/-- Honest binary Merkle tree builder producing `(root, openings)` for `W : BitPath d → Val`. -/
noncomputable def commitTree {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val) :
    (d : ℕ) → (BitPath d → Val) → PAlgo O (Digest × (BitPath d → MerkleProof Digest d))
  | 0, W => do
      let y ← PAlgo.call T.leafIdx (T.encodeLeaf (W .nil))
      pure (H.outDigest T.leafIdx T.leafIdx_hash y, fun | .nil => .nil)
  | d + 1, W => do
      let resL ← commitTree T d (fun p => W (.cons false p))
      let resR ← commitTree T d (fun p => W (.cons true p))
      let y ← PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))
      pure (H.outDigest T.nodeIdx T.nodeIdx_hash y, fun
        | .cons false p => .cons resR.1 (resL.2 p)
        | .cons true p => .cons resL.1 (resR.2 p))

end Merkle
end Drift.Core
