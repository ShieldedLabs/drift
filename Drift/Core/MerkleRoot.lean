import Drift.Core.Sim
import Drift.Core.Merkle

/-! Root avoidance for programmable transcript commitments. Only this
separate game needs a collision bound for internal nodes. -/
namespace Drift.Core
open Finset
open scoped BigOperators Classical

namespace Merkle

variable {O : Oracles} {Digest Val : Type}

/-- Every hash oracle in `H` outputs a digest distributed as `digestDraw`,
independently of its input query key. -/
structure UniformHash (H : DigestHash O Digest) (digestDraw : Draw Digest) : Prop where
  out_law : ∀ i (hi : H.IsHash i) (x : O.In i) (f : Digest → ℝ),
    (O.dist i x).mean (fun y => f (H.outDigest i hi y)) = digestDraw.mean f

theorem UniformHash.prob_eq_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (huni : UniformHash H digestDraw) (i : O.Idx) (hi : H.IsHash i) (x : O.In i)
    (h₀ : Digest) :
    digestDraw.prob (fun h => h = h₀) ≤ H.pMax := by
  unfold Draw.prob
  rw [← huni.out_law i hi x]
  exact H.digest_prob_le i hi x h₀

noncomputable section

/-- Upper bound on `Pr[¬ Clean H]` for a depth-`d` binary Merkle tree (`≤ 2^(d+1) - 1` hashes). -/
def treeCleanErr (H : DigestHash O Digest) (hMax d : ℕ) : ℝ :=
  (((hMax : ℝ) + 1) * (((2 ^ (d + 1) - 1 : ℕ) : ℝ) * ((2 ^ (d + 1) : ℕ) : ℝ) / 2)) * H.pMax

theorem treeCleanErr_nonneg (H : DigestHash O Digest) (hMax d : ℕ) :
    0 ≤ treeCleanErr H hMax d :=
  mul_nonneg (mul_nonneg (by positivity) (by positivity)) H.pMax_nonneg

def leafKeys {H : DigestHash O Digest} (T : TreeSpec H Val) {d : ℕ} (W : BitPath d → Val) :
    Finset (Oracles.Key O) :=
  Finset.univ.image (fun p : BitPath d => (⟨T.leafIdx, T.encodeLeaf (W p)⟩ : Oracles.Key O))

def unopenedLeafKeys {H : DigestHash O Digest} (T : TreeSpec H Val) {d : ℕ}
    (S : BitPath d → Prop) (W : BitPath d → Val) : Finset (Oracles.Key O) :=
  (Finset.univ.filter (fun p : BitPath d => ¬ S p)).image
    (fun p : BitPath d => (⟨T.leafIdx, T.encodeLeaf (W p)⟩ : Oracles.Key O))

def IsNodeKey {H : DigestHash O Digest} (T : TreeSpec H Val) (k : Oracles.Key O) : Prop :=
  ∃ hL hR, k = ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩

def IsNodeEntry {H : DigestHash O Digest} (T : TreeSpec H Val) (e : Entry O) : Prop :=
  IsNodeKey T (Log.entryKey e)

def nodeEntryCount {H : DigestHash O Digest} (T : TreeSpec H Val) (ℓ : Log O) : ℕ :=
  (ℓ.filter (fun e => decide (IsNodeEntry T e))).length

def commitTreeBody {H : DigestHash O Digest} (T : TreeSpec H Val) :
    (d : ℕ) → (BitPath d → Val) → PAlgo O (Oracles.Key O)
  | 0, W => pure ⟨T.leafIdx, T.encodeLeaf (W .nil)⟩
  | d + 1, W => do
      let resL ← commitTree T d (fun p => W (.cons false p))
      let resR ← commitTree T d (fun p => W (.cons true p))
      pure ⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩

def commitTreeRoot {H : DigestHash O Digest} (T : TreeSpec H Val) :
    (d : ℕ) → (BitPath d → Val) → PAlgo O Digest
  | 0, W => do
      let y ← PAlgo.call T.leafIdx (T.encodeLeaf (W .nil))
      pure (H.outDigest T.leafIdx T.leafIdx_hash y)
  | d + 1, W => do
      let resL ← commitTree T d (fun p => W (.cons false p))
      let resR ← commitTree T d (fun p => W (.cons true p))
      let y ← PAlgo.call T.nodeIdx (T.encodeNode (resL.1, resR.1))
      pure (H.outDigest T.nodeIdx T.nodeIdx_hash y)

theorem evalMean_commitTree_root {H : DigestHash O Digest} (T : TreeSpec H Val)
    (d : ℕ) (W : BitPath d → Val) (ℓ : Log O) (f : Log O → Digest → ℝ) :
    evalMean (commitTree T d W) ℓ (fun ℓ' r => f ℓ' r.1) =
      evalMean (commitTreeRoot T d W) ℓ f := by
  cases d <;> simp [commitTree, commitTreeRoot, evalMean.bind_eq]

theorem evalMean_commitTreeRoot_eq_body {H : DigestHash O Digest} (T : TreeSpec H Val)
    (d : ℕ) (W : BitPath d → Val) (ℓ : Log O) (f : Log O → Digest → ℝ) :
    evalMean (commitTreeRoot T d W) ℓ f =
      evalMean (commitTreeBody T d W) ℓ (fun ℓ_b k_top =>
        if hi : H.IsHash k_top.1 then
          evalMean (PAlgo.call k_top.1 k_top.2) ℓ_b (fun ℓ' y => f ℓ' (H.outDigest k_top.1 hi y))
        else 0) := by
  cases d with
  | zero => simp [commitTreeRoot, commitTreeBody, T.leafIdx_hash]
  | succ _ => simp [commitTreeRoot, commitTreeBody, evalMean.bind_eq, T.nodeIdx_hash]

private theorem everyLeaf_true {α : Type} (p : PAlgo O α) (ℓ : Log O) :
    EveryLeaf p ℓ (fun _ _ => True) := by
  induction p generalizing ℓ with
  | pure _ => trivial
  | sample _ _ ih => exact fun b _ => ih b ℓ
  | query i x _ ih =>
      simp only [EveryLeaf]; cases Log.lookup ℓ i x with
      | some y => exact ih y ℓ
      | none => exact fun y _ => ih y _

private theorem evalMean_congr_everyLeaf {α : Type} {p : PAlgo O α} {ℓ : Log O}
    {P : Log O → α → Prop} (hp : EveryLeaf p ℓ P) {f g : Log O → α → ℝ}
    (h : ∀ ℓ' a, P ℓ' a → f ℓ' a = g ℓ' a) :
    evalMean p ℓ f = evalMean p ℓ g :=
  le_antisymm (EveryLeaf.evalMean_mono hp fun ℓ' a ha => (h ℓ' a ha).le)
    (EveryLeaf.evalMean_mono hp fun ℓ' a ha => (h ℓ' a ha).ge)

private theorem two_pow_sub_one_add (d : ℕ) : 2 ^ d - 1 + (2 ^ d - 1) + 1 = 2 ^ (d + 1) - 1 := by
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, mul_two]
  omega

private theorem evalMean_finset_sum {α ι : Type} (p : PAlgo O α) (ℓ : Log O)
    (S : Finset ι) (f : ι → Log O → α → ℝ) :
    ∑ i ∈ S, evalMean p ℓ (f i) = evalMean p ℓ (fun ℓ' a => ∑ i ∈ S, f i ℓ' a) := by
  induction S using Finset.induction_on with
  | empty => simp [evalMean.const]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← evalMean.add]
      exact evalMean.congr p ℓ fun ℓ' x => (Finset.sum_insert (f := fun i => f i ℓ' x) ha).symm


private theorem leafKeys_sub_left {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} (W : BitPath (d + 1) → Val) :
    leafKeys T (fun p => W (.cons false p)) ⊆ leafKeys T W := by
  intro k hk; simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with ⟨p, rfl⟩; exact ⟨.cons false p, rfl⟩

private theorem leafKeys_sub_right {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} (W : BitPath (d + 1) → Val) :
    leafKeys T (fun p => W (.cons true p)) ⊆ leafKeys T W := by
  intro k hk; simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with ⟨p, rfl⟩; exact ⟨.cons true p, rfl⟩

theorem unopenedLeafKeys_subset_leafKeys {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} (S : BitPath d → Prop) (W : BitPath d → Val) :
    unopenedLeafKeys T S W ⊆ leafKeys T W := by
  intro k hk
  simp only [unopenedLeafKeys, leafKeys, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hk ⊢
  rcases hk with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩

theorem mem_leafKeys_fst {H : DigestHash O Digest} {T : TreeSpec H Val}
    {d : ℕ} {W : BitPath d → Val} {k : Oracles.Key O} (h : k ∈ leafKeys T W) :
    k.1 = T.leafIdx := by
  simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at h
  rcases h with ⟨_, hp⟩; exact (congrArg Sigma.fst hp).symm

private theorem mem_leafKeys_idx {H : DigestHash O Digest} {T : TreeSpec H Val}
    {d : ℕ} {W : BitPath d → Val} {e : Entry O} (h : Log.entryKey e ∈ leafKeys T W) :
    e.idx = T.leafIdx :=
  mem_leafKeys_fst h

private theorem leafKeys_disjoint_LR {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} {W : BitPath (d + 1) → Val} (hinj : Function.Injective W) :
    Disjoint (leafKeys T (fun p => W (.cons false p))) (leafKeys T (fun p => W (.cons true p))) := by
  rw [Finset.disjoint_left]; intro k hL hR
  simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at hL hR
  rcases hL with ⟨_, rfl⟩; rcases hR with ⟨_, heq⟩
  cases hinj (T.encodeLeaf_inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2))

private theorem treeSuffix_combine {H : DigestHash O Digest} (T : TreeSpec H Val)
    {d : ℕ} {W : BitPath (d + 1) → Val} {sufL sufR : Log O}
    (hEL : ∀ e ∈ sufL, Log.entryKey e ∈ leafKeys T (fun p => W (.cons false p)) ∨ IsNodeEntry T e)
    (hER : ∀ e ∈ sufR, Log.entryKey e ∈ leafKeys T (fun p => W (.cons true p)) ∨ IsNodeEntry T e) :
    ∀ e ∈ sufL ++ sufR, Log.entryKey e ∈ leafKeys T W ∨ IsNodeEntry T e := fun e he => by
  rcases List.mem_append.mp he with hL | hR
  · exact (hEL e hL).imp (fun hl => leafKeys_sub_left T W hl) id
  · exact (hER e hR).imp (fun hl => leafKeys_sub_right T W hl) id

private theorem inj_left {d : ℕ} {W : BitPath (d + 1) → Val} (hinj : Function.Injective W) :
    Function.Injective (fun p => W (.cons false p)) := fun _ _ h => by have := hinj h; cases this; rfl

private theorem inj_right {d : ℕ} {W : BitPath (d + 1) → Val} (hinj : Function.Injective W) :
    Function.Injective (fun p => W (.cons true p)) := fun _ _ h => by have := hinj h; cases this; rfl

private theorem hashCount_append (H : DigestHash O Digest) (ℓ₁ ℓ₂ : Log O) :
    hashCount H (ℓ₁ ++ ℓ₂) = hashCount H ℓ₁ + hashCount H ℓ₂ := by simp [hashCount]

private theorem otherCount_append (H : DigestHash O Digest) (ℓ₁ ℓ₂ : Log O) :
    otherCount H (ℓ₁ ++ ℓ₂) = otherCount H ℓ₁ + otherCount H ℓ₂ := by simp [otherCount]

private theorem nodeEntryCount_append {H : DigestHash O Digest} (T : TreeSpec H Val)
    (ℓ₁ ℓ₂ : Log O) :
    nodeEntryCount T (ℓ₁ ++ ℓ₂) = nodeEntryCount T ℓ₁ + nodeEntryCount T ℓ₂ := by
  simp [nodeEntryCount]

private theorem commitTreeBody_everyLeaf_isHash {H : DigestHash O Digest} (T : TreeSpec H Val)
    (d : ℕ) (W : BitPath d → Val) (ℓ : Log O) :
    EveryLeaf (commitTreeBody T d W) ℓ (fun _ k_top => H.IsHash k_top.1) := by
  cases d with
  | zero => exact T.leafIdx_hash
  | succ _ =>
      unfold commitTreeBody
      exact EveryLeaf.bind (everyLeaf_true _ _) fun _ _ _ =>
        EveryLeaf.bind (everyLeaf_true _ _) fun _ _ _ => T.nodeIdx_hash

theorem commitTree_everyLeaf_shape {H : DigestHash O Digest} (T : TreeSpec H Val)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) (W : BitPath d → Val) (ℓ : Log O) :
    EveryLeaf (commitTree T d W) ℓ (fun ℓ' _ =>
      ∃ suf, ℓ' = ℓ ++ suf ∧
        (∀ e ∈ suf, Log.entryKey e ∈ leafKeys T W ∨ IsNodeEntry T e) ∧
        hashCount H suf ≤ 2 ^ (d + 1) - 1 ∧
        otherCount H suf = 0 ∧
        nodeEntryCount T suf ≤ 2 ^ d - 1) := by
  induction d generalizing ℓ with
  | zero =>
      unfold commitTree PAlgo.call; simp only [Bind.bind, PAlgo.bind, EveryLeaf]
      cases Log.lookup ℓ T.leafIdx (T.encodeLeaf (W .nil)) with
      | some _ =>
          exact ⟨[], by simp, (fun _ h => by cases h), by simp [hashCount], by simp [otherCount],
            by simp [nodeEntryCount]⟩
      | none =>
          intro y _
          refine ⟨[Entry.mk T.leafIdx (T.encodeLeaf (W .nil)) y], rfl, ?_,
            by simp [hashCount, T.leafIdx_hash], by simp [otherCount, T.leafIdx_hash], ?_⟩
          · intro e he; simp only [List.mem_singleton] at he; subst he; left; simp [leafKeys, Log.entryKey]
          · have hnot : ¬ IsNodeEntry T (Entry.mk T.leafIdx (T.encodeLeaf (W .nil)) y) := by
              rintro ⟨hL, hR, heq⟩; exact hsep (W .nil) hL hR heq
            simp [nodeEntryCount, hnot]
  | succ d ih =>
      unfold commitTree
      refine EveryLeaf.bind (ih (fun p => W (.cons false p)) ℓ) fun ℓ₁ resL ⟨sufL, hℓ₁, hEL, hHL, hOL, hNL⟩ => ?_
      refine EveryLeaf.bind (ih (fun p => W (.cons true p)) ℓ₁) fun ℓ₂ resR ⟨sufR, hℓ₂, hER, hHR, hOR, hNR⟩ => ?_
      unfold PAlgo.call; simp only [Bind.bind, PAlgo.bind, EveryLeaf]
      have hpow := two_pow_sub_one_add (d + 1)
      have hpowN := two_pow_sub_one_add d
      have hcomb := treeSuffix_combine T hEL hER
      cases Log.lookup ℓ₂ T.nodeIdx (T.encodeNode (resL.1, resR.1)) with
      | some _ =>
          exact ⟨sufL ++ sufR, by simp [hℓ₂, hℓ₁, List.append_assoc], hcomb,
            by rw [hashCount_append]; omega, by rw [otherCount_append]; omega,
            by rw [nodeEntryCount_append]; omega⟩
      | none =>
          intro y _
          refine ⟨sufL ++ sufR ++ [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y],
            by simp [Log.snoc, hℓ₂, hℓ₁, List.append_assoc], ?_, ?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_append.mp he with hLR | htop
            · exact hcomb e hLR
            · simp only [List.mem_singleton] at htop; subst htop; exact Or.inr ⟨resL.1, resR.1, rfl⟩
          · rw [hashCount_append, hashCount_append]
            have ht : hashCount H [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y] = 1 := by
              simp [hashCount, T.nodeIdx_hash]
            omega
          · rw [otherCount_append, otherCount_append]
            have ht : otherCount H [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y] = 0 := by
              simp [otherCount, T.nodeIdx_hash]
            omega
          · rw [nodeEntryCount_append, nodeEntryCount_append]
            have hyes : IsNodeEntry T (Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y) := ⟨resL.1, resR.1, rfl⟩
            have ht : nodeEntryCount T [Entry.mk T.nodeIdx (T.encodeNode (resL.1, resR.1)) y] = 1 := by
              simp [nodeEntryCount, hyes]
            omega

private theorem seen_card_le_hashOnly (H : DigestHash O Digest) {hMax : ℕ}
    (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (ℓ : Log O) (hzero : otherCount H ℓ = 0) :
    (seen H ℓ).card ≤ (hMax + 1) * hashCount H ℓ := by
  induction ℓ with
  | nil => simp [seen, hashCount]
  | cons e rest ih =>
      have hi : H.IsHash e.idx := by
        by_contra hnot
        have : otherCount H (e :: rest) = otherCount H rest + 1 := by simp [otherCount, hnot]
        omega
      have hrest0 : otherCount H rest = 0 := by
        have : otherCount H (e :: rest) = otherCount H rest := by simp [otherCount, hi]
        omega
      have he : (entryDigests H e).card ≤ hMax + 1 := by
        simp only [entryDigests, hi, ↓reduceDIte]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hHash e.idx hi e.input) 1)
      have hhc : hashCount H (e :: rest) = hashCount H rest + 1 := by simp [hashCount, hi]
      have hu := Finset.card_union_le (entryDigests H e) (seen H rest)
      have hrec := ih hrest0
      change (entryDigests H e ∪ seen H rest).card ≤ _
      rw [hhc]; nlinarith

private theorem totalDrift_hashOnly_le (H : DigestHash O Digest) {hMax : ℕ}
    (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (ℓ : Log O) (hzero : otherCount H ℓ = 0) :
    totalDrift (hashDrift H) ℓ ≤
      (((hMax : ℝ) + 1) * ((hashCount H ℓ : ℝ) * ((hashCount H ℓ : ℝ) + 1) / 2)) * H.pMax := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [totalDrift, totalDriftFrom, hashCount]
  | append_singleton pref e ih =>
      rcases e with ⟨idx, inp, out⟩
      have hsnoc : pref ++ [Entry.mk idx inp out] = Log.snoc pref idx inp out := rfl
      rw [hsnoc] at hzero ⊢
      have hother_split := otherCount_snoc H pref idx inp out
      have hi : H.IsHash idx := by
        by_contra hnot; simp [hnot] at hother_split; omega
      have hpref0 : otherCount H pref = 0 := by simp [hi] at hother_split; omega
      have hhc : hashCount H (Log.snoc pref idx inp out) = hashCount H pref + 1 := by
        simp [hashCount_snoc, hi]
      rw [totalDrift_snoc, hhc]
      have hseen : ((seen H pref).card : ℝ) ≤ ((hMax : ℝ) + 1) * (hashCount H pref : ℝ) := by
        exact_mod_cast seen_card_le_hashOnly H hHash pref hpref0
      have hstep_card : ((seen H pref ∪ H.refs idx inp).card : ℝ) ≤
          ((hMax : ℝ) + 1) * ((hashCount H pref : ℝ) + 1) := by
        have hu : ((seen H pref ∪ H.refs idx inp).card : ℝ) ≤
            ((seen H pref).card : ℝ) + ((H.refs idx inp).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        have hr : ((H.refs idx inp).card : ℝ) ≤ (hMax : ℝ) := by exact_mod_cast hHash idx hi inp
        linarith
      have hstep : hashDrift H idx pref inp ≤
          (((hMax : ℝ) + 1) * ((hashCount H pref : ℝ) + 1)) * H.pMax := by
        simpa [hashDrift, hi] using mul_le_mul_of_nonneg_right hstep_card H.pMax_nonneg
      have hrec := ih hpref0
      push_cast; linarith

theorem commitTree_not_clean_le {H : DigestHash O Digest} (T : TreeSpec H Val)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) (W : BitPath d → Val) :
    evalProb (commitTree T d W) [] (fun ℓ' _ => ¬ Clean H ℓ') ≤ treeCleanErr H hMax d := by
  refine (evalProb_not_clean_le H (commitTree T d W)).trans ?_
  calc
    evalMean (commitTree T d W) [] (fun ℓ' _ => totalDrift (hashDrift H) ℓ')
      ≤ evalMean (commitTree T d W) [] (fun _ _ => treeCleanErr H hMax d) := by
        refine EveryLeaf.evalMean_mono (commitTree_everyLeaf_shape T hsep d W []) fun ℓ' _ ⟨suf, hℓ', _, hH, hO, _⟩ => ?_
        rw [List.nil_append] at hℓ'; rw [hℓ']
        refine (totalDrift_hashOnly_le H hHash suf hO).trans ?_
        unfold treeCleanErr
        have h1 : (hashCount H suf : ℝ) ≤ ((2 ^ (d + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hH
        have h2 : (hashCount H suf : ℝ) + 1 ≤ ((2 ^ (d + 1) : ℕ) : ℝ) := by
          have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
          have : hashCount H suf + 1 ≤ 2 ^ (d + 1) := by omega
          exact_mod_cast this
        have hprod : (hashCount H suf : ℝ) * ((hashCount H suf : ℝ) + 1) / 2 ≤
            ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * ((2 ^ (d + 1) : ℕ) : ℝ) / 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (hashCount H suf)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (by positivity)) H.pMax_nonneg
    _ = treeCleanErr H hMax d := evalMean.const _ _ _

private theorem disjoint_leafKeys_of_treeSuffix {H : DigestHash O Digest} (T : TreeSpec H Val)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    {d : ℕ} {W : BitPath (d + 1) → Val} (hinj : Function.Injective W)
    {ℓ sufL : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ))
    (hEL : ∀ e ∈ sufL, Log.entryKey e ∈ leafKeys T (fun p => W (.cons false p)) ∨ IsNodeEntry T e) :
    Disjoint (leafKeys T (fun p => W (.cons true p))) (Log.keysOf (ℓ ++ sufL)) := by
  rw [Log.keysOf_append, Finset.disjoint_union_right]
  refine ⟨Finset.disjoint_of_subset_left (leafKeys_sub_right T W) hdisj,
    Finset.disjoint_right.mpr fun k hk hmemR => ?_⟩
  simp only [Log.keysOf, List.mem_toFinset, List.mem_map] at hk
  rcases hk with ⟨e, he, rfl⟩
  rcases hEL e he with hL | ⟨h1, h2, hnode⟩
  · exact Finset.disjoint_left.mp (leafKeys_disjoint_LR T hinj) hL hmemR
  · simp only [leafKeys, Finset.mem_image, Finset.mem_univ, true_and] at hmemR
    rcases hmemR with ⟨p, hp⟩
    exact hsep (W (.cons true p)) h1 h2 (hp.trans hnode)

private theorem commitTree_clean_no_ref_root {H : DigestHash O Digest} (T : TreeSpec H Val)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ)) :
    EveryLeaf (commitTree T d W) ℓ (fun ℓ' res =>
      Clean H ℓ' → ∀ e ∈ ℓ', res.1 ∉ H.refs e.idx e.input) := by
  induction d generalizing ℓ with
  | zero =>
      have hnot : (⟨T.leafIdx, T.encodeLeaf (W .nil)⟩ : Oracles.Key O) ∉ Log.keysOf ℓ :=
        Finset.disjoint_left.mp hdisj (by simp [leafKeys])
      have hfresh : Log.lookup ℓ T.leafIdx (T.encodeLeaf (W .nil)) = none :=
        (Log.lookup_eq_none_iff_not_mem_keys ℓ _ _).mpr hnot
      unfold commitTree PAlgo.call
      simp only [Bind.bind, PAlgo.bind, EveryLeaf, hfresh]
      intro y _ hcl e he
      have hnh := ((clean_snoc H ℓ _ _ y).mp hcl).2 T.leafIdx_hash
      simp only [Log.snoc, List.mem_append, List.mem_singleton] at he
      rcases he with hℓ | rfl
      · intro href
        exact hnh (Finset.mem_union_left _
          ((mem_seen_iff H ℓ _).mpr ⟨e, hℓ, refs_subset_entryDigests H e href⟩))
      · intro href; exact hnh (Finset.mem_union_right _ href)
  | succ d ih =>
      unfold commitTree
      refine EveryLeaf.bind (commitTree_everyLeaf_shape T hsep d (fun p => W (.cons false p)) ℓ)
        fun ℓ₁ resL ⟨sufL, hℓ₁, hEL, _, _, _⟩ => ?_
      have hdisjR : Disjoint (leafKeys T (fun p => W (.cons true p))) (Log.keysOf ℓ₁) := by
        rw [hℓ₁]; exact disjoint_leafKeys_of_treeSuffix T hsep hinj hdisj hEL
      refine EveryLeaf.bind (ih (inj_right hinj) hdisjR) fun ℓ₂ resR hnoRefR => ?_
      unfold PAlgo.call
      simp only [Bind.bind, PAlgo.bind, EveryLeaf]
      cases hlook : Log.lookup ℓ₂ T.nodeIdx (T.encodeNode (resL.1, resR.1)) with
      | some _ =>
          intro hcl; exfalso
          exact hnoRefR hcl _ (Log.lookup_eq_some_mem hlook) (T.node_refs resL.1 resR.1).2
      | none =>
          intro y _ hcl e he
          have hnh := ((clean_snoc H ℓ₂ _ _ y).mp hcl).2 T.nodeIdx_hash
          simp only [Log.snoc, List.mem_append, List.mem_singleton] at he
          rcases he with h₂ | rfl
          · intro href
            exact hnh (Finset.mem_union_left _
              ((mem_seen_iff H ℓ₂ _).mpr ⟨e, h₂, refs_subset_entryDigests H e href⟩))
          · intro href; exact hnh (Finset.mem_union_right _ href)

private theorem commitTreeBody_clean_fresh {H : DigestHash O Digest} (T : TreeSpec H Val)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ)) :
    EveryLeaf (commitTreeBody T d W) ℓ (fun ℓ_b k_top => Clean H ℓ_b → k_top ∉ Log.keysOf ℓ_b) := by
  cases d with
  | zero => intro _; exact Finset.disjoint_left.mp hdisj (by simp [leafKeys])
  | succ d =>
      unfold commitTreeBody
      refine EveryLeaf.bind (commitTree_everyLeaf_shape T hsep d (fun p => W (.cons false p)) ℓ)
        fun ℓ₁ resL ⟨sufL, hℓ₁, hEL, _, _, _⟩ => ?_
      have hdisjR : Disjoint (leafKeys T (fun p => W (.cons true p))) (Log.keysOf ℓ₁) := by
        rw [hℓ₁]; exact disjoint_leafKeys_of_treeSuffix T hsep hinj hdisj hEL
      refine EveryLeaf.bind (commitTree_clean_no_ref_root T hsep d (inj_right hinj) hdisjR)
        fun ℓ₂ resR hnoRefR hcl hmem => ?_
      simp only [Log.keysOf, List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨⟨idx, inp, out⟩, he, hkey⟩
      simp only [Log.entryKey, Sigma.mk.inj_iff] at hkey
      rcases hkey with ⟨rfl, hinp⟩; cases eq_of_heq hinp
      exact hnoRefR hcl _ he (T.node_refs resL.1 resR.1).2

theorem commitTree_clean_root_prob_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ)) (h₀ : Digest) :
    evalProb (commitTree T d W) ℓ (fun ℓ' r => Clean H ℓ' ∧ r.1 = h₀) ≤ H.pMax := by
  have hrew : evalProb (commitTree T d W) ℓ (fun ℓ' r => Clean H ℓ' ∧ r.1 = h₀) =
      evalMean (commitTreeRoot T d W) ℓ (fun ℓ' h => if Clean H ℓ' ∧ h = h₀ then (1 : ℝ) else 0) := by
    rw [← evalMean_commitTree_root]
    exact evalMean.congr _ _ fun _ _ => by congr
  rw [hrew, evalMean_commitTreeRoot_eq_body]
  calc
    _ ≤ evalMean (commitTreeBody T d W) ℓ (fun _ _ => H.pMax) := by
        refine EveryLeaf.evalMean_mono
          (EveryLeaf.and (commitTreeBody_everyLeaf_isHash T d W ℓ)
            (commitTreeBody_clean_fresh T hsep d hinj hdisj)) fun ℓ_b k_top ⟨hi, hfresh⟩ => ?_
        simp only [hi, ↓reduceDIte]
        by_cases hcl : Clean H ℓ_b
        · have hlook : Log.lookup ℓ_b k_top.1 k_top.2 = none :=
            (Log.lookup_eq_none_iff_not_mem_keys ℓ_b _ _).mpr (hfresh hcl)
          unfold PAlgo.call; simp only [evalMean, hlook]
          calc
            (O.dist k_top.1 k_top.2).mean (fun y =>
                if Clean H (Log.snoc ℓ_b k_top.1 k_top.2 y) ∧ H.outDigest k_top.1 hi y = h₀
                then (1 : ℝ) else 0)
              ≤ (O.dist k_top.1 k_top.2).mean (fun y =>
                  if H.outDigest k_top.1 hi y = h₀ then (1 : ℝ) else 0) :=
                (O.dist k_top.1 k_top.2).mean_mono fun y _ => by
                  by_cases h1 : H.outDigest k_top.1 hi y = h₀ <;>
                    by_cases h2 : Clean H (Log.snoc ℓ_b k_top.1 k_top.2 y) <;> simp [h1, h2]
            _ = digestDraw.prob (fun h => h = h₀) := by
                unfold Draw.prob
                exact huni.out_law k_top.1 hi k_top.2 (fun h => if h = h₀ then (1 : ℝ) else 0)
            _ ≤ H.pMax := huni.prob_eq_le k_top.1 hi k_top.2 h₀
        · unfold PAlgo.call; simp only [evalMean]
          cases Log.lookup ℓ_b k_top.1 k_top.2 with
          | some _ => simp [hcl, H.pMax_nonneg]
          | none =>
              have h0 : (O.dist k_top.1 k_top.2).mean (fun y =>
                  if Clean H (Log.snoc ℓ_b k_top.1 k_top.2 y) ∧ H.outDigest k_top.1 hi y = h₀
                  then (1 : ℝ) else 0) = 0 := by
                refine ((O.dist k_top.1 k_top.2).mean_congr fun y _ => ?_).trans
                  ((O.dist k_top.1 k_top.2).mean_const 0)
                have hn : ¬ Clean H (Log.snoc ℓ_b k_top.1 k_top.2 y) := fun h =>
                  hcl ((clean_snoc H ℓ_b k_top.1 k_top.2 y).mp h).1
                simp [hn]
              rw [h0]; exact H.pMax_nonneg
    _ = H.pMax := evalMean.const _ _ _

private theorem commitTree_clean_top_match_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ))
    (hL : Digest) (k : Oracles.Key O) :
    evalProb (commitTree T d W) ℓ
      (fun ℓ' resR => Clean H ℓ' ∧ k = ⟨T.nodeIdx, T.encodeNode (hL, resR.1)⟩) ≤
      if IsNodeKey T k then H.pMax else 0 := by
  by_cases hknode : IsNodeKey T k
  · simp only [hknode, ↓reduceIte]
    rcases hknode with ⟨hL₀, hR₀, hk_eq⟩
    refine (evalMean.mono _ _ fun ℓ' resR => ?_).trans
      (commitTree_clean_root_prob_le T huni hsep d hinj hdisj hR₀)
    by_cases h1 : Clean H ℓ' ∧ k = ⟨T.nodeIdx, T.encodeNode (hL, resR.1)⟩
    · have heq : resR.1 = hR₀ :=
        (Prod.mk.inj (T.encodeNode_inj (eq_of_heq (Sigma.mk.inj_iff.mp (hk_eq.symm.trans h1.2)).2))).2.symm
      simp [h1, heq]
    · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [hknode, ↓reduceIte]
    refine (evalMean.congr _ _ fun ℓ' resR => ?_).trans_le (evalMean.const _ _ 0).le
    have hne : k ≠ ⟨T.nodeIdx, T.encodeNode (hL, resR.1)⟩ := fun h => hknode ⟨hL, resR.1, h⟩
    simp [hne]

private theorem commitTree_LR_nonleaf_hit_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath (d + 1) → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ))
    {k : Oracles.Key O} (hk : k ∉ leafKeys T W)
    (ih : ∀ (W' : BitPath d → Val), Function.Injective W' →
      ∀ (ℓ' : Log O), Disjoint (leafKeys T W') (Log.keysOf ℓ') → k ∉ leafKeys T W' →
      evalProb (commitTree T d W') ℓ' (fun ℓ'' _ => Clean H ℓ'' ∧ k ∈ Log.keysOf ℓ'' \ Log.keysOf ℓ') ≤
        if IsNodeKey T k then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0) :
    evalProb (commitTree T d (fun p => W (.cons false p))) ℓ
      (fun ℓ₁ _ => Clean H ℓ₁ ∧ k ∈ Log.keysOf ℓ₁ \ Log.keysOf ℓ) +
    evalMean (commitTree T d (fun p => W (.cons false p))) ℓ (fun ℓ₁ resL =>
      evalProb (commitTree T d (fun p => W (.cons true p))) ℓ₁
        (fun ℓ₂ _ => Clean H ℓ₂ ∧ k ∈ Log.keysOf ℓ₂ \ Log.keysOf ℓ₁) +
      evalProb (commitTree T d (fun p => W (.cons true p))) ℓ₁
        (fun ℓ₂ resR => Clean H ℓ₂ ∧ k = ⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩)) ≤
    if IsNodeKey T k then ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * H.pMax else 0 := by
  have hkL : k ∉ leafKeys T (fun p => W (.cons false p)) := fun h => hk (leafKeys_sub_left T W h)
  have hkR : k ∉ leafKeys T (fun p => W (.cons true p)) := fun h => hk (leafKeys_sub_right T W h)
  have hdisjL := Finset.disjoint_of_subset_left (leafKeys_sub_left T W) hdisj
  have hL_bound := ih _ (inj_left hinj) ℓ hdisjL hkL
  have hR_bound : evalMean (commitTree T d (fun p => W (.cons false p))) ℓ (fun ℓ₁ resL =>
        evalProb (commitTree T d (fun p => W (.cons true p))) ℓ₁
          (fun ℓ₂ _ => Clean H ℓ₂ ∧ k ∈ Log.keysOf ℓ₂ \ Log.keysOf ℓ₁) +
        evalProb (commitTree T d (fun p => W (.cons true p))) ℓ₁
          (fun ℓ₂ resR => Clean H ℓ₂ ∧ k = ⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩)) ≤
      (if IsNodeKey T k then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0) +
      (if IsNodeKey T k then H.pMax else 0) := by
    refine (EveryLeaf.evalMean_mono (commitTree_everyLeaf_shape T hsep d (fun p => W (.cons false p)) ℓ)
      fun ℓ₁ resL ⟨sufL, hℓ₁, hEL, _, _, _⟩ => ?_).trans (evalMean.const _ _ _).le
    have hdisjR : Disjoint (leafKeys T (fun p => W (.cons true p))) (Log.keysOf ℓ₁) := by
      rw [hℓ₁]; exact disjoint_leafKeys_of_treeSuffix T hsep hinj hdisj hEL
    linarith [ih _ (inj_right hinj) ℓ₁ hdisjR hkR,
      commitTree_clean_top_match_le T huni hsep d (inj_right hinj) hdisjR resL.1 k]
  by_cases hknode : IsNodeKey T k
  · simp only [hknode, ↓reduceIte] at hL_bound hR_bound ⊢
    have hcast : ((2 ^ (d + 1) - 1 : ℕ) : ℝ) =
        ((2 ^ d - 1 : ℕ) : ℝ) + ((2 ^ d - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (two_pow_sub_one_add d).symm
    rw [hcast]; linarith
  · simp only [hknode, ↓reduceIte] at hL_bound hR_bound ⊢; linarith

private theorem clean_sdiff_split {H : DigestHash O Digest} {ℓ ℓ₁ sufR : Log O}
    {k k_top : Oracles.Key O} (hcl : Clean H (ℓ₁ ++ sufR))
    (hmem : k ∈ insert k_top (Log.keysOf (ℓ₁ ++ sufR))) (hnot : k ∉ Log.keysOf ℓ) :
    (Clean H ℓ₁ ∧ k ∈ Log.keysOf ℓ₁ \ Log.keysOf ℓ) ∨
    (Clean H (ℓ₁ ++ sufR) ∧ k ∈ Log.keysOf (ℓ₁ ++ sufR) \ Log.keysOf ℓ₁) ∨
    (Clean H (ℓ₁ ++ sufR) ∧ k = k_top) := by
  have hcl₁ : Clean H ℓ₁ := ((cleanFrom_append H [] ℓ₁ sufR).mp (by simpa [Clean] using hcl)).1
  rcases Finset.mem_insert.mp hmem with htop | h2
  · exact Or.inr (Or.inr ⟨hcl, htop⟩)
  · by_cases h1 : k ∈ Log.keysOf ℓ₁
    · exact Or.inl ⟨hcl₁, Finset.mem_sdiff.mpr ⟨h1, hnot⟩⟩
    · exact Or.inr (Or.inl ⟨hcl, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩)

private theorem ite_le_of_or3 {P Q₁ Q₂ Q₃ : Prop}
    {dP : Decidable P} {dQ₁ : Decidable Q₁} {dQ₂ : Decidable Q₂} {dQ₃ : Decidable Q₃}
    (h : P → Q₁ ∨ Q₂ ∨ Q₃) :
    (@ite ℝ P dP 1 0) ≤
      (@ite ℝ Q₁ dQ₁ 1 0) + ((@ite ℝ Q₂ dQ₂ 1 0) + (@ite ℝ Q₃ dQ₃ 1 0)) := by
  by_cases hp : P
  · rcases h hp with h1 | h2 | h3 <;>
      by_cases hq1 : Q₁ <;> by_cases hq2 : Q₂ <;> by_cases hq3 : Q₃ <;> simp [*]
  · by_cases hq1 : Q₁ <;> by_cases hq2 : Q₂ <;> by_cases hq3 : Q₃ <;>
      simp only [hp, hq1, hq2, hq3, ↓reduceIte] <;> norm_num

theorem commitTree_clean_nonleaf_hit_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    {ℓ : Log O} (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ))
    {k : Oracles.Key O} (hk : k ∉ leafKeys T W) :
    evalProb (commitTree T d W) ℓ
      (fun ℓ' _ => Clean H ℓ' ∧ k ∈ Log.keysOf ℓ' \ Log.keysOf ℓ) ≤
      if IsNodeKey T k then ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax else 0 := by
  induction d generalizing ℓ with
  | zero =>
      simp only [pow_zero, Nat.sub_self, Nat.cast_zero, zero_mul, ite_self]
      refine (EveryLeaf.evalMean_mono (commitTree_everyLeaf_shape T hsep 0 W ℓ)
        (g := fun _ _ => 0) fun ℓ' _ ⟨suf, hℓ', hE, _, _, hN⟩ => ?_).trans (evalMean.const _ _ 0).le
      by_cases hmem : k ∈ Log.keysOf ℓ' \ Log.keysOf ℓ
      · exfalso; rcases Finset.mem_sdiff.mp hmem with ⟨h1, h2⟩
        rw [hℓ', Log.keysOf_append, Finset.mem_union] at h1
        rcases h1 with hℓm | hsuf
        · exact h2 hℓm
        · simp only [Log.keysOf, List.mem_toFinset, List.mem_map] at hsuf
          rcases hsuf with ⟨e, he, rfl⟩
          rcases hE e he with hl | hn
          · exact hk hl
          · have : 0 < nodeEntryCount T suf :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨he, decide_eq_true hn⟩)
            omega
      · simp [hmem]
  | succ d ih =>
      refine le_trans ?_ (commitTree_LR_nonleaf_hit_le T huni hsep d hinj hdisj hk fun _ hinj' _ hdisj' hk' => ih hinj' hdisj' hk')
      conv_lhs => unfold commitTree
      rw [evalProb_bind]; unfold evalProb; dsimp only; rw [← evalMean.add]
      refine evalMean.mono _ ℓ fun ℓ₁ resL => ?_
      rw [evalMean.bind_eq, ← evalMean.add,
        ← evalMean.const (commitTree T d (fun p => W (.cons true p))) ℓ₁
          (@ite ℝ (Clean H ℓ₁ ∧ k ∈ Log.keysOf ℓ₁ \ Log.keysOf ℓ) (Classical.propDecidable _) 1 0),
        ← evalMean.add]
      refine evalMean.mono_suffix _ ℓ₁ fun sufR resR => ?_
      unfold PAlgo.call; simp only [Bind.bind, PAlgo.bind, evalMean, evalMean.pure_eq]
      cases Log.lookup (ℓ₁ ++ sufR) T.nodeIdx (T.encodeNode (resL.1, resR.1)) with
      | some _ =>
          dsimp only
          exact ite_le_of_or3 fun hc => clean_sdiff_split
            (k_top := ⟨T.nodeIdx, T.encodeNode (resL.1, resR.1)⟩) hc.1
            (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hc.2).1) (Finset.mem_sdiff.mp hc.2).2
      | none =>
          dsimp only
          refine ((O.dist _ _).mean_mono fun y _ => ?_).trans ((O.dist _ _).mean_const _).le
          exact ite_le_of_or3 fun hc => clean_sdiff_split ((clean_snoc H _ _ _ y).mp hc.1).1
            (by have hm := (Finset.mem_sdiff.mp hc.2).1; rwa [Log.keysOf_snoc] at hm)
            (Finset.mem_sdiff.mp hc.2).2

theorem nodeEntryCount_le_freshCount {H : DigestHash O Digest} (T : TreeSpec H Val)
    (ℓ : Log O) : nodeEntryCount T ℓ ≤ Log.freshCount T.nodeIdx ℓ := by
  induction ℓ with
  | nil => simp [nodeEntryCount, Log.freshCount]
  | cons e rest ih =>
      unfold nodeEntryCount Log.freshCount at ih ⊢; simp only [List.filter_cons]
      by_cases hn : IsNodeEntry T e
      · rcases hn with ⟨hL, hR, hke⟩
        have hi : e.idx = T.nodeIdx := congrArg Sigma.fst hke
        simp [show IsNodeEntry T e from ⟨hL, hR, hke⟩, hi]; omega
      · by_cases hi : e.idx = T.nodeIdx <;> simp [hn, hi] <;> omega

/-- **Root-Hit Bound on Leaf-Disjoint Pre-Logs (`commitTree_root_in_set_le`).** -/
theorem commitTree_root_in_set_le {H : DigestHash O Digest} {digestDraw : Draw Digest}
    (T : TreeSpec H Val) (huni : UniformHash H digestDraw)
    {hMax : ℕ} (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hsep : ∀ v hL hR, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) ≠ ⟨T.nodeIdx, T.encodeNode (hL, hR)⟩)
    (d : ℕ) {W : BitPath d → Val} (hinj : Function.Injective W)
    (ℓ₀ : Log O) (hdisj : Disjoint (leafKeys T W) (Log.keysOf ℓ₀))
    (R_bad : Finset Digest) :
    evalProb (commitTree T d W) ℓ₀ (fun _ res => res.1 ∈ R_bad) ≤
      2 * treeCleanErr H hMax d +
      (R_bad.card : ℝ) * H.pMax +
      (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
  have hdisj0 : Disjoint (leafKeys T W) (Log.keysOf ([] : Log O)) := by simp [Log.keysOf]
  have hdec := (le_abs_self _).trans (evalMean_decouple (commitTree T d W)
    (fun _ res => @ite ℝ (res.1 ∈ R_bad) (Classical.propDecidable _) 1 0)
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num) ℓ₀)
  have hroot_empty : evalProb (commitTree T d W) [] (fun _ res => res.1 ∈ R_bad) ≤
      treeCleanErr H hMax d + (R_bad.card : ℝ) * H.pMax := by
    have hsplit : evalProb (commitTree T d W) [] (fun _ res => res.1 ∈ R_bad) ≤
        evalProb (commitTree T d W) [] (fun ℓ' _ => ¬ Clean H ℓ') +
        ∑ h₀ ∈ R_bad, evalProb (commitTree T d W) [] (fun ℓ' res => Clean H ℓ' ∧ res.1 = h₀) := by
      unfold evalProb; rw [evalMean_finset_sum, ← evalMean.add]
      refine evalMean.mono _ [] fun ℓ' res => ?_; dsimp only
      have hnn : 0 ≤ ∑ h₀ ∈ R_bad, @ite ℝ (Clean H ℓ' ∧ res.1 = h₀) (Classical.propDecidable _) 1 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      by_cases hcl : Clean H ℓ'
      · have hnot : (@ite ℝ (¬ Clean H ℓ') (Classical.propDecidable _) 1 0) = 0 := by simp [hcl]
        by_cases hmem : res.1 ∈ R_bad
        · have hle : (@ite ℝ (Clean H ℓ' ∧ res.1 = res.1) (Classical.propDecidable _) 1 0) ≤
              ∑ h₀ ∈ R_bad, @ite ℝ (Clean H ℓ' ∧ res.1 = h₀) (Classical.propDecidable _) 1 0 :=
            Finset.single_le_sum (f := fun h₀ => @ite ℝ (Clean H ℓ' ∧ res.1 = h₀) (Classical.propDecidable _) 1 0)
              (fun _ _ => by split_ifs <;> norm_num) hmem
          have hone : (@ite ℝ (Clean H ℓ' ∧ res.1 = res.1) (Classical.propDecidable _) 1 0) = 1 := by simp [hcl]
          have hlhs : (@ite ℝ (res.1 ∈ R_bad) (Classical.propDecidable _) 1 0) = 1 := by simp [hmem]
          linarith
        · have hlhs : (@ite ℝ (res.1 ∈ R_bad) (Classical.propDecidable _) 1 0) = 0 := by simp [hmem]
          linarith
      · have hnot : (@ite ℝ (¬ Clean H ℓ') (Classical.propDecidable _) 1 0) = 1 := by simp [hcl]
        have hlhs : (@ite ℝ (res.1 ∈ R_bad) (Classical.propDecidable _) 1 0) ≤ 1 := by split_ifs <;> norm_num
        linarith
    have hsum_le : ∑ h₀ ∈ R_bad, evalProb (commitTree T d W) [] (fun ℓ' res => Clean H ℓ' ∧ res.1 = h₀) ≤
        (R_bad.card : ℝ) * H.pMax := by
      calc _ ≤ ∑ _h₀ ∈ R_bad, H.pMax := Finset.sum_le_sum fun h₀ _ => commitTree_clean_root_prob_le T huni hsep d hinj hdisj0 h₀
        _ = (R_bad.card : ℝ) * H.pMax := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith [commitTree_not_clean_le T hHash hsep d W]
  have hcol_empty : evalProb (commitTree T d W) [] (fun ℓ_p _ => ¬ Disjoint (Log.keysOf ℓ_p) (Log.keysOf ℓ₀)) ≤
      treeCleanErr H hMax d + (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
    have hsplit : evalProb (commitTree T d W) [] (fun ℓ_p _ => ¬ Disjoint (Log.keysOf ℓ_p) (Log.keysOf ℓ₀)) ≤
        evalProb (commitTree T d W) [] (fun ℓ_p _ => ¬ Clean H ℓ_p) +
        evalMean (commitTree T d W) [] (fun ℓ_p _ => if Clean H ℓ_p then hitCount (Log.keysOf ℓ_p) ℓ₀ else 0) := by
      unfold evalProb; rw [← evalMean.add]; refine evalMean.mono _ [] fun ℓ_p _ => ?_
      by_cases hcl : Clean H ℓ_p
      · simp only [hcl, not_true_eq_false, ↓reduceIte, zero_add]; convert not_disjoint_le_hitCount (Log.keysOf ℓ_p) ℓ₀
      · simp only [hcl, not_false_eq_true, ↓reduceIte, add_zero]; split_ifs <;> norm_num
    have hhit_le : evalMean (commitTree T d W) [] (fun ℓ_p _ => if Clean H ℓ_p then hitCount (Log.keysOf ℓ_p) ℓ₀ else 0) ≤
        (nodeEntryCount T ℓ₀ : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * H.pMax := by
      clear hsplit hroot_empty hdec
      induction ℓ₀ with
      | nil => simp [hitCount, nodeEntryCount, evalMean.const]
      | cons e rest ih0 =>
          have hdisj_head : Log.entryKey e ∉ leafKeys T W := fun hmem =>
            Finset.disjoint_left.mp hdisj hmem (by simp [Log.keysOf])
          have hdisj_rest : Disjoint (leafKeys T W) (Log.keysOf rest) :=
            Finset.disjoint_of_subset_right (by intro k hk; simp [Log.keysOf] at hk ⊢; exact Or.inr hk) hdisj
          have hcons_eq : evalMean (commitTree T d W) [] (fun ℓ_p _ => if Clean H ℓ_p then hitCount (Log.keysOf ℓ_p) (e :: rest) else 0) =
              evalProb (commitTree T d W) [] (fun ℓ_p _ => Clean H ℓ_p ∧ Log.entryKey e ∈ Log.keysOf ℓ_p \ Log.keysOf ([] : Log O)) +
              evalMean (commitTree T d W) [] (fun ℓ_p _ => if Clean H ℓ_p then hitCount (Log.keysOf ℓ_p) rest else 0) := by
            unfold evalProb; rw [← evalMean.add]
            refine evalMean.congr _ [] fun ℓ_p _ => by
              by_cases hcl : Clean H ℓ_p
              · by_cases he : Log.entryKey e ∈ Log.keysOf ℓ_p <;> simp [hcl, hitCount, Log.keysOf]
              · simp [hcl]
          have hnc : (nodeEntryCount T (e :: rest) : ℝ) =
              (if IsNodeKey T (Log.entryKey e) then (1 : ℝ) else 0) + (nodeEntryCount T rest : ℝ) := by
            unfold nodeEntryCount IsNodeEntry; simp only [List.filter_cons]
            by_cases hn : IsNodeKey T (Log.entryKey e) <;> simp [hn]; ring
          have hhead := commitTree_clean_nonleaf_hit_le T huni hsep d hinj hdisj0 hdisj_head
          rw [hcons_eq, hnc]; have := ih0 hdisj_rest
          by_cases hn : IsNodeKey T (Log.entryKey e) <;> simp only [hn, ↓reduceIte] at hhead ⊢ <;> linarith
    linarith [commitTree_not_clean_le T hHash hsep d W]
  change evalMean (commitTree T d W) ℓ₀ _ ≤ _
  linarith [show evalProb (commitTree T d W) [] (fun _ res => res.1 ∈ R_bad) =
    evalMean (commitTree T d W) [] (fun _ res => @ite ℝ (res.1 ∈ R_bad) (Classical.propDecidable _) 1 0) from rfl]

end
end Merkle
end Drift.Core
