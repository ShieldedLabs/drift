import Drift.Core.Spec.Merkle
import Drift.Core.Drift

/-!
# Hash Cleanliness & Binary Merkle Commitments (`Drift.Core.Merkle`)

Proves:
1. **Tight two-variable `BadCom` & `CleanSeed` bounds (`evalProb_not_clean_two_var_le`, `evalProb_not_cleanSeed_le`):**
   `Pr[¬ Clean H] ≤ 𝔼[collisionBound H hMax rMax]` (zero `N_other²` term) and
   `Pr[¬ CleanSeed s₀ H] ≤ 𝔼[collisionBound H hMax rMax + hashCount H * H.pMax]`.
2. **Single-path Merkle commitments (`extractNode`, `verifyPath`, `commitTree`):**
   straight-line top-down extraction `extractNode`, consistency `verifyPath_consistent`,
   backward clean stability `verifyPath_clean_backward`, and completeness `commitTree_complete`.
3. **Deduplicated multiproof binding (`verifyMultiproof_consistent`, `verifyMultiproof_nonHash`,
   `verifyMultiproof_clean_backward`):**
   any accepted deduplicated bottom-up multiproof `verifyMultiproof T d root entries siblings`
   on a clean log agrees with the exact same `extractNode T ℓ root (BitPath.ofNat d idx) = some v`
   for every `(idx, v) ∈ entries`, and satisfies backward clean stability whenever `root ∈ seen H ℓ`.
-/

namespace Drift.Core

open Finset
open scoped BigOperators Classical

/-! ## 1. `BitPath` cardinality and `ofNat` / `snoc` decomposition -/

namespace BitPath

theorem card (d : ℕ) : Fintype.card (BitPath d) = 2 ^ d := by
  rw [Fintype.card_congr (BitPath.equivFinFun d)]
  simp

/-- Append one bottom-level branch bit `b` at the leaf end of a `BitPath`. -/
def snoc : {d : ℕ} → BitPath d → Bool → BitPath (d + 1)
  | 0, .nil, b => .cons b .nil
  | _ + 1, .cons head tail, b => .cons head (tail.snoc b)

theorem toNat_lt : {d : ℕ} → (p : BitPath d) → p.toNat < 2 ^ d
  | 0, .nil => by simp [toNat]
  | d + 1, .cons b rest => by
      have hr := rest.toNat_lt
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      cases b <;> simp only [toNat, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem toNat_ofNat : (d : ℕ) → (idx : ℕ) → idx < 2 ^ d → (ofNat d idx).toNat = idx
  | 0, idx, hlt => by
      have : idx = 0 := by simpa using hlt
      subst this; rfl
  | d + 1, idx, hlt => by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      have hmod_top : idx % 2 ^ (d + 1) = idx := Nat.mod_eq_of_lt hlt
      have hmod_lt : idx % 2 ^ d < 2 ^ d := Nat.mod_lt _ (by positivity)
      simp only [ofNat, toNat, hmod_top, toNat_ofNat d (idx % 2 ^ d) hmod_lt]
      by_cases hge : 2 ^ d ≤ idx
      · simp only [decide_eq_true hge, ↓reduceIte]
        have hlt2 : idx - 2 ^ d < 2 ^ d := by omega
        have hmod2 : idx % 2 ^ d = idx - 2 ^ d := by
          have h1 : idx = (idx - 2 ^ d) + 2 ^ d := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        omega
      · have hlt' : idx < 2 ^ d := by omega
        simp [decide_eq_false hge, Nat.mod_eq_of_lt hlt']

theorem ofNat_toNat : {d : ℕ} → (p : BitPath d) → ofNat d p.toNat = p
  | 0, .nil => rfl
  | d + 1, .cons b rest => by
      have hr := rest.toNat_lt
      have hlt : (BitPath.cons b rest).toNat < 2 ^ (d + 1) := (BitPath.cons b rest).toNat_lt
      simp only [ofNat, Nat.mod_eq_of_lt hlt]
      cases b
      · simp only [toNat, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hnot : ¬ (2 ^ d ≤ rest.toNat) := by omega
        simp [decide_eq_false hnot, Nat.mod_eq_of_lt hr, ofNat_toNat rest]
      · simp only [toNat, ↓reduceIte]
        have hge : 2 ^ d ≤ 2 ^ d + rest.toNat := Nat.le_add_right _ _
        have hmod : (2 ^ d + rest.toNat) % 2 ^ d = rest.toNat := by
          rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        simp [hmod, ofNat_toNat rest]

theorem toNat_snoc {d : ℕ} (p : BitPath d) (b : Bool) :
    (p.snoc b).toNat = 2 * p.toNat + (if b then 1 else 0) := by
  induction p with
  | nil => cases b <;> simp [snoc, toNat]
  | cons head tail ih =>
      cases head <;> cases b <;> simp [snoc, toNat, ih] <;> ring

theorem ofNat_succ_eq_snoc (k idx : ℕ) (hlt : idx < 2 ^ (k + 1)) :
    ofNat (k + 1) idx = (ofNat k (idx / 2)).snoc (decide (idx % 2 = 1)) := by
  have hlt_div : idx / 2 < 2 ^ k := by
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
    omega
  have hinj : ∀ p₁ p₂ : BitPath (k + 1), p₁.toNat = p₂.toNat → p₁ = p₂ := fun p₁ p₂ h => by
    rw [← ofNat_toNat p₁, ← ofNat_toNat p₂, h]
  apply hinj
  rw [toNat_ofNat (k + 1) idx hlt, toNat_snoc, toNat_ofNat k (idx / 2) hlt_div]
  by_cases hodd : idx % 2 = 1 <;> simp [hodd] <;> omega

end BitPath

private def MerkleProof.defaultOf {D : Type} (x : D) : (d : ℕ) → MerkleProof D d
  | 0 => .nil
  | d + 1 => .cons x (defaultOf x d)

instance MerkleProof.instNonempty {D : Type} [Nonempty D] {d : ℕ} :
    Nonempty (MerkleProof D d) :=
  let ⟨x⟩ := ‹Nonempty D›
  ⟨MerkleProof.defaultOf x d⟩

namespace Merkle

variable {O : Oracles} {Digest : Type}

/-! ## 2. `seen`, `NoHitStep`, `Clean`, and Two-Variable `collisionBound` -/

noncomputable def entryDigests (H : DigestHash O Digest) (e : Entry O) : Finset Digest :=
  if hi : H.IsHash e.idx then
    insert (H.outDigest e.idx hi e.output) (H.refs e.idx e.input)
  else
    H.refs e.idx e.input

noncomputable def seen (H : DigestHash O Digest) : Log O → Finset Digest
  | [] => ∅
  | e :: rest => entryDigests H e ∪ seen H rest

theorem mem_seen_iff (H : DigestHash O Digest) (ℓ : Log O) (d : Digest) :
    d ∈ seen H ℓ ↔ ∃ e ∈ ℓ, d ∈ entryDigests H e := by
  induction ℓ with
  | nil => simp [seen]
  | cons e _ ih =>
      simp only [seen, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hd | ⟨e', he', hd⟩)
        · exact ⟨e, Or.inl rfl, hd⟩
        · exact ⟨e', Or.inr he', hd⟩
      · rintro ⟨e', rfl | he', hd⟩
        · exact Or.inl hd
        · exact Or.inr ⟨e', he', hd⟩

theorem seen_append (H : DigestHash O Digest) (ℓ₁ ℓ₂ : Log O) :
    seen H (ℓ₁ ++ ℓ₂) = seen H ℓ₁ ∪ seen H ℓ₂ := by
  ext d
  simp [mem_seen_iff, or_and_right, exists_or]

theorem seen_snoc (H : DigestHash O Digest) (ℓ : Log O)
    (i : O.Idx) (k : O.In i) (y : O.Out i) :
    seen H (Log.snoc ℓ i k y) = seen H ℓ ∪ entryDigests H (Entry.mk i k y) := by
  simp [Log.snoc, seen_append, seen]

theorem refs_subset_entryDigests (H : DigestHash O Digest) (e : Entry O) :
    H.refs e.idx e.input ⊆ entryDigests H e := by
  unfold entryDigests
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

theorem stable_of_lookup_ref (H : DigestHash O Digest)
    {ℓ : Log O} {i : O.Idx} {k : O.In i} {out : O.Out i}
    (hl : Log.lookup ℓ i k = some out) {R : Digest} (hR : R ∈ H.refs i k) :
    R ∈ seen H ℓ :=
  (mem_seen_iff H ℓ R).mpr
    ⟨Entry.mk i k out, Log.lookup_eq_some_mem hl, refs_subset_entryDigests H _ hR⟩

def NoHitStep (H : DigestHash O Digest) (ℓ : Log O)
    (i : O.Idx) (k : O.In i) (y : O.Out i) : Prop :=
  ∀ hi : H.IsHash i, H.outDigest i hi y ∉ seen H ℓ ∪ H.refs i k

def CleanFrom (H : DigestHash O Digest) (pref : Log O) : Log O → Prop
  | [] => True
  | Entry.mk i k y :: rest =>
      NoHitStep H pref i k y ∧ CleanFrom H (Log.snoc pref i k y) rest

def Clean (H : DigestHash O Digest) (ℓ : Log O) : Prop :=
  CleanFrom H [] ℓ

theorem cleanFrom_append (H : DigestHash O Digest) (pref ℓ₁ ℓ₂ : Log O) :
    CleanFrom H pref (ℓ₁ ++ ℓ₂) ↔
      CleanFrom H pref ℓ₁ ∧ CleanFrom H (pref ++ ℓ₁) ℓ₂ := by
  induction ℓ₁ generalizing pref with
  | nil => simp [CleanFrom]
  | cons e _ ih =>
      rcases e with ⟨i, k, y⟩
      simp only [List.cons_append, CleanFrom, Log.snoc, ih, List.append_assoc,
        List.nil_append, and_assoc]

theorem clean_snoc (H : DigestHash O Digest) (ℓ : Log O)
    (i : O.Idx) (k : O.In i) (y : O.Out i) :
    Clean H (Log.snoc ℓ i k y) ↔ Clean H ℓ ∧ NoHitStep H ℓ i k y := by
  unfold Clean Log.snoc
  rw [cleanFrom_append, List.nil_append]
  simp [CleanFrom]

noncomputable def hashDrift (H : DigestHash O Digest)
    (i : O.Idx) (ℓ : Log O) (k : O.In i) : ℝ :=
  if H.IsHash i then ((seen H ℓ ∪ H.refs i k).card : ℝ) * H.pMax else 0

theorem hashDrift_nonneg (H : DigestHash O Digest) (i : O.Idx) (ℓ : Log O) (k : O.In i) :
    0 ≤ hashDrift H i ℓ k := by
  unfold hashDrift
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) H.pMax_nonneg
  · exact le_rfl

theorem draw_prob_mem_finset_le {Ω : Type} (d : Draw Ω)
    (f : Ω → Digest) {pMax : ℝ}
    (hprob : ∀ a : Digest, d.prob (fun y => f y = a) ≤ pMax) (S : Finset Digest) :
    d.prob (fun y => f y ∈ S) ≤ (S.card : ℝ) * pMax := by
  have hsum : d.prob (fun y => f y ∈ S) = ∑ a ∈ S, d.prob (fun y => f y = a) := by
    unfold Draw.prob Draw.mean
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
    by_cases h : f y ∈ S <;> simp [h]
  rw [hsum]
  calc
    ∑ a ∈ S, d.prob (fun y => f y = a)
        ≤ ∑ _ ∈ S, pMax := Finset.sum_le_sum fun a _ => hprob a
    _ = (S.card : ℝ) * pMax := by rw [Finset.sum_const, nsmul_eq_mul]

theorem hasDrift_not_clean (H : DigestHash O Digest) :
    HasDrift (fun ℓ => if Clean H ℓ then (0 : ℝ) else 1) (hashDrift H) := by
  intro ℓ _ i k _
  by_cases hcl : Clean H ℓ
  · have hcongr : (O.dist i k).mean (fun y =>
          (if Clean H (Log.snoc ℓ i k y) then (0 : ℝ) else 1) -
            (if Clean H ℓ then (0 : ℝ) else 1)) =
        (O.dist i k).prob (fun y => ¬ NoHitStep H ℓ i k y) := by
      unfold Draw.prob
      exact (O.dist i k).mean_congr fun y _ => by simp [hcl, clean_snoc]
    rw [hcongr]
    simp only [hcl, ↓reduceIte, sub_zero, mul_one]
    by_cases hi : H.IsHash i
    · have hprob_eq : (O.dist i k).prob (fun y => ¬ NoHitStep H ℓ i k y) =
          (O.dist i k).prob (fun y => H.outDigest i hi y ∈ seen H ℓ ∪ H.refs i k) := by
        refine (O.dist i k).prob_congr fun y _ => ?_
        unfold NoHitStep
        exact ⟨fun h => Classical.byContradiction fun hnot => h (fun _ => hnot),
          fun hmem hall => hall hi hmem⟩
      rw [hprob_eq]
      simpa [hashDrift, hi] using draw_prob_mem_finset_le (O.dist i k) (H.outDigest i hi)
        (H.digest_prob_le i hi k) (seen H ℓ ∪ H.refs i k)
    · have hzero : (O.dist i k).prob (fun y => ¬ NoHitStep H ℓ i k y) = 0 := by
        rw [← (O.dist i k).prob_false]
        exact (O.dist i k).prob_congr fun y _ => ⟨fun h => h fun hi' => absurd hi' hi, False.elim⟩
      rw [hzero]
      simp [hashDrift, hi]
  · have hzero : (O.dist i k).mean (fun y =>
          (if Clean H (Log.snoc ℓ i k y) then (0 : ℝ) else 1) -
            (if Clean H ℓ then (0 : ℝ) else 1)) = 0 := by
      refine ((O.dist i k).mean_congr fun y _ => ?_).trans ((O.dist i k).mean_const 0)
      have hcl' : ¬ Clean H (Log.snoc ℓ i k y) := fun h => hcl ((clean_snoc H ℓ i k y).mp h).1
      simp [hcl, hcl']
    rw [hzero]
    simp [hcl]

theorem evalProb_not_clean_le (H : DigestHash O Digest) {α : Type} (p : PAlgo O α) :
    evalProb p [] (fun ℓ' _ => ¬ Clean H ℓ') ≤
      evalMean p [] (fun ℓ' _ => totalDrift (hashDrift H) ℓ') :=
  prob_event_le_drift
    (by simp [Clean, CleanFrom])
    (fun _ => by split_ifs <;> norm_num)
    (fun _ _ h => by simp [h])
    (hashDrift_nonneg H)
    (hasDrift_not_clean H)
    p

theorem hashCount_snoc (H : DigestHash O Digest) (ℓ : Log O)
    (i : O.Idx) (k : O.In i) (y : O.Out i) :
    hashCount H (Log.snoc ℓ i k y) = hashCount H ℓ + (if H.IsHash i then 1 else 0) := by
  unfold hashCount Log.snoc
  rw [List.filter_append, List.length_append]
  by_cases hi : H.IsHash i <;> simp [hi]

theorem otherCount_snoc (H : DigestHash O Digest) (ℓ : Log O)
    (i : O.Idx) (k : O.In i) (y : O.Out i) :
    otherCount H (Log.snoc ℓ i k y) = otherCount H ℓ + (if H.IsHash i then 0 else 1) := by
  unfold otherCount Log.snoc
  rw [List.filter_append, List.length_append]
  by_cases hi : H.IsHash i <;> simp [hi]

private theorem seen_card_le_two_var (H : DigestHash O Digest) {hMax rMax : ℕ}
    (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hOther : ∀ i, ¬ H.IsHash i → ∀ k, (H.refs i k).card ≤ rMax)
    (ℓ : Log O) :
    (seen H ℓ).card ≤ (hMax + 1) * hashCount H ℓ + rMax * otherCount H ℓ := by
  induction ℓ with
  | nil => simp [seen, hashCount, otherCount]
  | cons e rest ih =>
      have hu := Finset.card_union_le (entryDigests H e) (seen H rest)
      change (entryDigests H e ∪ seen H rest).card ≤ _
      by_cases hi : H.IsHash e.idx
      · have he : (entryDigests H e).card ≤ hMax + 1 := by
          simp only [entryDigests, hi, ↓reduceDIte]
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hHash e.idx hi e.input) 1)
        have hhc : hashCount H (e :: rest) = hashCount H rest + 1 := by simp [hashCount, hi]
        have hoc : otherCount H (e :: rest) = otherCount H rest := by simp [otherCount, hi]
        rw [hhc, hoc]; nlinarith
      · have he : (entryDigests H e).card ≤ rMax := by
          simp only [entryDigests, hi, ↓reduceDIte]
          exact hOther e.idx hi e.input
        have hhc : hashCount H (e :: rest) = hashCount H rest := by simp [hashCount, hi]
        have hoc : otherCount H (e :: rest) = otherCount H rest + 1 := by simp [otherCount, hi]
        rw [hhc, hoc]; nlinarith

/-- **Sharp Two-Variable Closed-Form `BadCom` Bound (Zero `N_other²` Term).** -/
theorem evalProb_not_clean_two_var_le (H : DigestHash O Digest) {hMax rMax : ℕ}
    (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hOther : ∀ i, ¬ H.IsHash i → ∀ k, (H.refs i k).card ≤ rMax)
    {α : Type} (p : PAlgo O α) :
    evalProb p [] (fun ℓ' _ => ¬ Clean H ℓ') ≤
      evalMean p [] (fun ℓ' _ => collisionBound H hMax rMax ℓ') := by
  unfold collisionBound
  refine (evalProb_not_clean_le H p).trans (evalMean.mono p [] fun ℓ' _ => ?_)
  induction ℓ' using List.reverseRecOn with
  | nil => simp [totalDrift, totalDriftFrom, hashCount, otherCount]
  | append_singleton pref e ih =>
      rcases e with ⟨idx, inp, out⟩
      have hsnoc : pref ++ [Entry.mk idx inp out] = Log.snoc pref idx inp out := rfl
      rw [hsnoc, totalDrift_snoc, hashCount_snoc, otherCount_snoc]
      have hseen : ((seen H pref).card : ℝ) ≤
          ((hMax : ℝ) + 1) * (hashCount H pref : ℝ) + (rMax : ℝ) * (otherCount H pref : ℝ) := by
        exact_mod_cast seen_card_le_two_var H hHash hOther pref
      by_cases hi : H.IsHash idx
      · simp only [hi, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_zero]
        have hstep_card : ((seen H pref ∪ H.refs idx inp).card : ℝ) ≤
            ((hMax : ℝ) + 1) * ((hashCount H pref : ℝ) + 1) +
            (rMax : ℝ) * (otherCount H pref : ℝ) := by
          have hunion : ((seen H pref ∪ H.refs idx inp).card : ℝ) ≤
              ((seen H pref).card : ℝ) + ((H.refs idx inp).card : ℝ) := by
            exact_mod_cast Finset.card_union_le (seen H pref) (H.refs idx inp)
          have hhref : ((H.refs idx inp).card : ℝ) ≤ (hMax : ℝ) := by
            exact_mod_cast hHash idx hi inp
          linarith
        have hstep : hashDrift H idx pref inp ≤
            (((hMax : ℝ) + 1) * ((hashCount H pref : ℝ) + 1) +
              (rMax : ℝ) * (otherCount H pref : ℝ)) * H.pMax := by
          simpa [hashDrift, hi] using mul_le_mul_of_nonneg_right hstep_card H.pMax_nonneg
        have halg :
            (((hMax : ℝ) + 1) * ((hashCount H pref : ℝ) * ((hashCount H pref : ℝ) + 1) / 2) +
              (rMax : ℝ) * (hashCount H pref : ℝ) * (otherCount H pref : ℝ)) * H.pMax +
            (((hMax : ℝ) + 1) * ((hashCount H pref : ℝ) + 1) +
              (rMax : ℝ) * (otherCount H pref : ℝ)) * H.pMax =
            (((hMax : ℝ) + 1) * (((hashCount H pref : ℝ) + 1) *
                (((hashCount H pref : ℝ) + 1) + 1) / 2) +
              (rMax : ℝ) * ((hashCount H pref : ℝ) + 1) * (otherCount H pref : ℝ)) * H.pMax := by
          ring
        linarith
      · simp only [hi, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_zero, hashDrift]
        have hnn : 0 ≤ (rMax : ℝ) * (hashCount H pref : ℝ) * H.pMax :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) H.pMax_nonneg
        nlinarith

/-! ## 3. Preimage Lookup & Straight-Line Extraction (`lookupPreimage`, `extractNode`) -/

noncomputable def lookupPreimage (H : DigestHash O Digest) : Log O → Digest → Option (Entry O)
  | [], _ => none
  | e :: rest, d =>
      if hi : H.IsHash e.idx then
        if H.outDigest e.idx hi e.output = d then some e else lookupPreimage H rest d
      else
        lookupPreimage H rest d

theorem lookupPreimage_eq_some_spec (H : DigestHash O Digest) {ℓ : Log O} {d : Digest} {e : Entry O}
    (h : lookupPreimage H ℓ d = some e) :
    e ∈ ℓ ∧ ∃ hi : H.IsHash e.idx, H.outDigest e.idx hi e.output = d := by
  induction ℓ with
  | nil => simp [lookupPreimage] at h
  | cons a _ ih =>
      simp only [lookupPreimage] at h
      split_ifs at h with ha hd
      · cases h; exact ⟨List.mem_cons_self, ha, hd⟩
      · rcases ih h with ⟨hm, hi, hdig⟩; exact ⟨List.mem_cons_of_mem _ hm, hi, hdig⟩
      · rcases ih h with ⟨hm, hi, hdig⟩; exact ⟨List.mem_cons_of_mem _ hm, hi, hdig⟩

theorem lookupPreimage_snoc_ne (H : DigestHash O Digest) (ℓ : Log O)
    (i : O.Idx) (k : O.In i) (y : O.Out i) (d : Digest)
    (hne : ∀ hi : H.IsHash i, H.outDigest i hi y ≠ d) :
    lookupPreimage H (Log.snoc ℓ i k y) d = lookupPreimage H ℓ d := by
  induction ℓ with
  | nil =>
      simp only [Log.snoc, List.nil_append, lookupPreimage]
      split_ifs with hi hd
      · exact absurd hd (hne hi)
      · rfl
      · rfl
  | cons _ _ ih =>
      simp only [Log.snoc, List.cons_append, lookupPreimage]
      split_ifs <;> [rfl; exact ih; exact ih]

theorem lookupPreimage_snoc_nonHash (H : DigestHash O Digest) (ℓ : Log O)
    (i : O.Idx) (k : O.In i) (y : O.Out i) (hnh : ¬ H.IsHash i) (d : Digest) :
    lookupPreimage H (Log.snoc ℓ i k y) d = lookupPreimage H ℓ d :=
  lookupPreimage_snoc_ne H ℓ i k y d fun hi => absurd hi hnh

theorem lookupPreimage_some_mem (H : DigestHash O Digest) {ℓ : Log O} {d : Digest} {e : Entry O}
    (h : lookupPreimage H ℓ d = some e) : e ∈ ℓ :=
  (lookupPreimage_eq_some_spec H h).1

theorem lookupPreimage_some_refs_seen (H : DigestHash O Digest) {ℓ : Log O} {d : Digest}
    {e : Entry O} (h : lookupPreimage H ℓ d = some e) :
    H.refs e.idx e.input ⊆ seen H ℓ := fun r hr =>
  (mem_seen_iff H ℓ r).mpr ⟨e, lookupPreimage_some_mem H h, refs_subset_entryDigests H e hr⟩

theorem clean_lookupPreimage_of_mem (H : DigestHash O Digest) {ℓ : Log O} (hcl : Clean H ℓ)
    {e : Entry O} (hmem : e ∈ ℓ) (hi : H.IsHash e.idx) :
    lookupPreimage H ℓ (H.outDigest e.idx hi e.output) = some e := by
  induction ℓ using List.reverseRecOn with
  | nil => cases hmem
  | append_singleton pref e' ih =>
      rcases e' with ⟨idx, inp, out⟩
      have ⟨hcl_pref, hstep⟩ := (clean_snoc H pref idx inp out).mp hcl
      rcases List.mem_append.mp hmem with hpre | hsing
      · have hprev := ih hcl_pref hpre
        have hd_seen : H.outDigest e.idx hi e.output ∈ seen H pref :=
          (mem_seen_iff H pref _).mpr ⟨e, hpre, by simp [entryDigests, hi]⟩
        change lookupPreimage H (Log.snoc pref idx inp out) _ = some e
        rw [lookupPreimage_snoc_ne H pref idx inp out _ fun hidx heq =>
          hstep hidx (heq.symm ▸ Finset.mem_union_left _ hd_seen)]
        exact hprev
      · simp only [List.mem_singleton] at hsing
        cases hsing
        have hnot_seen : H.outDigest idx hi out ∉ seen H pref := fun hs =>
          hstep hi (Finset.mem_union_left _ hs)
        clear hcl hcl_pref hstep ih hmem
        induction pref with
        | nil => simp [lookupPreimage, hi]
        | cons a rest ihr =>
            have hrest_not : H.outDigest idx hi out ∉ seen H rest := fun hs =>
              hnot_seen (Finset.mem_union_right _ hs)
            simp only [List.cons_append, lookupPreimage]
            split_ifs with ha hd
            · exfalso
              apply hnot_seen
              apply Finset.mem_union_left
              simp [entryDigests, ha, hd]
            · exact ihr hrest_not
            · exact ihr hrest_not

theorem lookupPreimage_snoc_clean_seen (H : DigestHash O Digest) {ℓ : Log O}
    {i : O.Idx} {k : O.In i} {y : O.Out i}
    (hcl' : Clean H (Log.snoc ℓ i k y)) {d : Digest} (hseen : d ∈ seen H ℓ) :
    lookupPreimage H (Log.snoc ℓ i k y) d = lookupPreimage H ℓ d :=
  lookupPreimage_snoc_ne H ℓ i k y d fun hi heq =>
    ((clean_snoc H ℓ i k y).mp hcl').2 hi (heq.symm ▸ Finset.mem_union_left _ hseen)

noncomputable def decodeLeaf {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) (e : Entry O) : Option Val :=
  if h : ∃ v : Val, (⟨T.leafIdx, T.encodeLeaf v⟩ : Oracles.Key O) = Log.entryKey e then
    some (Classical.choose h)
  else none

noncomputable def decodeNode {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) (e : Entry O) : Option (Digest × Digest) :=
  if h : ∃ pair : Digest × Digest,
      (⟨T.nodeIdx, T.encodeNode pair⟩ : Oracles.Key O) = Log.entryKey e then
    some (Classical.choose h)
  else none

private theorem decodeLeaf_eq_some {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) (v : Val) (y : O.Out T.leafIdx) :
    decodeLeaf T (Entry.mk T.leafIdx (T.encodeLeaf v) y) = some v := by
  unfold decodeLeaf
  split_ifs with hex
  · congr 1
    exact T.encodeLeaf_inj (eq_of_heq (Sigma.mk.inj_iff.mp (Classical.choose_spec hex)).2)
  · exact absurd ⟨v, rfl⟩ hex

private theorem decodeNode_eq_some {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) (pair : Digest × Digest) (y : O.Out T.nodeIdx) :
    decodeNode T (Entry.mk T.nodeIdx (T.encodeNode pair) y) = some pair := by
  unfold decodeNode
  split_ifs with hex
  · congr 1
    exact T.encodeNode_inj (eq_of_heq (Sigma.mk.inj_iff.mp (Classical.choose_spec hex)).2)
  · exact absurd ⟨pair, rfl⟩ hex

private theorem decodeNode_some_refs {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) {e : Entry O} {hL hR : Digest}
    (h : decodeNode T e = some (hL, hR)) :
    hL ∈ H.refs e.idx e.input ∧ hR ∈ H.refs e.idx e.input := by
  unfold decodeNode at h
  split_ifs at h with hex
  · have hspec := Classical.choose_spec hex
    rw [Option.some.inj h] at hspec
    rcases e with ⟨idx, inp, out⟩
    simp only [Log.entryKey, Sigma.mk.inj_iff] at hspec
    rcases hspec with ⟨hidx, hinp⟩
    subst hidx
    cases eq_of_heq hinp
    exact T.node_refs hL hR

/-- Straight-line Merkle leaf extractor following unique preimages top-down from `root`. -/
noncomputable def extractNode {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val) :
    {d : ℕ} → Log O → Digest → BitPath d → Option Val
  | 0, ℓ, root, .nil => (lookupPreimage H ℓ root).bind (decodeLeaf T)
  | _ + 1, ℓ, root, .cons goRight rest =>
      match (lookupPreimage H ℓ root).bind (decodeNode T) with
      | none => none
      | some (hL, hR) => extractNode T ℓ (if goRight then hR else hL) rest

theorem extractNode_nonHash {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {d : ℕ} (ℓ : Log O) (i : O.Idx) (k : O.In i) (y : O.Out i) (hnh : ¬ H.IsHash i)
    (root : Digest) (p : BitPath d) :
    extractNode T (Log.snoc ℓ i k y) root p = extractNode T ℓ root p := by
  induction p generalizing root with
  | nil => simp [extractNode, lookupPreimage_snoc_nonHash H ℓ i k y hnh]
  | cons b _ ih =>
      simp only [extractNode, lookupPreimage_snoc_nonHash H ℓ i k y hnh]
      cases (lookupPreimage H ℓ root).bind (decodeNode T) with
      | none => rfl
      | some pair => exact ih (if b then pair.2 else pair.1)

theorem extractNode_stable {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {d : ℕ} (ℓ : Log O) (i : O.Idx) (k : O.In i) (y : O.Out i)
    (hcl' : Clean H (Log.snoc ℓ i k y)) (root : Digest) (hseen : root ∈ seen H ℓ)
    (p : BitPath d) :
    extractNode T (Log.snoc ℓ i k y) root p = extractNode T ℓ root p := by
  induction p generalizing root with
  | nil => simp [extractNode, lookupPreimage_snoc_clean_seen H hcl' hseen]
  | cons b _ ih =>
      simp only [extractNode, lookupPreimage_snoc_clean_seen H hcl' hseen]
      cases hlook : lookupPreimage H ℓ root with
      | none => rfl
      | some e =>
          simp only [Option.bind_some]
          cases hdec : decodeNode T e with
          | none => rfl
          | some pair =>
              rcases pair with ⟨hL, hR⟩
              have ⟨hLr, hRr⟩ := decodeNode_some_refs T hdec
              have hsub := lookupPreimage_some_refs_seen H hlook
              exact ih (if b then hR else hL) (by split_ifs; exact hsub hRr; exact hsub hLr)

/-! ## 4. Single-Path Consistency, Stability, Completeness, and `CommitScheme` -/

private theorem runOnLog_call_map_eq_some {i : O.Idx} {k : O.In i} {f : O.Out i → Digest}
    {ℓ : Log O} {root : Digest}
    (h : Log.runOnLog ℓ (do let y ← VAlgo.call i k; pure (f y)) = some root) :
    ∃ y : O.Out i, Entry.mk i k y ∈ ℓ ∧ f y = root := by
  rw [Log.runOnLog_bind] at h
  simp only [VAlgo.call, Log.runOnLog] at h
  cases hlook : Log.lookup ℓ i k with
  | none => simp [hlook] at h
  | some y =>
      simp only [hlook, Option.bind_some, Pure.pure, Log.runOnLog, Option.some.injEq] at h
      exact ⟨y, Log.lookup_eq_some_mem hlook, h⟩

theorem evalPath_consistent {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {d : ℕ} {ℓ : Log O} (hcl : Clean H ℓ) {root : Digest} {p : BitPath d} {v : Val}
    {pf : MerkleProof Digest d} (h : Log.runOnLog ℓ (evalPath T p v pf) = some root) :
    extractNode T ℓ root p = some v := by
  induction p generalizing root with
  | nil =>
      cases pf with
      | nil =>
          rcases runOnLog_call_map_eq_some h with ⟨y, hmem, hdig⟩
          have hpre := clean_lookupPreimage_of_mem H hcl hmem T.leafIdx_hash
          rw [hdig] at hpre
          simp [extractNode, hpre, decodeLeaf_eq_some]
  | cons goRight rest ih =>
      cases pf with
      | cons sib sibs =>
          simp only [evalPath] at h
          rw [Log.runOnLog_bind] at h
          cases hch : Log.runOnLog ℓ (evalPath T rest v sibs) with
          | none => simp [hch] at h
          | some child =>
              simp only [hch, Option.bind_some] at h
              rcases runOnLog_call_map_eq_some h with ⟨y, hmem, hdig⟩
              have hpre := clean_lookupPreimage_of_mem H hcl hmem T.nodeIdx_hash
              rw [hdig] at hpre
              cases goRight <;> simpa [extractNode, hpre, decodeNode_eq_some] using ih hch

theorem verifyPath_consistent {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {d : ℕ} {ℓ : Log O} (hcl : Clean H ℓ) {root : Digest} {p : BitPath d} {v : Val}
    {pf : MerkleProof Digest d} (h : Log.runOnLog ℓ (verifyPath T root p v pf) = some true) :
    extractNode T ℓ root p = some v := by
  simp only [verifyPath, Log.runOnLog_bind] at h
  cases hev : Log.runOnLog ℓ (evalPath T p v pf) with
  | none => simp [hev] at h
  | some r =>
      simp only [hev, Option.bind_some, Pure.pure, Log.runOnLog, Option.some.injEq,
        decide_eq_true_eq] at h
      subst h
      exact evalPath_consistent T hcl hev

theorem evalPath_nonHash {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {d : ℕ} (ℓ : Log O) (i : O.Idx) (k : O.In i) (y : O.Out i) (hnh : ¬ H.IsHash i)
    (p : BitPath d) (v : Val) (pf : MerkleProof Digest d) :
    Log.runOnLog (Log.snoc ℓ i k y) (evalPath T p v pf) = Log.runOnLog ℓ (evalPath T p v pf) := by
  induction p with
  | nil =>
      cases pf with
      | nil =>
          have hne : (⟨i, k⟩ : Oracles.Key O) ≠ ⟨T.leafIdx, T.encodeLeaf v⟩ := fun heq => by
            have hidx : i = T.leafIdx := congrArg Sigma.fst heq
            exact hnh (hidx ▸ T.leafIdx_hash)
          simp only [evalPath, Log.runOnLog_bind, VAlgo.call, Pure.pure, Log.runOnLog,
            Log.lookup_snoc_ne hne]
  | cons goRight rest ih =>
      cases pf with
      | cons sib sibs =>
          simp only [evalPath, Log.runOnLog_bind, ih sibs]
          cases Log.runOnLog ℓ (evalPath T rest v sibs) with
          | none => rfl
          | some child =>
              have hne : (⟨i, k⟩ : Oracles.Key O) ≠
                  ⟨T.nodeIdx, T.encodeNode (if goRight then (sib, child) else (child, sib))⟩ :=
                fun heq => by
                  have hidx : i = T.nodeIdx := congrArg Sigma.fst heq
                  exact hnh (hidx ▸ T.nodeIdx_hash)
              simp only [Option.bind_some, VAlgo.call, Pure.pure, Log.runOnLog,
                Log.lookup_snoc_ne hne]

theorem verifyPath_nonHash {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {d : ℕ} (ℓ : Log O) (i : O.Idx) (k : O.In i) (y : O.Out i) (hnh : ¬ H.IsHash i)
    (root : Digest) (p : BitPath d) (v : Val) (pf : MerkleProof Digest d) :
    Log.runOnLog (Log.snoc ℓ i k y) (verifyPath T root p v pf) =
      Log.runOnLog ℓ (verifyPath T root p v pf) := by
  simp only [verifyPath, Log.runOnLog_bind, evalPath_nonHash T ℓ i k y hnh, Pure.pure,
    Log.runOnLog]

theorem evalPath_clean_backward {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {d : ℕ} {ℓ : Log O} (hnd : Log.NodupKeys ℓ) {i : O.Idx} {k : O.In i} {y : O.Out i}
    (hcl' : Clean H (Log.snoc ℓ i k y)) {root : Digest} (hseen : root ∈ seen H ℓ)
    {p : BitPath d} {v : Val} {pf : MerkleProof Digest d}
    (h : Log.runOnLog (Log.snoc ℓ i k y) (evalPath T p v pf) = some root) :
    Log.runOnLog ℓ (evalPath T p v pf) = some root := by
  have hstep := ((clean_snoc H ℓ i k y).mp hcl').2
  induction p generalizing root with
  | nil =>
      cases pf with
      | nil =>
          rcases runOnLog_call_map_eq_some h with ⟨out, hmem, hdig⟩
          rcases List.mem_append.mp hmem with hold | hsing
          · have hlook := (Log.lookup_eq_some_iff_mem hnd).mpr hold
            simp [evalPath, Log.runOnLog_bind, VAlgo.call, Log.runOnLog, hlook, Pure.pure, hdig]
          · simp only [List.mem_singleton] at hsing; cases hsing
            exact absurd (hdig.symm ▸ Finset.mem_union_left _ hseen) (hstep T.leafIdx_hash)
  | cons goRight rest ih =>
      cases pf with
      | cons sib sibs =>
          simp only [evalPath] at h ⊢
          rw [Log.runOnLog_bind] at h
          cases hch : Log.runOnLog (Log.snoc ℓ i k y) (evalPath T rest v sibs) with
          | none => simp [hch] at h
          | some child =>
              simp only [hch, Option.bind_some] at h
              rcases runOnLog_call_map_eq_some h with ⟨out, hmem, hdig⟩
              rcases List.mem_append.mp hmem with hold | hsing
              · have hchild_seen : child ∈ seen H ℓ := by
                  refine (mem_seen_iff H ℓ child).mpr ⟨_, hold, refs_subset_entryDigests H _ ?_⟩
                  cases goRight
                  · exact (T.node_refs child sib).1
                  · exact (T.node_refs sib child).2
                have hch_old := ih hchild_seen hch
                have hlook := (Log.lookup_eq_some_iff_mem hnd).mpr hold
                rw [Log.runOnLog_bind, hch_old]
                simp [Log.runOnLog_bind, VAlgo.call, Log.runOnLog, hlook, Pure.pure, hdig]
              · simp only [List.mem_singleton] at hsing; cases hsing
                exact absurd (hdig.symm ▸ Finset.mem_union_left _ hseen) (hstep T.nodeIdx_hash)

theorem verifyPath_clean_backward {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {d : ℕ} {ℓ : Log O} (hnd : Log.NodupKeys ℓ) {i : O.Idx} {k : O.In i} {y : O.Out i}
    (hcl' : Clean H (Log.snoc ℓ i k y)) {root : Digest} (hseen : root ∈ seen H ℓ)
    {p : BitPath d} {v : Val} {pf : MerkleProof Digest d}
    (h : Log.runOnLog (Log.snoc ℓ i k y) (verifyPath T root p v pf) = some true) :
    Log.runOnLog ℓ (verifyPath T root p v pf) = some true := by
  simp only [verifyPath, Log.runOnLog_bind] at h ⊢
  cases hev : Log.runOnLog (Log.snoc ℓ i k y) (evalPath T p v pf) with
  | none => simp [hev] at h
  | some r =>
      simp only [hev, Option.bind_some, Pure.pure, Log.runOnLog, Option.some.injEq,
        decide_eq_true_eq] at h
      have hev_old := evalPath_clean_backward T hnd hcl' hseen (h ▸ hev)
      rw [hev_old]
      simp [Pure.pure, Log.runOnLog]

private theorem evalProb_bind_eq_one {α β : Type} {p : PAlgo O α} {k : α → PAlgo O β}
    {ℓ : Log O} (hnd : Log.NodupKeys ℓ) {P : Log O → α → Prop} {Q : Log O → β → Prop}
    (hp : evalProb p ℓ P = 1)
    (hk : ∀ ℓ₁ a, (∃ suf, ℓ₁ = ℓ ++ suf) → Log.NodupKeys ℓ₁ → P ℓ₁ a →
      evalProb (k a) ℓ₁ Q = 1) :
    evalProb (p >>= k) ℓ Q = 1 := by
  apply le_antisymm (evalProb_le_one _ _ _)
  unfold evalProb at hp hk ⊢
  rw [evalMean.bind_eq]
  refine hp.ge.trans (evalMean.mono_ext p ℓ hnd ?_)
  intro ℓ₁ a hext hnd₁
  by_cases hP : P ℓ₁ a
  · simp only [hP, ↓reduceIte]; exact (hk ℓ₁ a hext hnd₁ hP).ge
  · simp only [hP, ↓reduceIte]; exact evalProb_nonneg (k a) ℓ₁ Q

private theorem evalProb_call_eq_one {i : O.Idx} {x : O.In i} {ℓ : Log O}
    {P : Log O → O.Out i → Prop}
    (hhit : ∀ y, Log.lookup ℓ i x = some y → P ℓ y)
    (hmiss : Log.lookup ℓ i x = none → ∀ y, P (Log.snoc ℓ i x y) y) :
    evalProb (PAlgo.call i x) ℓ P = 1 := by
  unfold evalProb
  simp only [PAlgo.call, evalMean]
  cases hlook : Log.lookup ℓ i x with
  | some y => simp [hhit y hlook]
  | none =>
      exact ((O.dist i x).mean_congr fun y _ => by simp [hmiss hlook y]).trans
        ((O.dist i x).mean_const 1)

theorem commitTree_evalPath_complete {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) (d : ℕ) (W : BitPath d → Val) (ℓ : Log O) (hnd : Log.NodupKeys ℓ) :
    evalProb (commitTree T d W) ℓ (fun ℓ' res =>
      ∀ p : BitPath d, Log.runOnLog ℓ' (evalPath T p (W p) (res.2 p)) = some res.1) = 1 := by
  induction d generalizing ℓ with
  | zero =>
      dsimp only [commitTree]
      refine evalProb_bind_eq_one hnd
        (P := fun ℓ₁ y => Log.lookup ℓ₁ T.leafIdx (T.encodeLeaf (W .nil)) = some y) ?_ ?_
      · exact evalProb_call_eq_one (fun _ h => h) (fun h y => Log.lookup_snoc_of_none y h)
      · intro ℓ₁ y _ _ hlook
        simp only [evalProb, Pure.pure, evalMean]
        have hall : ∀ p : BitPath 0,
            Log.runOnLog ℓ₁ (evalPath T p (W p) (match p with | .nil => .nil)) =
              some (H.outDigest T.leafIdx T.leafIdx_hash y) := by
          intro p; cases p
          simp [evalPath, Log.runOnLog_bind, VAlgo.call, Log.runOnLog, hlook, Pure.pure]
        split_ifs with h
        · rfl
        · exact absurd hall h
  | succ n ih =>
      dsimp only [commitTree]
      refine evalProb_bind_eq_one hnd
        (P := fun ℓ₁ resL => ∀ p : BitPath n,
          Log.runOnLog ℓ₁ (evalPath T p (W (.cons false p)) (resL.2 p)) = some resL.1)
        (ih (fun p => W (.cons false p)) ℓ hnd) ?_
      intro ℓ₁ resL _ hnd₁ hL
      refine evalProb_bind_eq_one hnd₁
        (P := fun ℓ₂ resR =>
          (∀ p : BitPath n,
            Log.runOnLog ℓ₂ (evalPath T p (W (.cons false p)) (resL.2 p)) = some resL.1) ∧
          (∀ p : BitPath n,
            Log.runOnLog ℓ₂ (evalPath T p (W (.cons true p)) (resR.2 p)) = some resR.1))
        ?_ ?_
      · refine le_antisymm (evalProb_le_one _ _ _) ?_
        refine (ih (fun p => W (.cons true p)) ℓ₁ hnd₁).ge.trans
          (evalMean.mono_ext _ ℓ₁ hnd₁ ?_)
        intro ℓ₂ resR ⟨suf, hsuf⟩ _
        by_cases hR : ∀ p : BitPath n,
            Log.runOnLog ℓ₂ (evalPath T p (W (.cons true p)) (resR.2 p)) = some resR.1
        · have hL₂ : ∀ p : BitPath n,
              Log.runOnLog ℓ₂ (evalPath T p (W (.cons false p)) (resL.2 p)) = some resL.1 :=
            fun p => hsuf ▸ Log.runOnLog_append_of_some (hL p)
          simp [hR, hL₂]
        · simp only [hR, ↓reduceIte]; split_ifs <;> norm_num
      · intro ℓ₂ resR _ hnd₂ ⟨hL₂, hR₂⟩
        refine evalProb_bind_eq_one hnd₂
          (P := fun ℓ₃ y =>
            Log.lookup ℓ₃ T.nodeIdx (T.encodeNode (resL.1, resR.1)) = some y ∧
            (∀ p : BitPath n,
              Log.runOnLog ℓ₃ (evalPath T p (W (.cons false p)) (resL.2 p)) = some resL.1) ∧
            (∀ p : BitPath n,
              Log.runOnLog ℓ₃ (evalPath T p (W (.cons true p)) (resR.2 p)) = some resR.1))
          ?_ ?_
        · exact evalProb_call_eq_one
            (fun _ hlook => ⟨hlook, hL₂, hR₂⟩)
            (fun hnone y => ⟨Log.lookup_snoc_of_none y hnone,
              fun p => Log.runOnLog_append_of_some (hL₂ p),
              fun p => Log.runOnLog_append_of_some (hR₂ p)⟩)
        · intro ℓ₃ y _ _ ⟨hlook, hL₃, hR₃⟩
          simp only [evalProb, Pure.pure, evalMean]
          have hall : ∀ p : BitPath (n + 1),
              Log.runOnLog ℓ₃ (evalPath T p (W p)
                (match p with
                | .cons false q => .cons resR.1 (resL.2 q)
                | .cons true q => .cons resL.1 (resR.2 q))) =
                some (H.outDigest T.nodeIdx T.nodeIdx_hash y) := by
            intro p
            cases p with
            | cons b q =>
                cases b <;>
                  simp [evalPath, Log.runOnLog_bind, hL₃ q, hR₃ q, VAlgo.call, Log.runOnLog,
                    hlook, Pure.pure]
          split_ifs with h
          · rfl
          · exact absurd hall h

theorem commitTree_complete {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) (d : ℕ) (W : BitPath d → Val) (ℓ : Log O) (hnd : Log.NodupKeys ℓ) :
    evalProb (commitTree T d W) ℓ (fun ℓ' res =>
      ∀ p : BitPath d, Log.runOnLog ℓ' (verifyPath T res.1 p (W p) (res.2 p)) = some true) = 1 := by
  apply le_antisymm (evalProb_le_one _ _ _)
  refine (commitTree_evalPath_complete T d W ℓ hnd).ge.trans (evalMean.mono _ ℓ fun ℓ' res => ?_)
  by_cases h : ∀ p : BitPath d, Log.runOnLog ℓ' (evalPath T p (W p) (res.2 p)) = some res.1
  · have hv : ∀ p : BitPath d,
        Log.runOnLog ℓ' (verifyPath T res.1 p (W p) (res.2 p)) = some true := fun p => by
      simp [verifyPath, Log.runOnLog_bind, h p, Pure.pure, Log.runOnLog]
    simp [h, hv]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-! ## 5. Deduplicated Bottom-Up Multiproof Consistency & Stability -/

/-- Top-down subtree digest extractor following `k` internal node splits from `root`. -/
noncomputable def extractDigest {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val) :
    {k : ℕ} → Log O → Digest → BitPath k → Option Digest
  | 0, _, root, .nil => some root
  | _ + 1, ℓ, root, .cons goRight rest =>
      match (lookupPreimage H ℓ root).bind (decodeNode T) with
      | none => none
      | some (hL, hR) => extractDigest T ℓ (if goRight then hR else hL) rest

theorem extractNode_eq_extractDigest_bind {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) {d : ℕ} (ℓ : Log O) (root : Digest) (p : BitPath d) :
    extractNode T ℓ root p =
      (extractDigest T ℓ root p).bind (fun leafDg => (lookupPreimage H ℓ leafDg).bind (decodeLeaf T)) := by
  induction p generalizing root with
  | nil => rfl
  | cons b _ ih =>
      simp only [extractNode, extractDigest]
      cases (lookupPreimage H ℓ root).bind (decodeNode T) with
      | none => rfl
      | some pair => exact ih (if b then pair.2 else pair.1)

theorem extractDigest_snoc {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {k : ℕ} (ℓ : Log O) (root : Digest) (p : BitPath k) (b : Bool) :
    extractDigest T ℓ root (p.snoc b) =
      (extractDigest T ℓ root p).bind (fun parentDg =>
        match (lookupPreimage H ℓ parentDg).bind (decodeNode T) with
        | none => none
        | some (hL, hR) => some (if b then hR else hL)) := by
  induction p generalizing root with
  | nil => simp [BitPath.snoc, extractDigest]
  | cons head tail ih =>
      simp only [BitPath.snoc, extractDigest]
      cases (lookupPreimage H ℓ root).bind (decodeNode T) with
      | none => rfl
      | some pair => exact ih (if head then pair.2 else pair.1)

private theorem sortedLt_mem_lt {bound : ℕ} {xs : List ℕ}
    (hs : SortedLt bound xs = true) {x : ℕ} (hx : x ∈ xs) : x < bound := by
  induction xs generalizing x with
  | nil => cases hx
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at hx
          subst hx
          simpa [SortedLt] using hs
      | cons b tail =>
          simp only [SortedLt, Bool.and_eq_true, decide_eq_true_eq] at hs
          rcases List.mem_cons.mp hx with rfl | hr
          · exact lt_trans hs.1 (ih hs.2 List.mem_cons_self)
          · exact ih hs.2 hr

private theorem sortedLt_tail {bound : ℕ} {a : ℕ} {rest : List ℕ}
    (hs : SortedLt bound (a :: rest) = true) : SortedLt bound rest = true := by
  cases rest with
  | nil => rfl
  | cons b tail =>
      simp only [SortedLt, Bool.and_eq_true] at hs
      exact hs.2

private theorem sortedLt_head_lt {bound a : ℕ} {xs : List ℕ}
    (hs : SortedLt bound (a :: xs) = true) {c : ℕ} (hc : c ∈ xs) : a < c := by
  induction xs generalizing a with
  | nil => cases hc
  | cons b tail ih =>
      simp only [SortedLt, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases List.mem_cons.mp hc with rfl | ht
      · exact hs.1
      · exact lt_trans hs.1 (ih hs.2 ht)

private theorem stepMultiLevel_spec {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {k : ℕ} {ℓ : Log O} (hcl : Clean H ℓ)
    {cur next : List (ℕ × Digest)} {sibs sibs' : List Digest}
    (hsort : SortedLt (2 ^ (k + 1)) (cur.map Prod.fst) = true)
    (hstep : Log.runOnLog ℓ (stepMultiLevel T cur sibs) = some (some (next, sibs'))) :
    (cur ≠ [] → next ≠ []) ∧
    SortedLt (2 ^ k) (next.map Prod.fst) = true ∧
    (∀ a ∈ next.map Prod.fst, ∃ c ∈ cur.map Prod.fst, a = c / 2) ∧
    (∀ idx dg, (idx, dg) ∈ cur →
      ∃ parentDg, (idx / 2, parentDg) ∈ next ∧
        ∃ hL hR, (lookupPreimage H ℓ parentDg).bind (decodeNode T) = some (hL, hR) ∧
          (if decide (idx % 2 = 1) then hR else hL) = dg) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
  induction cur, sibs using stepMultiLevel.induct generalizing next sibs' with
  | case1 sibs =>
      simp only [stepMultiLevel, Pure.pure, Log.runOnLog, Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      exact ⟨fun h => absurd rfl h, rfl, by simp, by simp⟩
  | case2 x =>
      simp [stepMultiLevel, Pure.pure, Log.runOnLog] at hstep
  | case3 idx dg sib sibsRest =>
      simp only [stepMultiLevel, Log.runOnLog_bind, VAlgo.call, Log.runOnLog] at hstep
      let pair := if idx % 2 = 0 then (dg, sib) else (sib, dg)
      cases hlook : Log.lookup ℓ T.nodeIdx (T.encodeNode pair) with
      | none => simp [pair, hlook] at hstep
      | some y =>
          simp only [pair, hlook, Option.bind_some, Pure.pure, Log.runOnLog,
            Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          have hlt : idx < 2 ^ (k + 1) := by simpa [SortedLt] using hsort
          have hdiv_lt : idx / 2 < 2 ^ k := by omega
          have hpre := clean_lookupPreimage_of_mem H hcl (Log.lookup_eq_some_mem hlook) T.nodeIdx_hash
          refine ⟨fun _ => List.cons_ne_nil _ _, by simp [SortedLt, hdiv_lt],
            fun a ha => ⟨idx, by simp, by simpa using ha⟩, ?_⟩
          intro idx' dg' hmem
          have ⟨h1, h2⟩ := Prod.mk.inj (List.mem_singleton.mp hmem)
          subst idx' dg'
          refine ⟨H.outDigest T.nodeIdx T.nodeIdx_hash y, List.mem_cons_self, pair.1, pair.2,
            by simp [hpre, decodeNode_eq_some], ?_⟩
          simp only [decide_eq_true_eq, pair]; split_ifs <;> first | rfl | omega
  | case4 idx₁ dg₁ idx₂ dg₂ rest sibs hpair ih =>
      simp only [stepMultiLevel, hpair, ↓reduceIte,
        Log.runOnLog_bind, VAlgo.call, Log.runOnLog] at hstep
      have hpair' : idx₁ % 2 = 0 ∧ idx₂ = idx₁ + 1 := by
        simpa [Bool.and_eq_true] using hpair
      cases hlook : Log.lookup ℓ T.nodeIdx (T.encodeNode (dg₁, dg₂)) with
      | none => simp [hlook] at hstep
      | some y =>
          simp only [hlook, Option.bind_some] at hstep
          cases hrec : Log.runOnLog ℓ (stepMultiLevel T rest sibs) with
          | none => simp [hrec] at hstep
          | some opt =>
              cases opt with
              | none => simp [hrec, Pure.pure, Log.runOnLog] at hstep
              | some res =>
                  rcases res with ⟨tailOut, sibsOut⟩
                  simp only [hrec, Option.bind_some, Pure.pure, Log.runOnLog,
                    Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl⟩
                  have hsort_tail : SortedLt (2 ^ (k + 1)) (rest.map Prod.fst) = true :=
                    sortedLt_tail (sortedLt_tail hsort)
                  have ⟨_, htail_sort, htail_src, htail_mem⟩ := ih hsort_tail hrec
                  have hlt₂ : idx₂ < 2 ^ (k + 1) :=
                    sortedLt_mem_lt hsort (by simp)
                  have hdiv_lt : idx₁ / 2 < 2 ^ k := by omega
                  have hsort_out : SortedLt (2 ^ k) (((idx₁ / 2, H.outDigest T.nodeIdx T.nodeIdx_hash y) :: tailOut).map Prod.fst) = true := by
                    cases hto : tailOut with
                    | nil => simp [SortedLt, hdiv_lt]
                    | cons hd tl =>
                        rcases htail_src hd.1 (by simp [hto]) with ⟨c, hc_mem, hceq⟩
                        have hidx₂_lt_c : idx₂ < c :=
                          sortedLt_head_lt (sortedLt_tail hsort) hc_mem
                        have hlt_div : idx₁ / 2 < hd.1 := by omega
                        simp only [List.map_cons, SortedLt, Bool.and_eq_true, decide_eq_true_eq]
                        rw [hto] at htail_sort
                        exact ⟨hlt_div, htail_sort⟩
                  have hpre := clean_lookupPreimage_of_mem H hcl (Log.lookup_eq_some_mem hlook) T.nodeIdx_hash
                  refine ⟨fun _ => List.cons_ne_nil _ _, hsort_out, ?_, ?_⟩
                  · intro a ha
                    rcases List.mem_cons.mp ha with rfl | hta
                    · exact ⟨idx₁, by simp, rfl⟩
                    · rcases htail_src a hta with ⟨c, hc, hca⟩
                      exact ⟨c, by simp [hc], hca⟩
                  · intro idx dg hmem
                    rcases List.mem_cons.mp hmem with h1 | h23
                    · have ⟨e1, e2⟩ := Prod.mk.inj h1
                      subst idx dg
                      have hnodd : decide (idx₁ % 2 = 1) = false := decide_eq_false (by omega)
                      exact ⟨_, List.mem_cons_self, dg₁, dg₂,
                        by simp [hpre, decodeNode_eq_some], by simp [hnodd]⟩
                    · rcases List.mem_cons.mp h23 with h2 | hrest_mem
                      · have ⟨e1, e2⟩ := Prod.mk.inj h2
                        subst idx dg
                        have hdiv_eq : idx₂ / 2 = idx₁ / 2 := by omega
                        have hodd : decide (idx₂ % 2 = 1) = true := decide_eq_true (by omega)
                        refine ⟨H.outDigest T.nodeIdx T.nodeIdx_hash y, ?_, dg₁, dg₂,
                          by simp [hpre, decodeNode_eq_some], by simp [hodd]⟩
                        rw [hdiv_eq]
                        exact List.mem_cons_self
                      · rcases htail_mem idx dg hrest_mem with ⟨pDg, hpMem, hL, hR, hdec, hside⟩
                        exact ⟨pDg, List.mem_cons_of_mem _ hpMem, hL, hR, hdec, hside⟩
  | case5 idx₁ dg₁ idx₂ dg₂ rest hnot_pair =>
      have hcond_false : (decide (idx₁ % 2 = 0) && decide (idx₂ = idx₁ + 1)) = false :=
        Bool.eq_false_iff.mpr hnot_pair
      simp [stepMultiLevel, hcond_false, Pure.pure, Log.runOnLog] at hstep
  | case6 idx₁ dg₁ idx₂ dg₂ rest hnot_pair sib sibsRest ih =>
      have hnp : ¬ (idx₁ % 2 = 0 ∧ idx₂ = idx₁ + 1) := by
        simpa [Bool.and_eq_true] using hnot_pair
      have hcond_false : (decide (idx₁ % 2 = 0) && decide (idx₂ = idx₁ + 1)) = false :=
        Bool.eq_false_iff.mpr hnot_pair
      simp only [stepMultiLevel, hcond_false, Bool.false_eq_true, ↓reduceIte,
        Log.runOnLog_bind, VAlgo.call, Log.runOnLog] at hstep
      let pair := if idx₁ % 2 = 0 then (dg₁, sib) else (sib, dg₁)
      cases hlook : Log.lookup ℓ T.nodeIdx (T.encodeNode pair) with
      | none => simp [pair, hlook] at hstep
      | some y =>
          simp only [pair, hlook, Option.bind_some] at hstep
          cases hrec : Log.runOnLog ℓ (stepMultiLevel T ((idx₂, dg₂) :: rest) sibsRest) with
          | none => simp [hrec] at hstep
          | some opt =>
              cases opt with
              | none => simp [hrec, Pure.pure, Log.runOnLog] at hstep
              | some res =>
                  rcases res with ⟨tailOut, sibsOut⟩
                  simp only [hrec, Option.bind_some, Pure.pure, Log.runOnLog,
                    Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl⟩
                  have hsort_tail : SortedLt (2 ^ (k + 1)) (((idx₂, dg₂) :: rest).map Prod.fst) = true :=
                    sortedLt_tail hsort
                  have ⟨htail_ne, htail_sort, htail_src, htail_mem⟩ := ih hsort_tail hrec
                  have hidx₁_lt_idx₂ : idx₁ < idx₂ := by
                    simp only [List.map_cons, SortedLt, Bool.and_eq_true, decide_eq_true_eq] at hsort
                    exact hsort.1
                  have hne_tail : tailOut ≠ [] := htail_ne (List.cons_ne_nil _ _)
                  have hsort_out : SortedLt (2 ^ k) (((idx₁ / 2, H.outDigest T.nodeIdx T.nodeIdx_hash y) :: tailOut).map Prod.fst) = true := by
                    cases hto : tailOut with
                    | nil => exact absurd hto hne_tail
                    | cons hd tl =>
                        rcases htail_src hd.1 (by simp [hto]) with ⟨c, hc_mem, hceq⟩
                        have hidx₂_le_c : idx₂ ≤ c := by
                          rcases List.mem_cons.mp hc_mem with rfl | hrs
                          · exact le_rfl
                          · exact le_of_lt (sortedLt_head_lt hsort_tail hrs)
                        have hlt_div : idx₁ / 2 < hd.1 := by omega
                        simp only [List.map_cons, SortedLt, Bool.and_eq_true, decide_eq_true_eq]
                        rw [hto] at htail_sort
                        exact ⟨hlt_div, htail_sort⟩
                  have hpre := clean_lookupPreimage_of_mem H hcl (Log.lookup_eq_some_mem hlook) T.nodeIdx_hash
                  refine ⟨fun _ => List.cons_ne_nil _ _, hsort_out, ?_, ?_⟩
                  · intro a ha
                    rcases List.mem_cons.mp ha with rfl | hta
                    · exact ⟨idx₁, by simp, rfl⟩
                    · rcases htail_src a hta with ⟨c, hc, hca⟩
                      exact ⟨c, List.mem_cons_of_mem _ hc, hca⟩
                  · intro idx dg hmem
                    rcases List.mem_cons.mp hmem with h1 | hrest_mem
                    · have ⟨e1, e2⟩ := Prod.mk.inj h1
                      subst idx dg
                      refine ⟨_, List.mem_cons_self, pair.1, pair.2, by simp [hpre, decodeNode_eq_some], ?_⟩
                      simp only [decide_eq_true_eq, pair]; split_ifs <;> first | rfl | omega
                    · rcases htail_mem idx dg hrest_mem with ⟨pDg, hpMem, hL, hR, hdec, hside⟩
                      exact ⟨pDg, List.mem_cons_of_mem _ hpMem, hL, hR, hdec, hside⟩

private theorem foldMultiLevels_spec {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {k : ℕ} {ℓ : Log O} (hcl : Clean H ℓ)
    {cur : List (ℕ × Digest)} {sibs : List Digest} {topIdx : ℕ} {top : Digest}
    (hne : cur ≠ [])
    (hsort : SortedLt (2 ^ k) (cur.map Prod.fst) = true)
    (hfold : Log.runOnLog ℓ (foldMultiLevels T k cur sibs) = some (some ([(topIdx, top)], []))) :
    ∀ idx dg, (idx, dg) ∈ cur → extractDigest T ℓ top (BitPath.ofNat k idx) = some dg := by
  induction k generalizing cur sibs with
  | zero =>
      simp only [foldMultiLevels, Pure.pure, Log.runOnLog, Option.some.injEq, Prod.mk.injEq] at hfold
      rcases hfold with ⟨rfl, rfl⟩
      intro idx dg hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      rfl
  | succ k ih =>
      simp only [foldMultiLevels, Log.runOnLog_bind] at hfold
      cases hst : Log.runOnLog ℓ (stepMultiLevel T cur sibs) with
      | none => simp [hst] at hfold
      | some opt =>
          cases opt with
          | none => simp [hst, Pure.pure, Log.runOnLog] at hfold
          | some res =>
              rcases res with ⟨next, sibs'⟩
              simp only [hst, Option.bind_some] at hfold
              have ⟨hne_imp, hnext_sort, _, hmem_next⟩ := stepMultiLevel_spec T hcl hsort hst
              have hih := ih (hne_imp hne) hnext_sort hfold
              intro idx dg hmem
              have hlt : idx < 2 ^ (k + 1) :=
                sortedLt_mem_lt hsort (List.mem_map.mpr ⟨(idx, dg), hmem, rfl⟩)
              rcases hmem_next idx dg hmem with ⟨pDg, hpMem, hL, hR, hdec, hside⟩
              rw [BitPath.ofNat_succ_eq_snoc k idx hlt, extractDigest_snoc,
                  hih (idx / 2) pDg hpMem]
              simp [hdec]
              simpa using hside

private theorem hashMultiLeaves_spec {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {ℓ : Log O} (hcl : Clean H ℓ)
    {entries : List (ℕ × Val)} {leaves : List (ℕ × Digest)}
    (hrun : Log.runOnLog ℓ (hashMultiLeaves T entries) = some leaves) :
    leaves.map Prod.fst = entries.map Prod.fst ∧
    ∀ idx v, (idx, v) ∈ entries →
      ∃ dg, (idx, dg) ∈ leaves ∧ (lookupPreimage H ℓ dg).bind (decodeLeaf T) = some v := by
  induction entries generalizing leaves with
  | nil =>
      simp only [hashMultiLeaves, Pure.pure, Log.runOnLog, Option.some.injEq] at hrun
      subst hrun
      exact ⟨rfl, fun _ _ h => by cases h⟩
  | cons hd rest ih =>
      rcases hd with ⟨idx, v⟩
      simp only [hashMultiLeaves, Log.runOnLog_bind, VAlgo.call, Log.runOnLog] at hrun
      cases hlook : Log.lookup ℓ T.leafIdx (T.encodeLeaf v) with
      | none => simp [hlook] at hrun
      | some y =>
          simp only [hlook, Option.bind_some] at hrun
          cases htail : Log.runOnLog ℓ (hashMultiLeaves T rest) with
          | none => simp [htail] at hrun
          | some tailLeaves =>
              simp only [htail, Option.bind_some, Pure.pure, Log.runOnLog, Option.some.injEq] at hrun
              subst hrun
              have ⟨hfst, hmem_rest⟩ := ih htail
              have hpre := clean_lookupPreimage_of_mem H hcl (Log.lookup_eq_some_mem hlook) T.leafIdx_hash
              refine ⟨by simp [hfst], ?_⟩
              intro idx' v' hmem
              rcases List.mem_cons.mp hmem with hhead | hr
              · cases hhead
                exact ⟨H.outDigest T.leafIdx T.leafIdx_hash y, List.mem_cons_self,
                  by simp [hpre, decodeLeaf_eq_some]⟩
              · rcases hmem_rest idx' v' hr with ⟨dg, hdg_mem, hdec⟩
                exact ⟨dg, List.mem_cons_of_mem _ hdg_mem, hdec⟩

/-- **Deduplicated Multiproof Binding Consistency:**
on any clean log `Clean H ℓ`, if `verifyMultiproof T d root entries siblings` accepts, then
every `(idx, v) ∈ entries` satisfies `idx < 2 ^ d` and agrees with `extractNode T ℓ root`! -/
theorem verifyMultiproof_consistent {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {d : ℕ} {ℓ : Log O} (hcl : Clean H ℓ) {root : Digest}
    {entries : List (ℕ × Val)} {siblings : List Digest}
    (hver : Log.runOnLog ℓ (verifyMultiproof T d root entries siblings) = some true) :
    ∀ idx v, (idx, v) ∈ entries →
      idx < 2 ^ d ∧ extractNode T ℓ root (BitPath.ofNat d idx) = some v := by
  cases entries with
  | nil => intro _ _ h; cases h
  | cons hd tl =>
      unfold verifyMultiproof at hver
      by_cases hsort : SortedLt (2 ^ d) (List.map Prod.fst (hd :: tl)) = true
      · simp only [hsort, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Log.runOnLog_bind] at hver
        cases hleaves : Log.runOnLog ℓ (hashMultiLeaves T (hd :: tl)) with
        | none => simp [hleaves] at hver
        | some leaves =>
            simp only [hleaves, Option.bind_some] at hver
            have ⟨hfst, hleaf_mem⟩ := hashMultiLeaves_spec T hcl hleaves
            have hne_leaves : leaves ≠ [] := by
              intro hnil; rw [hnil] at hfst; simp at hfst
            have hsort_leaves : SortedLt (2 ^ d) (leaves.map Prod.fst) = true := by
              rwa [hfst]
            cases hfold : Log.runOnLog ℓ (foldMultiLevels T d leaves siblings) with
            | none => simp [hfold] at hver
            | some opt =>
                cases opt with
                | none => simp [hfold, Pure.pure, Log.runOnLog] at hver
                | some res =>
                    rcases res with ⟨topList, remSibs⟩
                    cases topList with
                    | nil => simp [hfold, Pure.pure, Log.runOnLog] at hver
                    | cons topPair topRest =>
                        cases topRest with
                        | cons _ _ => simp [hfold, Pure.pure, Log.runOnLog] at hver
                        | nil =>
                            cases remSibs with
                            | cons _ _ => simp [hfold, Pure.pure, Log.runOnLog] at hver
                            | nil =>
                                rcases topPair with ⟨topIdx, top⟩
                                simp only [hfold, Option.bind_some, Pure.pure, Log.runOnLog,
                                  Option.some.injEq, decide_eq_true_eq] at hver
                                subst hver
                                have hsub := foldMultiLevels_spec T hcl hne_leaves hsort_leaves hfold
                                intro idx v hmem
                                refine ⟨sortedLt_mem_lt hsort (List.mem_map.mpr ⟨(idx, v), hmem, rfl⟩), ?_⟩
                                rcases hleaf_mem idx v hmem with ⟨dg, hdg, hdec⟩
                                rw [extractNode_eq_extractDigest_bind, hsub idx dg hdg,
                                    Option.bind_some, hdec]
      · simp only [List.map_cons] at hsort
        have hsf : SortedLt (2 ^ d) (hd.1 :: List.map Prod.fst tl) = false :=
          Bool.eq_false_iff.mpr hsort
        simp [hsf, Pure.pure, Log.runOnLog] at hver

/-! ## 6. Standard Binary Merkle Base Oracles -/

inductive BinaryIdx : Type where
  | leaf
  | node
  deriving DecidableEq

noncomputable abbrev binaryOracles (Digest Val : Type) [Fintype Digest] [Nonempty Digest] : Oracles where
  Idx := BinaryIdx
  In
    | .leaf => Val
    | .node => Digest × Digest
  Out _ := Digest
  dist _ _ := Draw.uniform Digest

noncomputable def binaryHash (Digest Val : Type) [Fintype Digest] [Nonempty Digest] :
    DigestHash (binaryOracles Digest Val) Digest where
  IsHash _ := True
  outDigest _ _ y := y
  refs
    | .leaf, _ => ∅
    | .node, (hL, hR) => {hL, hR}
  pMax := (Fintype.card Digest : ℝ)⁻¹
  pMax_nonneg := inv_nonneg.mpr (Nat.cast_nonneg _)
  digest_prob_le := fun _ _ _ d => by
    change (Draw.uniform Digest).prob (fun y => y = d) ≤ _
    rw [Draw.prob_uniform_eq]

theorem binaryHash_hMax (Digest Val : Type) [Fintype Digest] [Nonempty Digest] :
    ∀ i, (binaryHash Digest Val).IsHash i → ∀ k, ((binaryHash Digest Val).refs i k).card ≤ 2 := by
  intro i _ k
  cases i with
  | leaf => simp [binaryHash]
  | node => rcases k with ⟨l, r⟩; exact (Finset.card_insert_le l {r}).trans (by simp)

theorem binaryHash_rMax (Digest Val : Type) [Fintype Digest] [Nonempty Digest] :
    ∀ i, ¬ (binaryHash Digest Val).IsHash i → ∀ k, ((binaryHash Digest Val).refs i k).card ≤ 0 :=
  fun _ hi _ => False.elim (hi trivial)

noncomputable def binaryTreeSpec (Digest Val : Type) [Fintype Digest] [Nonempty Digest] :
    TreeSpec (binaryHash Digest Val) Val where
  leafIdx := .leaf
  leafIdx_hash := trivial
  encodeLeaf := _root_.id
  encodeLeaf_inj := Function.injective_id
  nodeIdx := .node
  nodeIdx_hash := trivial
  encodeNode := _root_.id
  encodeNode_inj := Function.injective_id
  node_refs := fun hL hR => by simp [binaryHash]

/-! ## 7. Multiproof Non-Hash Independence & Clean Backward Stability -/

private def VAlgoUsesHashOnly (H : DigestHash O Digest) {α : Type} : VAlgo O α → Prop
  | .pure _ => True
  | .query j _ k => H.IsHash j ∧ ∀ y, VAlgoUsesHashOnly H (k y)

private theorem VAlgoUsesHashOnly.bind {H : DigestHash O Digest} {α β : Type}
    {p : VAlgo O α} {f : α → VAlgo O β}
    (hp : VAlgoUsesHashOnly H p) (hf : ∀ a, VAlgoUsesHashOnly H (f a)) :
    VAlgoUsesHashOnly H (p >>= f) := by
  induction p with
  | pure a => exact hf a
  | query j x k ih => exact ⟨hp.1, fun y => ih y (hp.2 y)⟩

private theorem VAlgoUsesHashOnly.runOnLog_nonHash {H : DigestHash O Digest} {α : Type}
    {p : VAlgo O α} (hp : VAlgoUsesHashOnly H p)
    (ℓ : Log O) (i : O.Idx) (k : O.In i) (y : O.Out i) (hnh : ¬ H.IsHash i) :
    Log.runOnLog (Log.snoc ℓ i k y) p = Log.runOnLog ℓ p := by
  induction p with
  | pure _ => rfl
  | query j x cont ih =>
      have hne : (⟨i, k⟩ : Oracles.Key O) ≠ ⟨j, x⟩ := fun heq => by
        have hj : i = j := congrArg Sigma.fst heq
        exact hnh (hj ▸ hp.1)
      simp only [Log.runOnLog, Log.lookup_snoc_ne hne]
      cases Log.lookup ℓ j x with
      | none => rfl
      | some out => exact ih out (hp.2 out)

private theorem usesHashOnly_hashMultiLeaves {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) (entries : List (ℕ × Val)) :
    VAlgoUsesHashOnly H (hashMultiLeaves T entries) := by
  induction entries with
  | nil => trivial
  | cons hd rest ih =>
      rcases hd with ⟨idx, v⟩
      exact VAlgoUsesHashOnly.bind ⟨T.leafIdx_hash, fun _ => trivial⟩ fun _ =>
        VAlgoUsesHashOnly.bind ih fun _ => trivial

private theorem usesHashOnly_stepMultiLevel {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) (cur : List (ℕ × Digest)) (sibs : List Digest) :
    VAlgoUsesHashOnly H (stepMultiLevel T cur sibs) := by
  induction cur, sibs using stepMultiLevel.induct with
  | case1 _ => trivial
  | case2 _ => trivial
  | case3 _ _ _ _ =>
      exact VAlgoUsesHashOnly.bind ⟨T.nodeIdx_hash, fun _ => trivial⟩ fun _ => trivial
  | case4 _ _ _ _ _ _ hpair ih =>
      simp only [stepMultiLevel, hpair, ↓reduceIte]
      exact VAlgoUsesHashOnly.bind ⟨T.nodeIdx_hash, fun _ => trivial⟩ fun _ =>
        VAlgoUsesHashOnly.bind ih fun opt => by cases opt <;> trivial
  | case5 _ _ _ _ _ hnot_pair =>
      have hcond_false : (decide (_ % 2 = 0) && decide (_ = _ + 1)) = false :=
        Bool.eq_false_iff.mpr hnot_pair
      simp only [stepMultiLevel, hcond_false]; trivial
  | case6 _ _ _ _ _ hnot_pair _ _ ih =>
      have hcond_false : (decide (_ % 2 = 0) && decide (_ = _ + 1)) = false :=
        Bool.eq_false_iff.mpr hnot_pair
      simp only [stepMultiLevel, hcond_false, Bool.false_eq_true, ↓reduceIte]
      exact VAlgoUsesHashOnly.bind ⟨T.nodeIdx_hash, fun _ => trivial⟩ fun _ =>
        VAlgoUsesHashOnly.bind ih fun opt => by cases opt <;> trivial

private theorem usesHashOnly_foldMultiLevels {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) (d : ℕ) (cur : List (ℕ × Digest)) (sibs : List Digest) :
    VAlgoUsesHashOnly H (foldMultiLevels T d cur sibs) := by
  induction d generalizing cur sibs with
  | zero => trivial
  | succ d ih =>
      exact VAlgoUsesHashOnly.bind (usesHashOnly_stepMultiLevel T cur sibs) fun opt => by
        cases opt with
        | none => trivial
        | some res => exact ih res.1 res.2

theorem verifyMultiproof_nonHash {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    (ℓ : Log O) (i : O.Idx) (k : O.In i) (y : O.Out i) (hnh : ¬ H.IsHash i)
    (d : ℕ) (root : Digest) (entries : List (ℕ × Val)) (siblings : List Digest) :
    Log.runOnLog (Log.snoc ℓ i k y) (verifyMultiproof T d root entries siblings) =
      Log.runOnLog ℓ (verifyMultiproof T d root entries siblings) := by
  refine VAlgoUsesHashOnly.runOnLog_nonHash ?_ ℓ i k y hnh
  cases entries with
  | nil => trivial
  | cons hd tl =>
      unfold verifyMultiproof
      split_ifs
      · trivial
      · exact VAlgoUsesHashOnly.bind (usesHashOnly_hashMultiLeaves T (hd :: tl)) fun leaves =>
          VAlgoUsesHashOnly.bind (usesHashOnly_foldMultiLevels T d leaves siblings) fun _ => by
            split <;> trivial

private theorem stepMultiLevel_clean_backward {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) {ℓ : Log O} (hnd : Log.NodupKeys ℓ)
    {i : O.Idx} {k : O.In i} {y : O.Out i}
    (hcl' : Clean H (Log.snoc ℓ i k y))
    {cur next : List (ℕ × Digest)} {sibs sibs' : List Digest}
    (hnext_seen : ∀ p ∈ next, p.2 ∈ seen H ℓ)
    (h : Log.runOnLog (Log.snoc ℓ i k y) (stepMultiLevel T cur sibs) = some (some (next, sibs'))) :
    (∀ p ∈ cur, p.2 ∈ seen H ℓ) ∧
      Log.runOnLog ℓ (stepMultiLevel T cur sibs) = some (some (next, sibs')) := by
  have hstep := ((clean_snoc H ℓ i k y).mp hcl').2
  induction cur, sibs using stepMultiLevel.induct generalizing next sibs' with
  | case1 sibs =>
      simp only [stepMultiLevel, Pure.pure, Log.runOnLog, Option.some.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, rfl, rfl⟩
  | case2 x => simp [stepMultiLevel, Pure.pure, Log.runOnLog] at h
  | case3 idx dg sib sibsRest =>
      simp only [stepMultiLevel, Log.runOnLog_bind, VAlgo.call, Log.runOnLog] at h ⊢
      let pair := if idx % 2 = 0 then (dg, sib) else (sib, dg)
      cases hlook : Log.lookup (Log.snoc ℓ i k y) T.nodeIdx (T.encodeNode pair) with
      | none => simp [pair, hlook] at h
      | some out =>
          simp only [pair, hlook, Option.bind_some, Pure.pure, Log.runOnLog,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hout_seen : H.outDigest T.nodeIdx T.nodeIdx_hash out ∈ seen H ℓ :=
            hnext_seen _ List.mem_cons_self
          rcases List.mem_append.mp (Log.lookup_eq_some_mem hlook) with hold | hsing
          · have hlook_old := (Log.lookup_eq_some_iff_mem hnd).mpr hold
            have hdg_seen : dg ∈ seen H ℓ := by
              refine (mem_seen_iff H ℓ dg).mpr ⟨_, hold, refs_subset_entryDigests H _ ?_⟩
              by_cases he : idx % 2 = 0 <;> simp only [pair, he, ↓reduceIte]
              · exact (T.node_refs dg sib).1
              · exact (T.node_refs sib dg).2
            refine ⟨fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hdg_seen, ?_⟩
            simp [pair, hlook_old, Pure.pure, Log.runOnLog]
          · simp only [List.mem_singleton] at hsing; cases hsing
            exact absurd (Finset.mem_union_left _ hout_seen) (hstep T.nodeIdx_hash)
  | case4 idx₁ dg₁ idx₂ dg₂ rest sibs hpair ih =>
      simp only [stepMultiLevel, hpair, ↓reduceIte, Log.runOnLog_bind, VAlgo.call, Log.runOnLog] at h ⊢
      cases hlook : Log.lookup (Log.snoc ℓ i k y) T.nodeIdx (T.encodeNode (dg₁, dg₂)) with
      | none => simp [hlook] at h
      | some out =>
          simp only [hlook, Option.bind_some] at h
          cases hrec : Log.runOnLog (Log.snoc ℓ i k y) (stepMultiLevel T rest sibs) with
          | none => simp [hrec] at h
          | some opt =>
              cases opt with
              | none => simp [hrec, Pure.pure, Log.runOnLog] at h
              | some res =>
                  rcases res with ⟨tailOut, sibsOut⟩
                  simp only [hrec, Option.bind_some, Pure.pure, Log.runOnLog,
                    Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hout_seen : H.outDigest T.nodeIdx T.nodeIdx_hash out ∈ seen H ℓ :=
                    hnext_seen _ List.mem_cons_self
                  rcases List.mem_append.mp (Log.lookup_eq_some_mem hlook) with hold | hsing
                  · have hlook_old := (Log.lookup_eq_some_iff_mem hnd).mpr hold
                    have hdg₁ : dg₁ ∈ seen H ℓ :=
                      (mem_seen_iff H ℓ dg₁).mpr ⟨_, hold, refs_subset_entryDigests H _ (T.node_refs dg₁ dg₂).1⟩
                    have hdg₂ : dg₂ ∈ seen H ℓ :=
                      (mem_seen_iff H ℓ dg₂).mpr ⟨_, hold, refs_subset_entryDigests H _ (T.node_refs dg₁ dg₂).2⟩
                    have ⟨hrest_seen, hrec_old⟩ :=
                      ih (fun p hp => hnext_seen p (List.mem_cons_of_mem _ hp)) hrec
                    refine ⟨fun p hp => ?_, ?_⟩
                    · rcases List.mem_cons.mp hp with rfl | h23
                      · exact hdg₁
                      · rcases List.mem_cons.mp h23 with rfl | hr
                        · exact hdg₂
                        · exact hrest_seen p hr
                    · simp [hlook_old, hrec_old, Pure.pure, Log.runOnLog]
                  · simp only [List.mem_singleton] at hsing; cases hsing
                    exact absurd (Finset.mem_union_left _ hout_seen) (hstep T.nodeIdx_hash)
  | case5 idx₁ dg₁ idx₂ dg₂ rest hnot_pair =>
      have hcond_false : (decide (idx₁ % 2 = 0) && decide (idx₂ = idx₁ + 1)) = false :=
        Bool.eq_false_iff.mpr hnot_pair
      simp [stepMultiLevel, hcond_false, Pure.pure, Log.runOnLog] at h
  | case6 idx₁ dg₁ idx₂ dg₂ rest hnot_pair sib sibsRest ih =>
      have hcond_false : (decide (idx₁ % 2 = 0) && decide (idx₂ = idx₁ + 1)) = false :=
        Bool.eq_false_iff.mpr hnot_pair
      simp only [stepMultiLevel, hcond_false, Bool.false_eq_true, ↓reduceIte,
        Log.runOnLog_bind, VAlgo.call, Log.runOnLog] at h ⊢
      let pair := if idx₁ % 2 = 0 then (dg₁, sib) else (sib, dg₁)
      cases hlook : Log.lookup (Log.snoc ℓ i k y) T.nodeIdx (T.encodeNode pair) with
      | none => simp [pair, hlook] at h
      | some out =>
          simp only [pair, hlook, Option.bind_some] at h
          cases hrec : Log.runOnLog (Log.snoc ℓ i k y) (stepMultiLevel T ((idx₂, dg₂) :: rest) sibsRest) with
          | none => simp [hrec] at h
          | some opt =>
              cases opt with
              | none => simp [hrec, Pure.pure, Log.runOnLog] at h
              | some res =>
                  rcases res with ⟨tailOut, sibsOut⟩
                  simp only [hrec, Option.bind_some, Pure.pure, Log.runOnLog,
                    Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hout_seen : H.outDigest T.nodeIdx T.nodeIdx_hash out ∈ seen H ℓ :=
                    hnext_seen _ List.mem_cons_self
                  rcases List.mem_append.mp (Log.lookup_eq_some_mem hlook) with hold | hsing
                  · have hlook_old := (Log.lookup_eq_some_iff_mem hnd).mpr hold
                    have hdg₁ : dg₁ ∈ seen H ℓ := by
                      refine (mem_seen_iff H ℓ dg₁).mpr ⟨_, hold, refs_subset_entryDigests H _ ?_⟩
                      by_cases he : idx₁ % 2 = 0 <;> simp only [pair, he, ↓reduceIte]
                      · exact (T.node_refs dg₁ sib).1
                      · exact (T.node_refs sib dg₁).2
                    have ⟨hrest_seen, hrec_old⟩ :=
                      ih (fun p hp => hnext_seen p (List.mem_cons_of_mem _ hp)) hrec
                    refine ⟨fun p hp => ?_, ?_⟩
                    · rcases List.mem_cons.mp hp with rfl | hr
                      · exact hdg₁
                      · exact hrest_seen p hr
                    · simp [pair, hlook_old, hrec_old, Pure.pure, Log.runOnLog]
                  · simp only [List.mem_singleton] at hsing; cases hsing
                    exact absurd (Finset.mem_union_left _ hout_seen) (hstep T.nodeIdx_hash)

private theorem foldMultiLevels_clean_backward {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) {ℓ : Log O} (hnd : Log.NodupKeys ℓ)
    {i : O.Idx} {k : O.In i} {y : O.Out i}
    (hcl' : Clean H (Log.snoc ℓ i k y))
    {d : ℕ} {cur endOut : List (ℕ × Digest)} {sibs endSibs : List Digest}
    (hend_seen : ∀ p ∈ endOut, p.2 ∈ seen H ℓ)
    (h : Log.runOnLog (Log.snoc ℓ i k y) (foldMultiLevels T d cur sibs) = some (some (endOut, endSibs))) :
    (∀ p ∈ cur, p.2 ∈ seen H ℓ) ∧
      Log.runOnLog ℓ (foldMultiLevels T d cur sibs) = some (some (endOut, endSibs)) := by
  induction d generalizing cur sibs with
  | zero =>
      simp only [foldMultiLevels, Pure.pure, Log.runOnLog, Option.some.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hend_seen, rfl, rfl⟩
  | succ d ih =>
      simp only [foldMultiLevels, Log.runOnLog_bind] at h ⊢
      cases hst : Log.runOnLog (Log.snoc ℓ i k y) (stepMultiLevel T cur sibs) with
      | none => simp [hst] at h
      | some opt =>
          cases opt with
          | none => simp [hst, Pure.pure, Log.runOnLog] at h
          | some res =>
              rcases res with ⟨next, sibs'⟩
              simp only [hst, Option.bind_some] at h
              have ⟨hnext_seen, hfold_old⟩ := ih h
              have ⟨hcur_seen, hst_old⟩ := stepMultiLevel_clean_backward T hnd hcl' hnext_seen hst
              refine ⟨hcur_seen, ?_⟩
              rw [hst_old, Option.bind_some, hfold_old]

private theorem hashMultiLeaves_clean_backward {H : DigestHash O Digest} {Val : Type}
    (T : TreeSpec H Val) {ℓ : Log O} (hnd : Log.NodupKeys ℓ)
    {i : O.Idx} {k : O.In i} {y : O.Out i}
    (hcl' : Clean H (Log.snoc ℓ i k y))
    {entries : List (ℕ × Val)} {leaves : List (ℕ × Digest)}
    (hleaves_seen : ∀ p ∈ leaves, p.2 ∈ seen H ℓ)
    (h : Log.runOnLog (Log.snoc ℓ i k y) (hashMultiLeaves T entries) = some leaves) :
    Log.runOnLog ℓ (hashMultiLeaves T entries) = some leaves := by
  have hstep := ((clean_snoc H ℓ i k y).mp hcl').2
  induction entries generalizing leaves with
  | nil =>
      simp only [hashMultiLeaves, Pure.pure, Log.runOnLog] at h ⊢
      exact h
  | cons hd rest ih =>
      rcases hd with ⟨idx, v⟩
      simp only [hashMultiLeaves, Log.runOnLog_bind, VAlgo.call, Log.runOnLog] at h ⊢
      cases hlook : Log.lookup (Log.snoc ℓ i k y) T.leafIdx (T.encodeLeaf v) with
      | none => simp [hlook] at h
      | some out =>
          simp only [hlook, Option.bind_some] at h
          cases htail : Log.runOnLog (Log.snoc ℓ i k y) (hashMultiLeaves T rest) with
          | none => simp [htail] at h
          | some tailLeaves =>
              simp only [htail, Option.bind_some, Pure.pure, Log.runOnLog, Option.some.injEq] at h
              subst h
              have hout_seen : H.outDigest T.leafIdx T.leafIdx_hash out ∈ seen H ℓ :=
                hleaves_seen _ List.mem_cons_self
              rcases List.mem_append.mp (Log.lookup_eq_some_mem hlook) with hold | hsing
              · have hlook_old := (Log.lookup_eq_some_iff_mem hnd).mpr hold
                have htail_old :=
                  ih (fun p hp => hleaves_seen p (List.mem_cons_of_mem _ hp)) htail
                simp [hlook_old, htail_old, Pure.pure, Log.runOnLog]
              · simp only [List.mem_singleton] at hsing; cases hsing
                exact absurd (Finset.mem_union_left _ hout_seen) (hstep T.leafIdx_hash)

theorem verifyMultiproof_clean_backward {H : DigestHash O Digest} {Val : Type} (T : TreeSpec H Val)
    {d : ℕ} {ℓ : Log O} (hnd : Log.NodupKeys ℓ) {i : O.Idx} {k : O.In i} {y : O.Out i}
    (hcl' : Clean H (Log.snoc ℓ i k y)) {root : Digest} (hseen : root ∈ seen H ℓ)
    {entries : List (ℕ × Val)} {siblings : List Digest}
    (h : Log.runOnLog (Log.snoc ℓ i k y) (verifyMultiproof T d root entries siblings) = some true) :
    Log.runOnLog ℓ (verifyMultiproof T d root entries siblings) = some true := by
  cases entries with
  | nil => exact h
  | cons hd tl =>
      unfold verifyMultiproof at h ⊢
      by_cases hsort : SortedLt (2 ^ d) (List.map Prod.fst (hd :: tl)) = true
      · simp only [hsort, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Log.runOnLog_bind] at h ⊢
        cases hleaves : Log.runOnLog (Log.snoc ℓ i k y) (hashMultiLeaves T (hd :: tl)) with
        | none => simp [hleaves] at h
        | some leaves =>
            simp only [hleaves, Option.bind_some] at h
            cases hfold : Log.runOnLog (Log.snoc ℓ i k y) (foldMultiLevels T d leaves siblings) with
            | none => simp [hfold] at h
            | some opt =>
                cases opt with
                | none => simp [hfold, Pure.pure, Log.runOnLog] at h
                | some res =>
                    rcases res with ⟨topList, remSibs⟩
                    cases topList with
                    | nil => simp [hfold, Pure.pure, Log.runOnLog] at h
                    | cons topPair topRest =>
                        cases topRest with
                        | cons _ _ => simp [hfold, Pure.pure, Log.runOnLog] at h
                        | nil =>
                            cases remSibs with
                            | cons _ _ => simp [hfold, Pure.pure, Log.runOnLog] at h
                            | nil =>
                                rcases topPair with ⟨topIdx, top⟩
                                simp only [hfold, Option.bind_some, Pure.pure, Log.runOnLog,
                                  Option.some.injEq, decide_eq_true_eq] at h
                                subst h
                                have ⟨hleaves_seen, hfold_old⟩ :=
                                  foldMultiLevels_clean_backward T hnd hcl'
                                    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hseen)
                                    hfold
                                have hleaves_old :=
                                  hashMultiLeaves_clean_backward T hnd hcl' hleaves_seen hleaves
                                rw [hleaves_old, Option.bind_some, hfold_old]
                                simp [Pure.pure, Log.runOnLog]
      · simp only [List.map_cons] at hsort
        have hsf : SortedLt (2 ^ d) (hd.1 :: List.map Prod.fst tl) = false :=
          Bool.eq_false_iff.mpr hsort
        simp [hsf, Pure.pure, Log.runOnLog] at h

/-! ## 8. Seeded Collision Cleanliness (`CleanSeed`, avoiding initial `s₀`) -/

/-- Single-step collision/cycle avoidance including an initial fixed seed digest `s₀`. -/
def NoHitSeed (s₀ : Digest) (H : DigestHash O Digest) (ℓ : Log O)
    (i : O.Idx) (k : O.In i) (y : O.Out i) : Prop :=
  ∀ hi : H.IsHash i, H.outDigest i hi y ∉ insert s₀ (seen H ℓ ∪ H.refs i k)

/-- Prefix-indexed seeded cleanliness along a suffix of fresh log entries. -/
def CleanSeedFrom (s₀ : Digest) (H : DigestHash O Digest) (pref : Log O) : Log O → Prop
  | [] => True
  | Entry.mk i k y :: rest =>
      NoHitSeed s₀ H pref i k y ∧ CleanSeedFrom s₀ H (Log.snoc pref i k y) rest

/-- Global seeded cleanliness: `Clean H ℓ` AND no hash output in `ℓ` ever hits `s₀`. -/
def CleanSeed (s₀ : Digest) (H : DigestHash O Digest) (ℓ : Log O) : Prop :=
  CleanSeedFrom s₀ H [] ℓ

theorem cleanSeedFrom_append (s₀ : Digest) (H : DigestHash O Digest) (pref ℓ₁ ℓ₂ : Log O) :
    CleanSeedFrom s₀ H pref (ℓ₁ ++ ℓ₂) ↔
      CleanSeedFrom s₀ H pref ℓ₁ ∧ CleanSeedFrom s₀ H (pref ++ ℓ₁) ℓ₂ := by
  induction ℓ₁ generalizing pref with
  | nil => simp [CleanSeedFrom]
  | cons e rest ih =>
      rcases e with ⟨i, k, y⟩
      simp only [List.cons_append, CleanSeedFrom, Log.snoc, ih, List.append_assoc,
        List.nil_append, and_assoc]

theorem cleanSeed_snoc (s₀ : Digest) (H : DigestHash O Digest) (ℓ : Log O)
    (i : O.Idx) (k : O.In i) (y : O.Out i) :
    CleanSeed s₀ H (Log.snoc ℓ i k y) ↔ CleanSeed s₀ H ℓ ∧ NoHitSeed s₀ H ℓ i k y := by
  unfold CleanSeed Log.snoc
  rw [cleanSeedFrom_append, List.nil_append]
  simp [CleanSeedFrom]

theorem cleanSeed_clean (s₀ : Digest) (H : DigestHash O Digest) {ℓ : Log O}
    (hcl : CleanSeed s₀ H ℓ) : Clean H ℓ := by
  induction ℓ using List.reverseRecOn with
  | nil => trivial
  | append_singleton ℓ e ih =>
      rcases e with ⟨i, k, y⟩
      have h := (cleanSeed_snoc s₀ H ℓ i k y).mp hcl
      exact (clean_snoc H ℓ i k y).mpr ⟨ih h.1, fun hi hmem => h.2 hi (Finset.mem_insert_of_mem hmem)⟩

theorem evalMean_of_not_cleanSeed_eq_zero (s₀ : Digest) (H : DigestHash O Digest) {α : Type}
    (p : PAlgo O α) (ℓ : Log O) (hnot : ¬ CleanSeed s₀ H ℓ) (Φ : Log O → α → ℝ) :
    evalMean p ℓ (fun ℓ' a => if CleanSeed s₀ H ℓ' then Φ ℓ' a else 0) = 0 := by
  induction p generalizing ℓ with
  | pure a => simp [evalMean, hnot]
  | sample d k ih =>
      simp only [evalMean]
      refine (d.mean_congr fun b _ => ih b ℓ hnot).trans (d.mean_const 0)
  | query i x k ih =>
      simp only [evalMean]
      cases hlook : Log.lookup ℓ i x with
      | some y => exact ih y ℓ hnot
      | none =>
          refine ((O.dist i x).mean_congr fun y _ => ih y (Log.snoc ℓ i x y) (fun h =>
            hnot ((cleanSeed_snoc s₀ H ℓ i x y).mp h).1)).trans ((O.dist i x).mean_const 0)

/-- Event that some hash entry in `ℓ` outputs the fixed initial seed digest `s₀`. -/
def HitSeed (s₀ : Digest) (H : DigestHash O Digest) (ℓ : Log O) : Prop :=
  ∃ e ∈ ℓ, ∃ hi : H.IsHash e.idx, H.outDigest e.idx hi e.output = s₀

theorem cleanSeed_iff (s₀ : Digest) (H : DigestHash O Digest) (ℓ : Log O) :
    CleanSeed s₀ H ℓ ↔ Clean H ℓ ∧ ¬ HitSeed s₀ H ℓ := by
  induction ℓ using List.reverseRecOn with
  | nil => simp [CleanSeed, CleanSeedFrom, Clean, CleanFrom, HitSeed]
  | append_singleton ℓ e ih =>
      rcases e with ⟨i, k, y⟩
      rw [show ℓ ++ [Entry.mk i k y] = Log.snoc ℓ i k y from rfl,
        cleanSeed_snoc, clean_snoc, ih]
      have hhit : HitSeed s₀ H (Log.snoc ℓ i k y) ↔
          HitSeed s₀ H ℓ ∨ ∃ hi : H.IsHash i, H.outDigest i hi y = s₀ := by
        unfold HitSeed Log.snoc
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨e', he' | rfl, hi, heq⟩
          · exact Or.inl ⟨e', he', hi, heq⟩
          · exact Or.inr ⟨hi, heq⟩
        · rintro (⟨e', he', hi, heq⟩ | ⟨hi, heq⟩)
          · exact ⟨e', Or.inl he', hi, heq⟩
          · exact ⟨Entry.mk i k y, Or.inr rfl, hi, heq⟩
      rw [hhit, not_or]
      constructor
      · rintro ⟨⟨hcl, hno⟩, hnh⟩
        refine ⟨⟨hcl, fun hi hmem => hnh hi (Finset.mem_insert_of_mem hmem)⟩,
          hno, fun ⟨hi, heq⟩ => hnh hi (by rw [heq]; exact Finset.mem_insert_self s₀ _)⟩
      · rintro ⟨⟨hcl, hstep⟩, hno, hne⟩
        refine ⟨⟨hcl, hno⟩, fun hi hmem => ?_⟩
        rcases Finset.mem_insert.mp hmem with heq | hseen
        · exact hne ⟨hi, heq⟩
        · exact hstep hi hseen

private theorem hasDrift_hitSeed (s₀ : Digest) (H : DigestHash O Digest) :
    HasDrift (fun ℓ => if HitSeed s₀ H ℓ then (1 : ℝ) else 0)
      (fun i _ _ => if H.IsHash i then H.pMax else 0) := by
  intro ℓ _ i k _
  by_cases hh : HitSeed s₀ H ℓ
  · have hzero : (O.dist i k).mean (fun y =>
          (if HitSeed s₀ H (Log.snoc ℓ i k y) then (1 : ℝ) else 0) -
            (if HitSeed s₀ H ℓ then (1 : ℝ) else 0)) = 0 := by
      refine ((O.dist i k).mean_congr fun y _ => ?_).trans ((O.dist i k).mean_const 0)
      have hh' : HitSeed s₀ H (Log.snoc ℓ i k y) := by
        rcases hh with ⟨e, he, hi, heq⟩
        exact ⟨e, List.mem_append_left _ he, hi, heq⟩
      simp [hh, hh']
    rw [hzero]
    dsimp only; simp [hh]
  · have hcongr : (O.dist i k).mean (fun y =>
          (if HitSeed s₀ H (Log.snoc ℓ i k y) then (1 : ℝ) else 0) -
            (if HitSeed s₀ H ℓ then (1 : ℝ) else 0)) =
        (O.dist i k).prob (fun y => ∃ hi : H.IsHash i, H.outDigest i hi y = s₀) := by
      unfold Draw.prob
      refine (O.dist i k).mean_congr fun y _ => ?_
      have hiff : HitSeed s₀ H (Log.snoc ℓ i k y) ↔
          ∃ hi : H.IsHash i, H.outDigest i hi y = s₀ := by
        unfold HitSeed Log.snoc
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨e', he' | rfl, hi, heq⟩
          · exact absurd ⟨e', he', hi, heq⟩ hh
          · exact ⟨hi, heq⟩
        · rintro ⟨hi, heq⟩
          exact ⟨Entry.mk i k y, Or.inr rfl, hi, heq⟩
      simp [hh, hiff]
    rw [hcongr]
    dsimp only
    simp only [hh, ↓reduceIte, sub_zero, mul_one]
    by_cases hi : H.IsHash i
    · have heq : (O.dist i k).prob (fun y => ∃ hi' : H.IsHash i, H.outDigest i hi' y = s₀) =
          (O.dist i k).prob (fun y => H.outDigest i hi y = s₀) := by
        unfold Draw.prob
        refine (O.dist i k).mean_congr fun y _ => ?_
        simp [hi]
      rw [heq]
      simp only [hi, ↓reduceIte]
      exact H.digest_prob_le i hi k s₀
    · have h0 : (O.dist i k).prob (fun y => ∃ hi' : H.IsHash i, H.outDigest i hi' y = s₀) = 0 := by
        unfold Draw.prob
        refine ((O.dist i k).mean_congr fun y _ => ?_).trans ((O.dist i k).mean_const 0)
        simp [hi]
      rw [h0]
      simp [hi]

/-- **Closed-Form Seeded Collision Bound:**
`Pr[¬ CleanSeed s₀ H ℓ'] ≤ 𝔼[collisionBound H hMax rMax ℓ' + hashCount H ℓ' * H.pMax]`. -/
theorem evalProb_not_cleanSeed_le (s₀ : Digest) (H : DigestHash O Digest)
    {hMax rMax : ℕ}
    (hHash : ∀ i, H.IsHash i → ∀ k, (H.refs i k).card ≤ hMax)
    (hOther : ∀ i, ¬ H.IsHash i → ∀ k, (H.refs i k).card ≤ rMax)
    {α : Type} (p : PAlgo O α) :
    evalProb p [] (fun ℓ' _ => ¬ CleanSeed s₀ H ℓ') ≤
      evalMean p [] (fun ℓ' _ => collisionBound H hMax rMax ℓ' + (hashCount H ℓ' : ℝ) * H.pMax) := by
  have hsplit : evalProb p [] (fun ℓ' _ => ¬ CleanSeed s₀ H ℓ') ≤
      evalProb p [] (fun ℓ' _ => ¬ Clean H ℓ') + evalProb p [] (fun ℓ' _ => HitSeed s₀ H ℓ') := by
    unfold evalProb
    rw [← evalMean.add]
    apply evalMean.mono
    intro ℓ' _
    dsimp only
    by_cases h1 : Clean H ℓ' <;> by_cases h2 : HitSeed s₀ H ℓ' <;> simp [cleanSeed_iff, h1, h2]
  have hclean := evalProb_not_clean_two_var_le H hHash hOther p
  have hhit : evalProb p [] (fun ℓ' _ => HitSeed s₀ H ℓ') ≤
      evalMean p [] (fun ℓ' _ => (hashCount H ℓ' : ℝ) * H.pMax) := by
    have hd := prob_event_le_drift (E := fun ℓ' (_ : α) => HitSeed s₀ H ℓ')
      (potential := fun ℓ' => if HitSeed s₀ H ℓ' then (1 : ℝ) else 0)
      (by simp [HitSeed])
      (fun ℓ' => by split_ifs <;> norm_num)
      (fun ℓ' _ h => by simp [h])
      (fun i _ _ => by split_ifs; exact H.pMax_nonneg; exact le_rfl)
      (hasDrift_hitSeed s₀ H) p
    refine hd.trans (evalMean.mono p [] fun ℓ' _ => ?_)
    rw [totalDrift_const]
    induction ℓ' using List.reverseRecOn with
    | nil => simp [totalWork, hashCount]
    | append_singleton ℓ e ih =>
        rcases e with ⟨i, k, y⟩
        rw [show ℓ ++ [Entry.mk i k y] = Log.snoc ℓ i k y from rfl, totalWork_snoc]
        have hcnt : hashCount H (Log.snoc ℓ i k y) =
            hashCount H ℓ + if H.IsHash i then 1 else 0 := by
          unfold hashCount Log.snoc
          rw [List.filter_append, List.length_append]
          by_cases hi : H.IsHash i <;> simp [hi]
        rw [hcnt]
        by_cases hi : H.IsHash i
        · simp only [hi, ↓reduceIte] at ih ⊢; push_cast; linarith
        · simp only [hi, ↓reduceIte, Nat.add_zero] at ih ⊢; linarith
  have hadd := evalMean.add p []
    (fun ℓ' _ => collisionBound H hMax rMax ℓ')
    (fun ℓ' _ => (hashCount H ℓ' : ℝ) * H.pMax)
  linarith

end Merkle

/-- Canonical empty `DigestHash` over `Oracles.empty`. -/
def DigestHash.empty (Digest : Type) : DigestHash Oracles.empty Digest where
  IsHash i := i.elim
  outDigest i := i.elim
  refs i := i.elim
  pMax := 0
  pMax_nonneg := le_rfl
  digest_prob_le i := i.elim

/-- Sequentially run `t` boolean checks in `VAlgo O`. -/
def VAlgo.checkAll {O : Oracles} {t : ℕ} (checks : Fin t → VAlgo O Bool) : VAlgo O Bool :=
  match t with
  | 0 => pure true
  | _ + 1 => do
      let b ← checks 0
      if b then VAlgo.checkAll (fun r => checks r.succ) else pure false

theorem Log.runOnLog_checkAll_eq_true {O : Oracles} {t : ℕ} (ℓ : Log O)
    (checks : Fin t → VAlgo O Bool) :
    Log.runOnLog ℓ (VAlgo.checkAll checks) = some true ↔
      ∀ r : Fin t, Log.runOnLog ℓ (checks r) = some true := by
  induction t with
  | zero => simp [VAlgo.checkAll, Log.runOnLog]
  | succ _ ih =>
      simp only [VAlgo.checkAll, Log.runOnLog_bind]
      constructor
      · intro h r
        cases h0 : Log.runOnLog ℓ (checks 0) with
        | none => simp [h0] at h
        | some b =>
            cases b with
            | false => simp [h0, Log.runOnLog] at h
            | true =>
                simp only [h0, Option.bind_some, ↓reduceIte] at h
                cases r using Fin.cases with
                | zero => exact h0
                | succ r' => exact (ih (fun r => checks r.succ)).mp h r'
      · intro hall
        rw [hall 0]
        simp only [Option.bind_some, ↓reduceIte]
        exact (ih (fun r => checks r.succ)).mpr fun r' => hall r'.succ

end Drift.Core
