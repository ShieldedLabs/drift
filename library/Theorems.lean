module

public import library.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Induction
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace DriftLab
open scoped BigOperators

variable {Q : Type} {O : Q → Type} {X M N : Type} {A B C : Boundary O}
variable [DecidableEq Q]
variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
variable {rate : Q → ℝ} {f g : Log O → ℝ}

/-- A bound at every fresh key controls any adaptive algorithm. -/
theorem driftBound {φ : Log O → ℝ} (h : HasDrift φ f) (p : Algo O X) :
    p.expect [] (fun l _ => φ l) ≤ φ [] + p.expect [] (fun l _ => f l) - f [] :=
  Algo.bound_from h p [] .empty (fun l _ => φ l) (fun _ _ _ _ => le_rfl)

/-- Apply a term to each first answer with the history just before that answer. -/
noncomputable def Log.sumFresh (f : Log O → Entry O → ℝ) (l : Log O) : ℝ :=
  List.reverseRec (motive := fun _ => ℝ) 0 (fun h e s => s + f h e) l

/-- Replace each first answer by its conditional mean. This includes keys
    the algorithm later abandons and makes no assumption on the query order. -/
theorem Algo.expect_sumFresh (p : Algo O X) (u : Log O → Entry O → ℝ) :
    p.expect [] (fun l _ => l.sumFresh u) =
    p.expect [] (fun l _ => l.sumFresh fun h ⟨i,_⟩ =>
      𝔼 a : O i, u h ⟨i,a⟩) := by
  have compare (v w : Log O → Entry O → ℝ)
      (step : HasDrift (Log.sumFresh v) (Log.sumFresh w)) :
      p.expect [] (fun l _ => l.sumFresh v) ≤ p.expect [] (fun l _ => l.sumFresh w) := by
    simpa [Log.sumFresh] using driftBound step p
  apply le_antisymm <;> apply compare <;> intro l _ i _ <;>
    simp [Log.sumFresh, Finset.expect_sub_distrib, Finset.expect_add_distrib] <;>
    linarith [Fintype.expect_const (ι := O i) (𝔼 a : O i, u l ⟨i,a⟩)]

/-- For one parent, each attempted reply contributes at most c plus its
    excess. Include the excess once per legal reply, even with adaptive retries.
    A bounded nonce belongs to the reply when it changes the key. -/
theorem sum_le_add_excess {tried legal : Finset X} (sub : tried ⊆ legal)
    (u : X → ℝ) (c : ℝ) :
    ∑ x ∈ tried, u x ≤ tried.card * c + ∑ x ∈ legal, max (u x - c) 0 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => max (u x - c) 0)
    sub (fun _ _ _ => le_max_right _ _)
  have k := Finset.sum_le_sum (s := tried) (fun x _ => le_max_left (u x - c) 0)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at k
  linarith

variable {R : Reduction A B M} {S : Reduction B C N}

/-- The expression on the right can be replaced by a larger one in expectation. -/
theorem Sound.mono (h : Sound R f)
    (le : ∀ {Y : Type} (p : Algo O Y),
      p.expect [] (fun l _ => f l) ≤ p.expect [] (fun l _ => g l)) :
    Sound R g :=
  fun adv choose => (h adv choose).trans (le (R.run adv))

/-- Bound drift by comparing the change in potential with a function of the log. -/
theorem Sound.ofDrift (φ : Log O → ℝ) (initial : φ [] ≤ f [])
    (drift : HasDrift φ f)
    (step : ∀ l, Log.Clean l → ∀ x m y, (R.reduce x m).replay l = some y →
      ∀ b, B.potential l y b - A.potential l x (b.bind (R.extract l x m)) ≤ φ l) :
    Sound R f := by
  intro adv choose
  unfold Reduction.drift
  have h := Algo.bound_from drift (R.run adv) [] .empty
  simp only [List.nil_append] at h
  refine le_trans (h _ ?_) (by linarith)
  rintro l ok ⟨x,m,y⟩ replay
  simp [Reduction.run, Algo.replay_bind, Algo.replay, Option.bind_eq_some_iff, Prod.exists] at replay
  exact step l ok x m y replay.2 (choose l x m y)

/-- A pointwise non-increase implies nonpositive drift. -/
theorem Sound.ofNonincrease
    (h : ∀ l x m y, (R.reduce x m).replay l = some y → ∀ b,
      B.potential l y b - A.potential l x (b.bind (R.extract l x m)) ≤ 0) :
    Sound R (fun _ => 0) := by
  exact Sound.ofDrift (fun _ => 0) le_rfl (by simp [HasDrift]) (fun l _ => h l)

theorem Sound.id (A : Boundary O) : Sound (Reduction.id A) (fun _ => 0) := by
  apply Sound.ofNonincrease
  intro l x m y h b
  simp [Reduction.id, Algo.replay] at h
  subst y
  cases b <;> simp [Reduction.id]

/-- A single logged query can account for the gain. All other attempts are
    automatically covered by the sum of their nonnegative losses. -/
theorem Sound.ofQuery (loss : Entry O → ℝ) (pos : ∀ e, 0 ≤ loss e)
    (avg : ∀ i, (𝔼 a : O i, loss ⟨i,a⟩) ≤ rate i)
    (step : ∀ l x m y, (R.reduce x m).replay l = some y → ∀ b,
      ∃ e ∈ l, B.potential l y b - A.potential l x (b.bind (R.extract l x m)) ≤ loss e) :
    Sound R (Log.weightedCount rate) := by
  have nn (l : Log O) : ∀ v ∈ l.map loss, 0 ≤ v := by
    simpa using (fun e (_ : e ∈ l) => pos e)
  apply Sound.ofDrift (fun l => (l.map loss).sum) (by simp [Log.weightedCount])
  · intro l _ i _
    have bound := avg i
    simp [Log.weightedCount, Finset.expect_sub_distrib, Finset.expect_add_distrib] at bound ⊢
    linarith
  · intro l _ x m y hy b
    obtain ⟨e,mem,h⟩ := step l x m y hy b
    exact h.trans (List.single_le_sum (nn l) (loss e) (List.mem_map.mpr ⟨e,mem,rfl⟩))

/-- Control every attempted query, including the ones the adversary abandons. -/
theorem Algo.allEntries (p : Algo O X) (ok : Entry O → Prop) [DecidablePred ok]
    (avg : ∀ q, (𝔼 a : O q, if ok ⟨q,a⟩ then (0 : ℝ) else 1) ≤ rate q) :
    p.prob (fun l _ => ¬ ∀ e ∈ l, ok e) ≤ p.expect [] (fun l _ => Log.weightedCount rate l) := by
  classical
  let φ (l : Log O) : ℝ := if ¬ ∀ e ∈ l, ok e then 1 else 0
  have drift : HasDrift φ (Log.weightedCount rate) := by
    intro l _ q _
    have extra : (𝔼 a : O q, φ (l ++ [⟨q,a⟩])) ≤ φ l + rate q := by
      refine le_trans ?_ (add_le_add (le_refl _) (avg q))
      rw [← Fintype.expect_const (ι := O q) (φ l), ← Finset.expect_add_distrib]
      apply Finset.expect_le_expect
      intro a _
      simp only [φ, List.forall_mem_append, List.forall_mem_singleton]
      split_ifs <;> grind
    simp [Log.weightedCount, Finset.expect_sub_distrib]
    linarith
  simpa [φ, Log.weightedCount, Algo.prob] using driftBound drift p

/-- The intermediate potential cancels on each replay, before taking expectations. -/
theorem Sound.compose (r : Sound R f) (s : Sound S g) :
    Sound (R.compose S) (fun l => f l + g l) := by
  intro adv choose
  let p : Algo O (A.Public × M × N × B.Public × C.Public) :=
    adv.bind fun (x,m,n) => (R.reduce x m).bind fun y =>
      (S.reduce y n).bind fun z => .done (x,m,n,y,z)
  have run : (R.compose S).run adv =
      p.bind (fun (x,m,n,_,z) => .done (x,(m,n),z)) := by
    simp only [p, Reduction.run, Reduction.compose, Algo.bind_assoc, Algo.bind]
  have valid : ∀ l x m n y z, p.replay l = some (x,m,n,y,z) →
      (R.reduce x m).replay l = some y ∧ (S.reduce y n).replay l = some z := by
    intro l x m n y z h
    simp [p, Algo.replay_bind, Algo.replay, Option.bind_eq_some_iff, Prod.exists] at h
    exact h.2
  let c : Log O → A.Public × M × N × B.Public × C.Public → Option C.Witness :=
    fun l (x,m,n,_,z) => choose l x (m,n) z
  let b := fun l v => (c l v).bind fun w =>
    let (_,_,n,y,_) := v
    S.extract l y n w
  have left := r.inContext p (fun (x,m,_,y,_) => (x,m,y)) b
    (fun l v h => (valid _ _ _ _ _ _ h).1)
  have right := s.inContext p (fun (_,_,n,y,z) => (y,n,z)) c
    (fun l v h => (valid _ _ _ _ _ _ h).2)
  rw [Reduction.drift, run]
  have h := add_le_add left right
  rw [← Algo.expect_add, ← Algo.expect_add] at h
  refine le_trans (le_of_eq (Algo.expect_bind_of_replay _ _ _ _ _ ?_)) (h.trans_eq ?_)
  · rintro l ⟨x,m,n,y,z⟩ hv
    have h1 := (valid _ _ _ _ _ _ hv).1
    simp only [Reduction.compose, Algo.expect, b, c, h1, bind, Option.bind_some, Option.bind_assoc]
    rw [add_comm, sub_add_sub_cancel]
  · symm
    apply Algo.expect_bind_of_replay
    intros
    rfl

/-- For linear bounds, composition adds rates separately for each key. -/
theorem Sound.composeRates {fee : Q → ℝ}
    (r : Sound R (Log.weightedCount rate)) (s : Sound S (Log.weightedCount fee)) :
    Sound (R.compose S) (Log.weightedCount (fun i => rate i + fee i)) := by
  convert! r.compose s using 1
  funext l
  simp [Log.weightedCount]

/-- Decline the terminal witness on rejection, so both endpoint values are zero.
    On acceptance the change is one exactly when extraction fails. -/
theorem knowledgeBound {Y U V W T : Type} (rel : X → W → Prop) (accept : Y → Prop)
    (finish : Y → T)
    {R : Reduction (O := O) (.input rel U) (.output accept V T) M}
    (c : Sound R f) (adv : Algo O (X × M)) :
    (R.run adv).prob (fun l (x,m,y) => accept y ∧
      ¬ ∃ w, R.extract l x m (finish y) = some w ∧ rel x w) ≤
    (R.run adv).expect [] (fun l _ => f l) := by
  classical
  have h := c adv (fun _ _ _ y => if accept y then some (finish y) else none)
  unfold Reduction.drift at h
  unfold Algo.prob
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext l ⟨x,m,y⟩
  by_cases ok : accept y <;>
    by_cases valid : ∃ w, R.extract l x m (finish y) = some w ∧ rel x w <;>
    simp [Boundary.output, Boundary.input, ok, valid]

/-- Repacking is sound whenever it cannot increase the output potential. -/
theorem Sound.repack {Y : Type} (h : Sound R f) {e : M ≃ N} {pack : B.Public → Y}
    {potential : Log O → Y → Option B.Witness → ℝ}
    (ok : ∀ l y w, potential l (pack y) w ≤ B.potential l y w) :
    Sound (R.repack e pack (potential := potential)) f := by
  intro adv choose
  have bound := h (adv.bind fun (x,n) => .done (x,e.symm n))
    (fun l x m y => choose l x (e m) (pack y))
  simp only [Reduction.repack, Reduction.drift, Reduction.run, Algo.expect_bind, Algo.expect,
    Equiv.apply_symm_apply] at bound ⊢
  refine le_trans ?_ bound
  apply Algo.expect_mono
  rintro l ⟨x,n⟩
  apply Algo.expect_mono
  exact fun t y => sub_le_sub_right (ok t y _) _

/-- The verifier checks the output boundary of the reduction.
    A successful internal extraction must give a valid public witness. -/
theorem Sound.knowledge {Y W W' U V : Type} {P : X → W → Prop} {T : Y → Prop}
    {R : Reduction (O := O) (.input P U) (.output T V) M}
    {rel : X → W' → Prop} {extract : Log O → X → M → Option W'}
    (h : Sound R f)
    (recover : ∀ l x m w, R.extract l x m () = some w → P x w →
      ∃ v, extract l x m = some v ∧ rel x v) :
    KnowledgeSound rel R.verify extract f := by
  intro adv
  have eq : (adv.bind fun (x,m) => (R.verify x m).bind fun ok => .done (x,m,ok)) =
      (R.run adv).bind (fun (x,m,y) => .done (x,m,T y)) := by
    simp only [Reduction.run, Reduction.verify, Algo.bind_assoc, Algo.bind]
  simp only [eq, Algo.prob, Algo.expect_bind, Algo.expect]
  refine le_trans ?_ (knowledgeBound P T (fun _ => ()) h adv)
  apply Algo.expect_mono
  rintro l ⟨x,m,y⟩
  specialize recover l x m
  split_ifs <;> grind

/-- Compare payoffs just on executions reachable by the given algorithm. -/
theorem Algo.expect_le_of_replay (p : Algo O X) {a b : Log O → X → ℝ}
    (h : ∀ l x, p.replay l = some x → a l x ≤ b l x) :
    p.expect [] a ≤ p.expect [] b := by
  have same : p.bind Algo.done = p := by
    clear h
    induction p with
    | done => rfl
    | query q k ih => simp only [Algo.bind, ih]
  have eq := Algo.expect_bind_of_replay p Algo.done [] a
    (fun l x => min (a l x) (b l x)) (by
      intro l x ok
      exact (min_eq_left (h l x ok)).symm)
  rw [same] at eq
  exact (le_of_eq eq).trans (Algo.expect_mono _ _ _ _ (fun _ _ => min_le_right _ _))

theorem Algo.prob_le_of_replay (p : Algo O X) {a b : Log O → X → Prop}
    (h : ∀ l x, p.replay l = some x → a l x → b l x) :
    p.prob a ≤ p.prob b := by
  apply Algo.expect_le_of_replay
  intro l x ok
  specialize h l x ok
  split_ifs <;> grind

/-- A single exceptional event can protect a whole composition, including
    extraction. The extractor can return none on the exceptional logs. -/
theorem Sound.ofGuard {Y : Type} {P : X → Prop} {T : Y → Prop}
    {R : Reduction (O := O) (.output P) (.output T) M}
    (ok : Log O → Prop)
    (bound : ∀ {Z : Type} (p : Algo O Z), p.prob (fun l _ => ¬ok l) ≤ p.expect [] (fun l _ => f l))
    (preserve : ∀ l, ok l → ∀ x m y, (R.reduce x m).replay l = some y →
      T y → P x ∧ R.extract l x m () = some ()) :
    Sound R f := by
  intro adv choose
  refine le_trans ?_ (bound (R.run adv))
  apply Algo.expect_le_of_replay
  rintro l ⟨x,m,y⟩ replay
  simp [Reduction.run, Algo.replay_bind, Algo.replay, Option.bind_eq_some_iff, Prod.exists] at replay
  have h := fun good => preserve l good x m y replay.2
  dsimp only
  cases choose l x m y <;> simp [Boundary.output, Boundary.input] <;> split_ifs <;> grind

end DriftLab
