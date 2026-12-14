module

public import examples.Proofs.EvalCheck
public import examples.FiatShamir
public import library.FiatShamir.Proofs

/-! Instantiating EvalCheck with a compressed oracle. -/
@[expose] public section
noncomputable section
namespace DriftLab.ChainedEvalCheck
open EvalCheck FiatShamir FiatShamir.Blake3 Interpolation
open Polynomial
open scoped Classical

variable {F D B E : Type} [Field F] {d : ℕ} [DecidableEq D] [DecidableEq B]

section Fixed
variable
    (code : Chain.Frame (DivRem F) B) (decode : D × E → F)
    (seed : D) (p : Poly F d) (axes : List (Axis F d)) (t : F)

variable [Fintype F] [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]

/-- Every challenge block contributes at most one root bound. The state
    collision term covers the entire run, including absorb blocks. -/
theorem compressed_sound (law : Uniform decode) :
    KnowledgeSound (fun (_ _ : Unit) => t = value p [] axes)
      (protocol (Chain.call code decode) axes (fun _ => (p,t)) (fun _ => .done seed)).verify
      (fun _ _ _ => some ()) (fun l =>
        Log.weightedCount (fun k => if code.final k.2 then
          ((d - 1 : ℕ) : ℝ) / Fintype.card F else 0) l + Chain.bound (D := D) l.length) := by
  apply Sound.knowledge
  · apply Safe.sound (round _) (round_reduce _) (fun _ _ _ => rfl) (fun l =>
      Safe (Chain.call code decode) valid State.next l seed { p, axes, t })
    · exact fun q => Chain.secure code decode valid State.next seed _ law
        (fun _ => ((d - 1 : ℕ) : ℝ) / Fintype.card F) (fun _ => by positivity) localBound q
    · rintro l h _ _ hu
      simp [Algo.replay] at hu
      exact hu ▸ h
  · exact fun _ _ _ _ _ h => ⟨(),rfl,h.2⟩

/-- A single typed oracle with arbitrary message size and a disjoint challenge. -/
theorem shared :
    KnowledgeSound (O := Chain.Raw D (DivRem F) F) (fun (_ _ : Unit) => t = value p [] axes)
      (protocol (Chain.call (Chain.direct _) Prod.snd) axes (fun _ => (p,t)) (fun _ => .done seed)).verify
      (fun _ _ _ => some ()) (fun l =>
        l.length * (((d - 1 : ℕ) : ℝ) / Fintype.card F) + Chain.bound (D := D) l.length) := by
  simpa [Chain.direct, Log.weightedCount, List.map_const', nsmul_eq_mul] using
    compressed_sound (Chain.direct _) Prod.snd seed p axes t Uniform.snd

end Fixed

/-! ## Adaptive statements -/

variable {I : Type}
    (code : Chain.Frame (I ⊕ DivRem F) B) (decode : D × E → F)
    (seed : D) (init : I → State F d)

/-- The root accepts any statement. Each branch then has one fixed claim. -/
private def holds : Option (State F d) → Prop
  | none => True
  | some s => valid s

private def advance : Option (State F d) → I ⊕ DivRem F → F → Option (State F d)
  | none, .inl i, _ => some (init i)
  | some s, .inr m, c => some (.next s m c)
  | s, _, _ => s

variable [Fintype D] [Nonempty D] [Fintype E] [Nonempty E] [Fintype F]

/-- Only blocks finishing a prover message need a root bound. -/
theorem adaptive_sound (axes : List (Axis F d)) (statement : I → Poly F d × F)
    (law : Uniform decode) (price : B → ℝ) (pos : ∀ b, 0 ≤ price b)
    (fee : ∀ m, ((d - 1 : ℕ) : ℝ) / Fintype.card F ≤ price (code.encode (.inr m)).2) :
    KnowledgeSound (fun i (_ : Unit) => (statement i).2 = value (statement i).1 [] axes)
      (protocol (fun u m => Chain.call code decode u (.inr m)) axes statement
        (fun i => (Chain.call code decode seed (.inl i)).bind fun a => .done a.1)).verify
      (fun _ _ _ => some ()) (fun l =>
        Log.weightedCount (fun k => if code.final k.2 then price k.2 else 0) l +
        Chain.bound (D := D) l.length) := by
  let initial := fun i => ({ p := (statement i).1, axes, t := (statement i).2 } : State F d)
  apply Sound.knowledge
  · apply Safe.sound (round _) (round_reduce _) (fun _ _ _ => rfl) (fun l =>
      Safe (Chain.call code decode) holds (advance initial) l seed none)
    · intro Y p
      refine Chain.secure _ _ _ _ _ _ law price pos ?_ p
      rintro (_ | s) (i | m) <;> simp [holds, advance, pos]
      exact (localBound s m).trans (fee m)
    · intro l h i u hu
      simp only [Algo.replay_bind, Option.bind_eq_some_iff, Prod.exists, Algo.replay,
        Option.some.injEq] at hu
      obtain ⟨v,c,hit,rfl⟩ := hu
      obtain ⟨R,h₀,edges⟩ := h
      refine ⟨fun v s => R v (some s), (edges _ _ h₀ _ _ _ hit).1, ?_⟩
      exact fun d s hs m v r hm => edges d (some s) hs (.inr m) v r hm
  · exact fun _ _ _ _ _ h => ⟨(),rfl,h.2⟩

/-- The typed oracle can absorb the whole polynomial and claimed value directly. -/
theorem adaptive_typed (axes : List (Axis F d)) :
    KnowledgeSound (O := Chain.Raw D ((Poly F d × F) ⊕ DivRem F) F)
      (fun x (_ : Unit) => x.2 = value x.1 [] axes)
      (protocol (fun u m => .query (u,.inr m) .done) axes id
        (fun x => .query (seed,.inl x) fun a => .done a.1)).verify
      (fun _ _ _ => some ()) (fun l =>
        Log.weightedCount (fun k => if k.2.isRight then ((d - 1 : ℕ) : ℝ) / Fintype.card F else 0) l +
        Chain.bound (D := D) l.length) := by
  exact adaptive_sound (Chain.direct ((Poly F d × F) ⊕ DivRem F)) _ seed axes id Uniform.snd
    (fun k => if k.isRight then ((d - 1 : ℕ) : ℝ) / Fintype.card F else 0)
    (fun k => by split <;> positivity) (fun _ => le_rfl)

/-! ## Encoding polynomial pairs -/

variable (bits : F ≃ Word)

omit [Fintype F] in
theorem blocks_injective : Function.Injective (blocks bits) := by
  intro m n eq
  have len : last m = last n := by simpa [blocks] using congrArg (fun z => z.1.length) eq
  have block_eq (i : ℕ) (h : i ≤ last m) : block bits m i = block bits n i := by
    rcases h.eq_or_lt with rfl | lt
    · simpa [blocks, len] using congrArg (fun z => z.2) eq
    · have pre := (Prod.mk.inj eq).1
      simp only [← len, List.map_inj_left] at pre
      exact pre i (List.mem_range.mpr lt)
  have coeff (j : ℕ) : m.r.coeff j = n.r.coeff j ∧ m.q.coeff j = n.q.coeff j := by
    by_cases h : j / 2 ≤ last m
    · have e := block_eq _ h
      simp only [block, Prod.mk.injEq, Equiv.apply_eq_iff_eq] at e
      rcases show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega with even | odd
      · rw [even]; exact ⟨e.1.1, e.2.1⟩
      · rw [odd]; exact ⟨e.1.2, e.2.2⟩
    · unfold last at h len
      rw [coeff_eq_zero_of_natDegree_lt (p := m.r) (by omega),
        coeff_eq_zero_of_natDegree_lt (p := n.r) (by omega),
        coeff_eq_zero_of_natDegree_lt (p := m.q) (by omega),
        coeff_eq_zero_of_natDegree_lt (p := n.q) (by omega)]
      simp
  have r : m.r = n.r := by ext i; exact (coeff i).1
  have q : m.q = n.q := by ext i; exact (coeff i).2
  cases m; cases n; congr

def encoding : DivRem F ↪ List Block × Block := ⟨blocks bits, blocks_injective bits⟩

theorem fixed (p : Poly F d) (axes : List (Axis F d)) (t : F) (seed : Digest) :
    KnowledgeSound (O := Answer) (fun (_ _ : Unit) => t = value p [] axes)
      (protocol (Blake3.point bits (blocks bits)) axes (fun _ => (p,t)) (fun _ => .done seed)).verify
      (fun _ _ _ => some ()) (fun l =>
        Log.weightedCount (fun k => if (frame (encoding bits)).final k.2 then
          ((d - 1 : ℕ) : ℝ) / Fintype.card F else 0) l +
        (l.length : ℝ) * (l.length + 1) / 2^256) := by
  have eq : Chain.call (frame (encoding bits)) (challenge bits) = Blake3.point bits (blocks bits) := by
    funext u m
    exact hash_eq bits _ _ _
  simpa only [eq, Chain.bound, stateSize, Nat.cast_pow, Nat.cast_ofNat] using
    compressed_sound (frame (encoding bits)) _ seed p axes t (uniform bits)

/-- Instantiate the composed protocol and count the raw oracle queries. -/
theorem verified : Security := by
  intro F I _ _ d bits axes seed wire statement
  have h := adaptive_sound (withStatement (encoding bits) wire) (challenge bits) seed axes statement
    (uniform bits) (fun b => if b.2.1 == 0 then ((d - 1 : ℕ) : ℝ) / Fintype.card F else 0)
    (fun _ => by split <;> positivity) (fun _ => le_rfl)
  simp only [calls, packet, Chain.bound, stateSize, Nat.cast_pow, Nat.cast_ofNat] at h
  convert! h using 1
  funext l
  exact congrArg (· + _) (cost_eq l _).symm

end DriftLab.ChainedEvalCheck
