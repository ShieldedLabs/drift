module

public import library.FiatShamir.Chain

/-! Compile a message to zero or more absorb blocks followed by one challenge block.
    The inverse encoding is needed only to account for arbitrary raw queries. -/
@[expose] public section
noncomputable section
namespace DriftLab.Chain
open scoped Classical BigOperators

structure Frame (M B : Type) where
  encode : M ↪ List B × B
  final : B → Bool
  more : ∀ m b, b ∈ (encode m).1 → final b = false
  last : ∀ m, final (encode m).2 = true

variable {D B E X M C Y : Type}

def direct (M : Type) : Frame M M where
  encode := ⟨fun m => ([],m), fun _ _ h => (Prod.mk.inj h).2⟩
  final _ := true
  more _ _ h := False.elim (List.not_mem_nil h)
  last _ := rfl

def absorb (d : D) : List B → Algo (Raw D B E) D
  | [] => .done d
  | b :: bs => .query (d,b) fun a => absorb a.1 bs

variable (code : Frame M B) (decode : D × E → C)

/-- The only function the reduction receives. State and challenge may overlap. -/
def call (d : D) (m : M) : Algo (Raw D B E) (D × C) :=
  let (bs,b) := code.encode m
  (absorb d bs).bind fun u => .query (u,b) fun a => .done (a.1, decode a)

variable (valid : X → Prop) (step : X → M → C → X)

/-- Interpret a prefix in the proof. Unknown encodings leave the claim unchanged. -/
private def update (s : X × List B) (b : B) (a : D × E) : X × List B :=
  if code.final b then
    match Function.partialInv code.encode (s.2,b) with
    | some m => (step s.1 m (decode a), [])
    | none => (s.1, [])
  else (s.1, s.2 ++ [b])

variable [DecidableEq D] [DecidableEq B] (seed : D) (start : X)

private def loss (h : Log (Raw D B E)) (e : Entry (Raw D B E)) : Prop :=
  match label seed (start,[]) (update code decode step) h e.input.1 with
  | some s => ¬ valid s.1 ∧ valid (update code decode step s e.input.2 e.output).1
  | none => False

private theorem safe_of_clean (l : Log (Raw D B E))
    (good : ¬ failed seed (loss code decode valid step seed start) l) :
    Safe (call code decode) valid step l seed start := by
  let atState := label seed (start,[]) (update code decode step) l
  obtain ⟨root,edges⟩ := links seed (start,[]) (update code decode step) _ l good
  have edge {u b a s} (here : atState u = some s) (hit : l.lookup (u,b) = some a) :
      atState a.1 = some (update code decode step s b a) ∧
      (valid (update code decode step s b a).1 → valid s.1) := by
    obtain ⟨eq,h,_,_,before,no⟩ := edges _ (Log.mem_of_lookup hit)
    have pre := before.symm.trans here
    refine ⟨eq.trans (congrArg (Option.map (fun x => update code decode step x b a)) here), ?_⟩
    simp [loss,pre] at no
    exact fun yes => Classical.byContradiction fun h => no h yes
  refine ⟨fun u x => atState u = some (x,[]), root, ?_⟩
  intro u x hx m v c run
  simp only [call, Algo.replay_bind, Algo.replay, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at run
  obtain ⟨w,path,a,hit,rfl,rfl⟩ := run
  have follow (bs : List B) (more : ∀ b ∈ bs, code.final b = false)
      (u : D) (ps : List B) (here : atState u = some (x,ps))
      (replay : (absorb (E := E) u bs).replay l = some w) :
      atState w = some (x,ps ++ bs) := by
    induction bs generalizing u ps with
    | nil =>
      simp [absorb, Algo.replay] at replay
      simpa [← replay] using here
    | cons b bs ih =>
      simp only [absorb, Algo.replay, Option.bind_eq_some_iff] at replay
      obtain ⟨a,ha,tail⟩ := replay
      have next := (edge here ha).1
      simp [update, more b (by simp)] at next
      simpa using ih (fun b hb => more b (by simp [hb])) a.1 _ next tail
  have endPrefix := follow _ (code.more m) u [] hx path
  rw [List.nil_append] at endPrefix
  simpa [update,code.last, Function.partialInv_left code.encode.injective] using edge endPrefix hit

variable [Fintype D] [Nonempty D] [Fintype E] [Nonempty E] [Fintype C]

/-- All rounds use the same guard. Absorbs pay no algebraic cost. The raw
    collision bound sees all blocks, including malformed and discarded ones. -/
theorem secure (law : Uniform decode) (price : B → ℝ) (pos : ∀ b, 0 ≤ price b)
    (localBound : ∀ x m, (𝔼 c, if ¬ valid x ∧ valid (step x m c) then (1 : ℝ) else 0) ≤ price (code.encode m).2)
    (p : Algo (Raw D B E) Y) :
    p.prob (fun l _ => ¬ Safe (call code decode) valid step l seed start) ≤
    p.expect [] (fun l _ =>
      Log.weightedCount (fun k => if code.final k.2 then price k.2 else 0) l +
      bound (D := D) l.length) := by
  refine le_trans (Algo.prob_le_of_replay _ ?_) (failure seed (loss code decode valid step seed start) _ ?_ p)
  · intro l _ _ impossible
    exact of_not_not fun good => impossible (safe_of_clean _ _ _ _ _ _ _ good)
  · rintro h ⟨u,b⟩
    cases e : label seed (start,[]) (update code decode step) h u with
    | none => simp [loss, e]; split <;> simp [pos]
    | some s =>
      cases hb : code.final b with
      | false => simp [loss, e, update, hb]
      | true =>
        cases read : Function.partialInv code.encode (s.2,b) with
        | none => simp [loss, e, update, hb, read, pos]
        | some m =>
          simp only [loss, e, update, hb, ite_true, read]
          have enc : code.encode m = (s.2,b) := (code.encode.injective.isPartialInv _ _).mp read
          have mean := localBound s.1 m
          rw [enc] at mean
          exact (law (fun c => if ¬ valid s.1 ∧ valid (step s.1 m c) then 1 else 0)).le.trans
            mean

end DriftLab.Chain
