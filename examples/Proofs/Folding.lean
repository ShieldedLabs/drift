module

public import examples.Folding
public import examples.Proofs.Binary
public import library.Lemmas

@[expose] public section
namespace DriftLab

variable {Q : Type} {O : Q → Type} [DecidableEq Q] {M N : Type}
  {A B C : Boundary O}

/-- The honest message and its public replay preserve an invariant on both states. -/
def Preserves (r : Reduction A B M) (P : A.Public → A.Private → Prop)
    (S : B.Public → B.Private → Prop) :=
  ∀ (l : Log O) x t m u, P x t → (r.prove x t).replay l = some (m,u) →
    ∃ y, (r.reduce x m).replay l = some y ∧ S y u

theorem Preserves.compose {r : Reduction A B M} {s : Reduction B C N}
    {P : A.Public → A.Private → Prop} {S : B.Public → B.Private → Prop}
    {T : C.Public → C.Private → Prop} (hr : Preserves r P S) (hs : Preserves s S T) :
    Preserves (r.compose s) P T := by
  rintro l x t ⟨m,n⟩ u hp h
  simp only [Reduction.compose, Algo.replay_bind, Option.bind_eq_some_iff, Prod.exists,
    Algo.replay, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_,v,hp₁,y,hx,_,_,hp₂,⟨rfl,rfl⟩,rfl⟩ := h
  obtain ⟨_,hy,hv⟩ := hr l _ _ _ _ hp hp₁
  rw [hx, Option.some.injEq] at hy
  subst_vars
  simpa only [Reduction.compose, Algo.replay_bind, hx, Option.bind_some] using
    hs l _ _ _ _ hv hp₂

namespace Folding
open Binary
open scoped Classical
variable {F I : Type} [Field F] {s : Shape} {n : ℕ}

/-- A true separate claim survives every choice of mixing coefficients. -/
theorem State.exact_eligible {x : State F s n} {t : Table F s.m n}
    (h : x.exact t) : x.eligible t := by
  cases n with
  | zero => exact h
  | succ => exact ⟨h.1, Binary.Sum.batch_holds h.2.1 h.2.2.2 _, h.2.2.1⟩

theorem advance_exact (x : State F s (n+1)) (t : Table F s.m (n+1))
    (p : Points F s n) (c : Coins F s n) (h : x.exact t) (tag : c.1.val = 0) :
    (advance x (packet x t) p (answer p t) c).exact (fold c.2.1 t) := by
  refine ⟨⟨h.1,tag⟩, Binary.Sum.honest (Binary.Sum.batch_holds h.2.1 h.2.2.2 _) _,
    fun i => Evaluation.honest (h.2.2.1 i) _, fun i => eval_fold (p i) t _⟩

omit [Field F] in
/-- Even on exhaustion, replay of the submitted nonce gives the prover's scalar. -/
theorem search_replay (ask : Nonce s → Algo O (Coins F s n)) (l : Log O)
    {is : List (Nonce s)} {i : Nonce s} {r : F}
    (h : (search ask is).replay l = some (i,r)) :
    ∃ c, (ask i).replay l = some c ∧ c.2.1 = r := by
  induction is with
  | nil =>
    simp only [search, Algo.replay_bind, Option.bind_eq_some_iff, Algo.replay,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨c,hc,rfl,rfl⟩ := h
    exact ⟨c,hc,rfl⟩
  | cons j js ih =>
    rw [search, Algo.replay_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c,hc,h⟩ := h
    split at h
    · simp only [Algo.replay, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨c,hc,rfl⟩
    · exact ih h

variable [Fintype I] [Fintype F] (v : View F I s.m s.depth) (draw : Draws F s O)

/-- Each round keeps the original table pinned. The prover privately holds its projection.
    When all tags pass, even the unbatched fresh equations hold. -/
def invariant (original : Table F s.m s.depth) (x : State F s n) (t : Table F s.m n) :=
  x.pinned v original ∧ x.path.apply original = t ∧ (x.ok → x.exact t)

theorem entry_honest (original : Table F s.m s.depth) :
    Preserves (entry v draw) (fun s t => v.valid s t ∧ t = original) (invariant v original) := by
  rintro l x t y u ⟨valid,rfl⟩ h
  simp only [entry, Algo.replay_bind, Option.bind_eq_some_iff, Algo.replay,
    Option.some.injEq] at h
  obtain ⟨p,hp,rfl,rfl⟩ := h
  refine ⟨start (s := s) x p (fun i => eval (p i) t), ?_, ⟨valid,fun _ => rfl⟩, rfl,
    fun ok => ⟨ok,valid.1,fun _ => rfl,fun i => Fin.elim0 i⟩⟩
  simp [entry, Algo.replay_bind, hp, Algo.replay]

theorem round_honest (original : Table F s.m s.depth) (n : ℕ) :
    Preserves (round v draw n) (invariant v original) (invariant v original) := by
  rintro l x t ⟨a,e,i⟩ u ⟨pin,path,ok⟩ h
  simp only [round, Algo.replay_bind, Option.bind_eq_some_iff, Prod.exists, Algo.replay,
    Option.some.injEq] at h
  obtain ⟨p,hp,j,r,hs,⟨rfl,rfl,rfl⟩,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := search_replay _ _ hs
  refine ⟨advance x (packet x t) p (answer p t) c, ?_, pin, ?_,
    fun pass => advance_exact _ _ _ _ (ok pass.1) pass.2⟩
  · simp [round, Algo.replay_bind, hp, hc, Algo.replay]
  · exact congrArg (fold c.2.1) path

theorem folds_honest (original : Table F s.m s.depth) (n : ℕ) :
    Preserves (folds v draw n) (invariant v original) (invariant v original) := by
  induction n with
  | zero =>
    intro l x t m u h run
    change some ((),t) = some (m,u) at run
    cases run
    exact ⟨x,rfl,h⟩
  | succ n ih => exact (round_honest v draw original n).compose ih

theorem stage_honest (original : Table F s.m s.depth) :
    Preserves (stage v draw) (fun s t => v.valid s t ∧ t = original) (invariant v original) :=
  (entry_honest v draw original).compose (folds_honest v draw original s.depth)

end Folding
end DriftLab
