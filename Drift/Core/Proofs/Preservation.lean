module

public import Drift.Core.Preservation
public import Drift.Core.Proofs.Lemmas

@[expose] public section
namespace Drift

variable {Q : Type} {O : Q → Type} [DecidableEq Q] {M N : Type}
  {A B C : Boundary O}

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

end Drift
