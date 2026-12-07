import Drift.Core.Oracle

/-!
# Functional Effect-Tree Reductions (`Drift.Core.Interact`)

Models public-coin interactive oracle reductions as a minimal 3-constructor Free Monad
`Interact Base α` over a base oracle family `Base : Oracles`:

- `.ret a`: pure return of a typed result `a : α` (zero injectivity requirements!).
- `.round d accept k`: prover sends `m : Msg` (to be absorbed into Fiat–Shamir), verifier
  samples challenge `c ~ d` filtered by `accept c`, and continues with `k m c`.
- `.check chk k`: prover supplies untracked auxiliary opening data `aux : Aux` (such as
  Merkle sibling authentication paths, not absorbed into Fiat–Shamir) checked by
  `chk aux : VAlgo Base Bool`, and continues with `k`.

Because `Interact Base` is a `LawfulMonad`, reductions are ordinary Lean functions
`In → Interact Base Out` composed via `do`-notation, lexical scope, loops (`loop`, `dloop`),
and **higher-order function arguments** (`(SubIn → Interact Base SubOut) → Interact Base Out`).
-/

namespace Drift.Core

/-- Effect tree of a public-coin interactive reduction over base oracles `Base` returning `α`. -/
inductive Interact (Base : Oracles) : Type → Type 1 where
  | ret {α : Type} (a : α) : Interact Base α
  | round {Msg Chal α : Type}
      (d : Draw Chal)
      (accept : Chal → Bool)
      (k : Msg → Chal → Interact Base α) : Interact Base α
  | check {Aux α : Type}
      (chk : Aux → VAlgo Base Bool)
      (k : Interact Base α) : Interact Base α

namespace Interact

variable {Base B₁ B₂ : Oracles} {α β γ : Type}

/-- Monadic bind grafting continuation `f` onto every `.ret` leaf of `m`. -/
@[simp] def bind : Interact Base α → (α → Interact Base β) → Interact Base β
  | .ret a, f => f a
  | .round d accept k, f => .round d accept (fun m c => bind (k m c) f)
  | .check chk k, f => .check chk (bind k f)

instance : Monad (Interact Base) where
  pure := Interact.ret
  bind := Interact.bind

@[simp] theorem pure_def (a : α) : (pure a : Interact Base α) = .ret a := rfl

@[simp] theorem bind_def (m : Interact Base α) (f : α → Interact Base β) :
    (m >>= f) = m.bind f := rfl

instance : LawfulMonad (Interact Base) := LawfulMonad.mk'
  (id_map := by
    intro α x
    induction x with
    | ret _ => rfl
    | round d accept _ ih => exact congrArg (Interact.round d accept) (funext fun m => funext (ih m))
    | check chk _ ih => exact congrArg (Interact.check chk) ih)
  (pure_bind := by intros; rfl)
  (bind_assoc := by
    intro α β γ x f g
    induction x with
    | ret _ => rfl
    | round d accept _ ih =>
        exact congrArg (Interact.round d accept) (funext fun m => funext fun c => ih m c f)
    | check chk _ ih => exact congrArg (Interact.check chk) (ih f))

/-! ## Smart Constructors & Combinators -/

/-- Interactive turnaround: prover sends `m : Msg`, verifier draws `c ~ d` (filtered by `accept`). -/
@[reducible] def sendDraw (Msg : Type) {Chal : Type} (d : Draw Chal)
    (accept : Chal → Bool := fun _ => true) : Interact Base (Msg × Chal) :=
  .round d accept (fun m c => .ret (m, c))

/-- Verifier-only challenge draw (`Msg = Unit`). -/
@[reducible] def draw {Chal : Type} (d : Draw Chal)
    (accept : Chal → Bool := fun _ => true) : Interact Base Chal :=
  .round (Msg := Unit) d accept (fun _ c => .ret c)

/-- Tracked prover message absorption with no challenge (`Chal = Unit`). -/
@[reducible] def absorb (Msg : Type) : Interact Base Msg :=
  .round (Chal := Unit) (Draw.pure ()) (fun _ => true) (fun m _ => .ret m)

/-- Untracked auxiliary opening checked against `Base` (not absorbed into Fiat–Shamir). -/
@[reducible] def untracked (Aux : Type) (chk : Aux → VAlgo Base Bool) : Interact Base Unit :=
  .check chk (.ret ())

/-- Deterministic `VAlgo Base Bool` check with no auxiliary prover data (`Aux = Unit`). -/
@[reducible] def checkVAlgo (v : VAlgo Base Bool) : Interact Base Unit :=
  .check (Aux := Unit) (fun _ => v) (.ret ())

/-- Pure boolean guard (`Aux = Unit`, zero oracle calls). -/
@[reducible] def guard (ok : Bool) : Interact Base Unit :=
  .check (Aux := Unit) (fun _ => pure ok) (.ret ())

/-- Fixed-state `n`-round monadic loop `0, 1, …, n - 1`. -/
def loop {S : Type} : (n : ℕ) → (Fin n → S → Interact Base S) → S → Interact Base S
  | 0, _, s => .ret s
  | n + 1, step, s => step 0 s >>= loop n (fun i => step i.succ)

/-- Dependently-indexed `n`-round folding loop `X n → X (n - 1) → ⋯ → X 0` with zero type casts. -/
def dloop {X : ℕ → Type} (step : (k : ℕ) → X (k + 1) → Interact Base (X k)) :
    (n : ℕ) → X n → Interact Base (X 0)
  | 0, x => .ret x
  | k + 1, x => step k x >>= dloop step k

/-- Lift base oracle calls along an oracle morphism `φ : Oracles.Hom B₁ B₂`. -/
def liftBase (φ : Oracles.Hom B₁ B₂) : Interact B₁ α → Interact B₂ α
  | .ret a => .ret a
  | .round d accept k => .round d accept (fun m c => liftBase φ (k m c))
  | .check chk k => .check (fun aux => VAlgo.lift φ (chk aux)) (liftBase φ k)

theorem liftBase_bind (φ : Oracles.Hom B₁ B₂) (m : Interact B₁ α) (f : α → Interact B₁ β) :
    liftBase φ (m >>= f) = (liftBase φ m >>= fun a => liftBase φ (f a)) := by
  induction m with
  | ret _ => rfl
  | round d accept _ ih =>
      exact congrArg (Interact.round d accept) (funext fun msg => funext fun c => ih msg c f)
  | check chk _ ih =>
      exact congrArg (Interact.check (fun aux => VAlgo.lift φ (chk aux))) (ih f)

/--Canonical embedding of an oracle-free `Interact Oracles.empty α` into any base oracle family. -/
def ofEmpty : Interact Oracles.empty α → Interact Base α :=
  liftBase ⟨PEmpty.elim, fun i => i.elim, fun i => i.elim⟩

end Interact
end Drift.Core
