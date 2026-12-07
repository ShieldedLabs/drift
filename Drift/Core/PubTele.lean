import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.PUnit
import Drift.Core.OtpMask
import Drift.Core.Chained

/-!
# Public-Coin Vector Telescopes & Generic OTP Sponge Lowering (`Drift.Core.PubTele`)

Unifies three concerns that were previously split across manual boilerplate:

1. **First-Class `F`-Vector Descriptors (`VecTy F`):**
   Closed grammar of finite `F`-vector types (`.unit`, `.scalar`, `.vec n V`, `.prod V₁ V₂`)
   that **automatically** synthesizes `AddCommGroup`, `Module F`, `Fintype`, `Nonempty`, and
   `DecidableEq` on `V.Carrier` — eliminating manual `Module F` boilerplate on pad structs.

2. **Unified Challenge-Adaptive Public-Coin Telescope (`PubTele F Ctx P Chals Wire α`):**
   Authors an algebraic public-coin protocol **once** (including its honest prover message rule)
   and derives from that single declaration:
   - `pt.Pads := P.Carrier` (equipped automatically with `AddCommGroup`, `Module F`, `Fintype`),
   - `pt.toMaskPlan : MaskPlan Ctx P.Carrier Wire α` (unlocking `unmasked`, `wire`, `replay`,
     and `MaskCert.{toUnmaskedSoundCert, wire_sound}`),
   - `pt.honestMsgs : Ctx → Chals → P.Carrier` and `pt.encPad : Ctx → Chals → (P.Carrier ≃ P.Carrier)`
     (the exact additive OTP bijection for `TriangularMultiStageProto`, together with the honest
     completeness identity `pt.replay_simWire`!).

3. **`Eq.rec`-Free `MaskSpongePlan`, `wire_aligned`, & Typeclass `HasMaskSponge` (`Chained.MaskSpongePlan`):**
   Compiles any `MaskPlan` (`ret`, `draw`, `round`, `reindex`, `comapCtx`, `bind`, `loop`) directly
   to a `Chained.SpongePlan` on `mp.wire Base` (`rfl` across `.reindex`!), proves
   `Chained.SpongeAligned` against `MaskCert.wire_sound` once in `Drift.Core`, and synthesizes
   `MaskSpongePlan` automatically from `[RoundCodec]` instances.
-/

namespace Drift.Core

open Finset
open scoped BigOperators Classical

noncomputable section

/-! ## 1. First-Class `F`-Vector Type Descriptors (`VecTy`) -/

/-- Closed grammar of finite `F`-module types with automatic algebra & `Fintype` instances. -/
inductive VecTy (F : Type) : Type where
  | unit : VecTy F
  | scalar : VecTy F
  | vec (n : ℕ) (V : VecTy F) : VecTy F
  | prod (V₁ V₂ : VecTy F) : VecTy F
  deriving DecidableEq

namespace VecTy

/-- Underlying Lean carrier type of `V : VecTy F`. -/
def Carrier {F : Type} : VecTy F → Type
  | .unit => PUnit
  | .scalar => F
  | .vec n V => Fin n → V.Carrier
  | .prod V₁ V₂ => V₁.Carrier × V₂.Carrier

instance instAddCommGroupCarrier {F : Type} [AddCommGroup F] :
    (V : VecTy F) → AddCommGroup V.Carrier
  | .unit => inferInstanceAs (AddCommGroup PUnit)
  | .scalar => inferInstanceAs (AddCommGroup F)
  | .vec n V =>
      @Pi.addCommGroup (Fin n) (fun _ => V.Carrier) (fun _ => instAddCommGroupCarrier V)
  | .prod V₁ V₂ =>
      @Prod.instAddCommGroup V₁.Carrier V₂.Carrier
        (instAddCommGroupCarrier V₁) (instAddCommGroupCarrier V₂)

instance instModuleCarrier {R F : Type} [Semiring R] [AddCommGroup F] [Module R F] :
    (V : VecTy F) → Module R V.Carrier
  | .unit => inferInstanceAs (Module R PUnit)
  | .scalar => inferInstanceAs (Module R F)
  | .vec n V =>
      @Pi.module (Fin n) (fun _ => V.Carrier) R _
        (fun _ => (instAddCommGroupCarrier V).toAddCommMonoid)
        (fun _ => instModuleCarrier V)
  | .prod V₁ V₂ =>
      @Prod.instModule R V₁.Carrier V₂.Carrier _
        (instAddCommGroupCarrier V₁).toAddCommMonoid
        (instAddCommGroupCarrier V₂).toAddCommMonoid
        (instModuleCarrier V₁) (instModuleCarrier V₂)

instance instFintypeCarrier {F : Type} [Fintype F] :
    (V : VecTy F) → Fintype V.Carrier
  | .unit => inferInstanceAs (Fintype PUnit)
  | .scalar => inferInstanceAs (Fintype F)
  | .vec _ V =>
      letI := instFintypeCarrier V
      Pi.instFintype
  | .prod V₁ V₂ =>
      letI := instFintypeCarrier V₁
      letI := instFintypeCarrier V₂
      instFintypeProd V₁.Carrier V₂.Carrier

instance instNonemptyCarrier {F : Type} [Nonempty F] :
    (V : VecTy F) → Nonempty V.Carrier
  | .unit => ⟨()⟩
  | .scalar => inferInstanceAs (Nonempty F)
  | .vec _ V =>
      letI := instNonemptyCarrier V
      ⟨fun _ => Classical.arbitrary V.Carrier⟩
  | .prod V₁ V₂ =>
      letI := instNonemptyCarrier V₁
      letI := instNonemptyCarrier V₂
      ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩

instance instDecidableEqCarrier {F : Type} [DecidableEq F] :
    (V : VecTy F) → DecidableEq V.Carrier
  | .unit => inferInstanceAs (DecidableEq PUnit)
  | .scalar => inferInstanceAs (DecidableEq F)
  | .vec n V =>
      letI := instDecidableEqCarrier V
      inferInstanceAs (DecidableEq (Fin n → V.Carrier))
  | .prod V₁ V₂ =>
      letI := instDecidableEqCarrier V₁
      letI := instDecidableEqCarrier V₂
      inferInstanceAs (DecidableEq (V₁.Carrier × V₂.Carrier))

/-- Additive unmasking `ct - pad` on `V.Carrier` (`ct + pad` in characteristic `2`), injective for every `pad`. -/
def subUnmask {F : Type} [AddCommGroup F] (V : VecTy F) (ct pad : V.Carrier) : V.Carrier :=
  ct - pad

theorem subUnmask_inj {F : Type} [AddCommGroup F] (V : VecTy F) (pad : V.Carrier) :
    Function.Injective (fun ct => V.subUnmask ct pad) :=
  fun _ _ h => sub_left_inj.mp h

@[simp] theorem subUnmask_add_pad {F : Type} [AddCommGroup F] (V : VecTy F)
    (m pad : V.Carrier) : V.subUnmask (m + pad) pad = m :=
  add_sub_cancel_right m pad

end VecTy

/-! ## 2. Unified Public-Coin Vector Telescope (`PubTele`) -/

/-- Challenge-adaptive public-coin telescope over `F`-vector pad messages `P : VecTy F`,
recording both the interactive verifier structure (`toMaskPlan`) and the honest prover's
message + additive OTP encryption (`honestMsgs`, `encPad`, `simWire`). -/
inductive PubTele (F : Type) [AddCommGroup F] :
    (Ctx : Type) → (P : VecTy F) → (Chals : Type) → (Wire : Type) → (α : Type) → Type 1 where
  | ret {Ctx α : Type} (f : Ctx → α) :
      PubTele F Ctx .unit Unit Unit α
  | draw {Ctx Chal : Type} {P : VecTy F} {Ch W α : Type}
      (d : Draw Chal) (accept : Chal → Bool)
      (rest : Chal → PubTele F Ctx P Ch W α) :
      PubTele F Ctx P (Chal × Ch) (Chal × W) α
  | round {Ctx Chal : Type} (M : VecTy F) {P : VecTy F} {Ch W α : Type}
      (d : Draw Chal) (accept : Chal → Bool)
      (honest : Ctx → M.Carrier)
      (rest : Chal → PubTele F (Ctx × M.Carrier) P Ch W α) :
      PubTele F Ctx (.prod M P) (Chal × Ch) (M.Carrier × Chal × W) α
  | reindex {Ctx : Type} {P₁ P₂ : VecTy F} {Ch₁ Ch₂ W₁ W₂ α : Type}
      (equivP : P₁.Carrier ≃+ P₂.Carrier)
      (equivCh : Ch₁ ≃ Ch₂)
      (equivW : W₁ ≃ W₂)
      (inner : PubTele F Ctx P₁ Ch₁ W₁ α) :
      PubTele F Ctx P₂ Ch₂ W₂ α

namespace PubTele

variable {F : Type} [AddCommGroup F]

/-- Lower `PubTele` directly to `MaskPlan` using additive `ct - pad` unmasking! -/
def toMaskPlan {Ctx : Type} {P : VecTy F} {Ch W α : Type} :
    PubTele F Ctx P Ch W α → MaskPlan Ctx P.Carrier W α
  | .ret f => .ret f
  | .draw d accept rest => .draw d accept fun c => (rest c).toMaskPlan
  | .round M d accept _ rest =>
      .round d accept M.subUnmask M.subUnmask_inj fun c => (rest c).toMaskPlan
  | .reindex equivP _ equivW inner =>
      .reindex equivP.symm equivW inner.toMaskPlan

/-- Render unmasked `Interact Base α` verifier. -/
def unmasked (Base : Oracles) {Ctx : Type} {P : VecTy F} {Ch W α : Type}
    (pt : PubTele F Ctx P Ch W α) (ctx : Ctx) : Interact Base α :=
  pt.toMaskPlan.unmasked Base ctx

/-- Render closure-free OTP-masked `Interact Base W` wire verifier. -/
def wire (Base : Oracles) {Ctx : Type} {P : VecTy F} {Ch W α : Type}
    (pt : PubTele F Ctx P Ch W α) : Interact Base W :=
  pt.toMaskPlan.wire Base

/-- Pure mathematical unmasking evaluator recovering `α` from `(w, ctx, pads)`. -/
def replay {Ctx : Type} {P : VecTy F} {Ch W α : Type}
    (pt : PubTele F Ctx P Ch W α) (w : W) (ctx : Ctx) (pads : P.Carrier) : α :=
  pt.toMaskPlan.replay w ctx pads

/-- Honest unmasked prover output given `ctx` and challenge tuple `ch : Ch`. -/
def evalHonest {Ctx : Type} {P : VecTy F} {Ch W α : Type} :
    PubTele F Ctx P Ch W α → Ctx → Ch → α
  | .ret f, ctx, _ => f ctx
  | .draw _ _ rest, ctx, ch => (rest ch.1).evalHonest ctx ch.2
  | .round _ _ _ honest rest, ctx, ch => (rest ch.1).evalHonest (ctx, honest ctx) ch.2
  | .reindex _ equivCh _ inner, ctx, ch₂ => inner.evalHonest ctx (equivCh.symm ch₂)

/-- Honest unmasked prover messages `m₀(ctx, ch) : P.Carrier` across all rounds of `pt`. -/
def honestMsgs {Ctx : Type} {P : VecTy F} {Ch W α : Type} :
    PubTele F Ctx P Ch W α → Ctx → Ch → P.Carrier
  | .ret _, _, _ => (() : VecTy.unit.Carrier)
  | .draw _ _ rest, ctx, ch => (rest ch.1).honestMsgs ctx ch.2
  | .round _ _ _ honest rest, ctx, ch =>
      let m := honest ctx
      ((m, (rest ch.1).honestMsgs (ctx, m) ch.2) : (VecTy.prod _ _).Carrier)
  | .reindex equivP equivCh _ inner, ctx, ch₂ =>
      equivP (inner.honestMsgs ctx (equivCh.symm ch₂))

/-- Additive OTP pad encryption `p ↦ honestMsgs ctx ch + p` (`Pads ≃ Pads`, ready for `TriangularMultiStageProto.encPad`). -/
def encPad {Ctx : Type} {P : VecTy F} {Ch W α : Type}
    (pt : PubTele F Ctx P Ch W α) (ctx : Ctx) (ch : Ch) : P.Carrier ≃ P.Carrier where
  toFun p := pt.honestMsgs ctx ch + p
  invFun ct := ct - pt.honestMsgs ctx ch
  left_inv p := add_sub_cancel_left _ p
  right_inv ct := add_sub_cancel _ ct

/-- Honest OTP-masked wire transcript produced by `ctx`, challenges `ch`, and pads `pads`. -/
def simWire {Ctx : Type} {P : VecTy F} {Ch W α : Type} :
    PubTele F Ctx P Ch W α → Ctx → Ch → P.Carrier → W
  | .ret _, _, _, _ => ()
  | .draw _ _ rest, ctx, ch, pads =>
      (ch.1, (rest ch.1).simWire ctx ch.2 pads)
  | .round M (P := P_tail) _ _ honest rest, ctx, ch, pads =>
      let p : M.Carrier × P_tail.Carrier := pads
      let m := honest ctx
      (m + p.1, ch.1, (rest ch.1).simWire (ctx, m) ch.2 p.2)
  | .reindex equivP equivCh equivW inner, ctx, ch₂, p₂ =>
      equivW (inner.simWire ctx (equivCh.symm ch₂) (equivP.symm p₂))

/-- **Universal OTP Completeness Identity (`replay_simWire`):**
replaying the honest OTP-masked wire transcript `(pt.simWire ctx ch pads)` against `pads`
recovers `pt.evalHonest ctx ch` identically for every `pads : P.Carrier`! -/
theorem replay_simWire {Ctx : Type} {P : VecTy F} {Ch W α : Type}
    (pt : PubTele F Ctx P Ch W α) (ctx : Ctx) (ch : Ch) (pads : P.Carrier) :
    pt.replay (pt.simWire ctx ch pads) ctx pads = pt.evalHonest ctx ch := by
  induction pt with
  | ret _ => rfl
  | draw _ _ _ ih =>
      exact ih ch.1 ctx ch.2 pads
  | @round _ _ M P_tail _ _ _ d accept honest rest ih =>
      let p : M.Carrier × P_tail.Carrier := pads
      change (rest ch.1).toMaskPlan.replay ((rest ch.1).simWire (ctx, honest ctx) ch.2 p.2)
        (ctx, M.subUnmask (honest ctx + p.1) p.1) p.2 =
        (rest ch.1).evalHonest (ctx, honest ctx) ch.2
      rw [VecTy.subUnmask_add_pad M (honest ctx) p.1]
      exact ih ch.1 (ctx, honest ctx) ch.2 p.2
  | reindex equivP equivCh equivW _ ih =>
      dsimp only [replay, toMaskPlan, MaskPlan.replay, simWire, evalHonest]
      rw [Equiv.symm_apply_apply]
      exact ih ctx (equivCh.symm ch) (equivP.symm pads)

/-- Pull back secret context along `g : Ctx' → Ctx`. -/
def comapCtx {Ctx Ctx' : Type} {P : VecTy F} {Ch W α : Type} (g : Ctx' → Ctx) :
    PubTele F Ctx P Ch W α → PubTele F Ctx' P Ch W α
  | .ret f => .ret fun ctx' => f (g ctx')
  | .draw d accept rest => .draw d accept fun c => (rest c).comapCtx g
  | .round M d accept honest rest =>
      .round M d accept (fun ctx' => honest (g ctx'))
        (fun c => (rest c).comapCtx fun cm => (g cm.1, cm.2))
  | .reindex equivP equivCh equivW inner =>
      .reindex equivP equivCh equivW (inner.comapCtx g)

@[simp] theorem toMaskPlan_comapCtx {Ctx Ctx' : Type} {P : VecTy F} {Ch W α : Type}
    (g : Ctx' → Ctx) (pt : PubTele F Ctx P Ch W α) :
    (pt.comapCtx g).toMaskPlan = pt.toMaskPlan.comapCtx g := by
  induction pt generalizing Ctx' with
  | ret _ => rfl
  | draw d accept _ ih =>
      exact congrArg (MaskPlan.draw d accept) (funext fun c => ih c g)
  | round M d accept _ _ ih =>
      exact congrArg (MaskPlan.round d accept M.subUnmask M.subUnmask_inj)
        (funext fun c => ih c _)
  | reindex _ _ _ _ ih =>
      exact congrArg _ (ih g)

/-- Single OTP-masked round with flat pad `M`, challenge `Chal`, and wire `M.Carrier × Chal`. -/
def sendDraw (Ctx : Type) (M : VecTy F) {Chal : Type}
    (d : Draw Chal) (honest : Ctx → M.Carrier)
    (accept : Chal → Bool := fun _ => true) :
    PubTele F Ctx M Chal (M.Carrier × Chal) (M.Carrier × Chal) :=
  let eP : (M.prod .unit).Carrier ≃+ M.Carrier :=
    { toFun := fun (p : M.Carrier × PUnit) => p.1
      invFun := fun m => ((m, ()) : M.Carrier × PUnit)
      left_inv := fun (_ : M.Carrier × PUnit) => Prod.ext rfl rfl
      right_inv := fun _ => rfl
      map_add' := fun (_ _ : M.Carrier × PUnit) => rfl }
  .reindex eP
    { toFun := Prod.fst
      invFun := fun c => (c, ())
      left_inv := fun ⟨_, ⟨⟩⟩ => rfl
      right_inv := fun _ => rfl }
    { toFun := fun w => (w.1, w.2.1)
      invFun := fun w => (w.1, w.2, ())
      left_inv := fun ⟨_, _, ⟨⟩⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
    (.round M d accept honest fun c => .ret fun cm => (cm.2, c))

/-- Single challenge-only draw (`Pads = .unit`, `Wire = Chal`). -/
def ofDraw (Ctx : Type) {Chal : Type}
    (d : Draw Chal) (accept : Chal → Bool := fun _ => true) :
    PubTele F Ctx .unit Chal Chal Chal :=
  .reindex (AddEquiv.refl (VecTy.unit (F := F)).Carrier)
    { toFun := Prod.fst
      invFun := fun c => (c, ())
      left_inv := fun ⟨_, ⟨⟩⟩ => rfl
      right_inv := fun _ => rfl }
    { toFun := Prod.fst
      invFun := fun c => (c, ())
      left_inv := fun ⟨_, ⟨⟩⟩ => rfl
      right_inv := fun _ => rfl }
    (.draw d accept fun c => .ret fun _ => c)

/-- Sequential composition of `PubTele` plans (`Pads = .prod P₁ P₂`, automatic `Module F`). -/
def bind {Ctx : Type} {P₁ P₂ : VecTy F} {Ch₁ Ch₂ W₁ W₂ α β : Type}
    (pt₁ : PubTele F Ctx P₁ Ch₁ W₁ α)
    (pt₂ : PubTele F (Ctx × α) P₂ Ch₂ W₂ β) :
    PubTele F Ctx (.prod P₁ P₂) (Ch₁ × Ch₂) (W₁ × W₂) β :=
  match pt₁ with
  | .ret g =>
      let eP : P₂.Carrier ≃+ (VecTy.prod .unit P₂).Carrier :=
        { toFun := fun p₂ => (((), p₂) : PUnit × P₂.Carrier)
          invFun := fun (up : PUnit × P₂.Carrier) => up.2
          left_inv := fun _ => rfl
          right_inv := fun (_ : PUnit × P₂.Carrier) => Prod.ext rfl rfl
          map_add' := fun _ _ => rfl }
      .reindex eP
        { toFun := fun ch₂ => ((), ch₂)
          invFun := Prod.snd
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨⟩, _⟩ => rfl }
        { toFun := fun w₂ => ((), w₂)
          invFun := Prod.snd
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨⟩, _⟩ => rfl }
        (pt₂.comapCtx fun ctx => (ctx, g ctx))
  | .draw d accept rest =>
      .reindex (AddEquiv.refl (P₁.prod P₂).Carrier)
        { toFun := fun c => ((c.1, c.2.1), c.2.2)
          invFun := fun c => (c.1.1, c.1.2, c.2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        { toFun := fun w => ((w.1, w.2.1), w.2.2)
          invFun := fun w => (w.1.1, w.1.2, w.2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        (.draw d accept fun c => (rest c).bind pt₂)
  | .round (P := P_tail) M d accept honest rest =>
      let eP : (M.prod (P_tail.prod P₂)).Carrier ≃+ ((M.prod P_tail).prod P₂).Carrier :=
        { toFun := fun (p : M.Carrier × (P_tail.Carrier × P₂.Carrier)) =>
            (((p.1, p.2.1), p.2.2) : (M.Carrier × P_tail.Carrier) × P₂.Carrier)
          invFun := fun (p : (M.Carrier × P_tail.Carrier) × P₂.Carrier) =>
            ((p.1.1, (p.1.2, p.2)) : M.Carrier × (P_tail.Carrier × P₂.Carrier))
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          map_add' := fun (_ _ : M.Carrier × (P_tail.Carrier × P₂.Carrier)) => rfl }
      .reindex eP
        { toFun := fun c => ((c.1, c.2.1), c.2.2)
          invFun := fun c => (c.1.1, c.1.2, c.2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        { toFun := fun w => ((w.1, w.2.1, w.2.2.1), w.2.2.2)
          invFun := fun w => (w.1.1, w.1.2.1, w.1.2.2, w.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
        (.round M d accept honest fun c =>
          (rest c).bind (pt₂.comapCtx fun cma => (cma.1.1, cma.2)))
  | .reindex (P₁ := P₁') equivP equivCh equivW inner =>
      let eP : (P₁'.prod P₂).Carrier ≃+ (P₁.prod P₂).Carrier :=
        { toFun := fun (p : P₁'.Carrier × P₂.Carrier) =>
            ((equivP p.1, p.2) : P₁.Carrier × P₂.Carrier)
          invFun := fun (p : P₁.Carrier × P₂.Carrier) =>
            ((equivP.symm p.1, p.2) : P₁'.Carrier × P₂.Carrier)
          left_inv := fun ⟨p₁, _⟩ => Prod.ext (equivP.left_inv p₁) rfl
          right_inv := fun ⟨p₁, _⟩ => Prod.ext (equivP.right_inv p₁) rfl
          map_add' := fun (a b : P₁'.Carrier × P₂.Carrier) =>
            Prod.ext (equivP.map_add a.1 b.1) rfl }
      .reindex eP
        (equivCh.prodCongr (Equiv.refl Ch₂))
        (equivW.prodCongr (Equiv.refl W₂))
        (inner.bind pt₂)

/-- `n`-round `PubTele` loop with flat `Pads = (.vec n Pad).Carrier = (Fin n → Pad.Carrier)`! -/
def loop {Ctx S : Type} {Pad : VecTy F} {Ch W : Type} :
    (n : ℕ) →
    (Fin n → PubTele F (Ctx × S) Pad Ch W S) →
    PubTele F (Ctx × S) (.vec n Pad) (Fin n → Ch) (Fin n → W) S
  | 0, _ =>
      let eP : (VecTy.unit (F := F)).Carrier ≃+ (VecTy.vec 0 Pad).Carrier :=
        { toFun := fun (_ : PUnit) => (Fin.elim0 : Fin 0 → Pad.Carrier)
          invFun := fun (_ : Fin 0 → Pad.Carrier) => (() : PUnit)
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => Fin.elim0 i
          map_add' := fun _ _ => funext fun i => Fin.elim0 i }
      .reindex eP
        { toFun := fun _ => Fin.elim0
          invFun := fun _ => ()
          left_inv := fun ⟨⟩ => rfl
          right_inv := fun f => funext fun i => Fin.elim0 i }
        { toFun := fun _ => Fin.elim0
          invFun := fun _ => ()
          left_inv := fun ⟨⟩ => rfl
          right_inv := fun f => funext fun i => Fin.elim0 i }
        (.ret fun cs : Ctx × S => cs.2)
  | n + 1, ptStep =>
      let eP : (Pad.prod (.vec n Pad)).Carrier ≃+ (VecTy.vec (n + 1) Pad).Carrier :=
        { toFun := fun (p : Pad.Carrier × (Fin n → Pad.Carrier)) =>
            (Fin.cases p.1 p.2 : Fin (n + 1) → Pad.Carrier)
          invFun := fun (f : Fin (n + 1) → Pad.Carrier) =>
            ((f 0, fun i : Fin n => f i.succ) : Pad.Carrier × (Fin n → Pad.Carrier))
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun f => funext fun i => by cases i using Fin.cases <;> rfl
          map_add' := fun (a b : Pad.Carrier × (Fin n → Pad.Carrier)) =>
            funext fun i => by cases i using Fin.cases <;> rfl }
      .reindex eP
        { toFun := fun c => Fin.cases c.1 c.2
          invFun := fun f => (f 0, fun i : Fin n => f i.succ)
          left_inv := fun ⟨_, _⟩ => by ext <;> simp
          right_inv := fun f => funext fun i => by cases i using Fin.cases <;> rfl }
        { toFun := fun w => Fin.cases w.1 w.2
          invFun := fun f => (f 0, fun i : Fin n => f i.succ)
          left_inv := fun ⟨_, _⟩ => by ext <;> simp
          right_inv := fun f => funext fun i => by cases i using Fin.cases <;> rfl }
        ((ptStep 0).bind
          ((loop n fun i : Fin n => ptStep i.succ).comapCtx fun cs₁ => (cs₁.1.1, cs₁.2)))

end PubTele

/-! ## 3. Generic `Eq.rec`-Free `MaskSpongePlan` & `wire_aligned` (`Chained.MaskSpongePlan`) -/

namespace Chained

/-- Structural sponge lowering plan over `mp : MaskPlan Ctx Pads Wire α`
(`rfl` across `.reindex`, zero `Eq.rec` across `comapCtx`, `bind`, and `loop`!). -/
def MaskSpongePlan {Digest : Type} (Block Out : Type) (SQ : SqueezeSpec Digest Out) :
    (Proof : Type) → {Ctx Pads Wire α : Type} → MaskPlan Ctx Pads Wire α → Type 1
  | Proof, _, _, _, _, .ret _ =>
      ULift.{1} (Proof ≃ Unit)
  | Proof, _, _, _, _, .draw d accept rest =>
      Σ (P' : Type) (rp : RoundPlan Block Out SQ Unit d accept),
        ULift.{1} (Proof ≃ rp.Raw × P') ×
        (∀ c, MaskSpongePlan Block Out SQ P' (rest c))
  | Proof, _, _, _, _, .round (Msg := Msg) d accept _ _ rest =>
      Σ (P' : Type) (rp : RoundPlan Block Out SQ Msg d accept),
        ULift.{1} (Proof ≃ (Msg × rp.Raw) × P') ×
        (∀ c, MaskSpongePlan Block Out SQ P' (rest c))
  | Proof, _, _, _, _, .reindex _ _ inner =>
      MaskSpongePlan Block Out SQ Proof inner

namespace MaskSpongePlan

variable {Digest Block Out : Type} {SQ : SqueezeSpec Digest Out}

/-- Reindex the outer `Proof` type along `e : P₂ ≃ P₁`. -/
def reindex {P₁ P₂ Ctx Pads Wire α : Type} (e : P₂ ≃ P₁)
    {mp : MaskPlan Ctx Pads Wire α} (ms : MaskSpongePlan Block Out SQ P₁ mp) :
    MaskSpongePlan Block Out SQ P₂ mp :=
  match mp, ms with
  | .ret _, ms => ⟨e.trans ms.down⟩
  | .draw _ _ _, ms => ⟨ms.1, ms.2.1, ⟨e.trans ms.2.2.1.down⟩, ms.2.2.2⟩
  | .round _ _ _ _ _, ms => ⟨ms.1, ms.2.1, ⟨e.trans ms.2.2.1.down⟩, ms.2.2.2⟩
  | .reindex _ _ inner, ms => reindex e (mp := inner) ms

def ret {Ctx α : Type} (f : Ctx → α) :
    MaskSpongePlan Block Out SQ Unit (MaskPlan.ret f) :=
  ⟨Equiv.refl Unit⟩

def draw {Ctx Chal Pads Wire P' α : Type}
    {d : Draw Chal} {accept : Chal → Bool} {rest : Chal → MaskPlan Ctx Pads Wire α}
    (rp : RoundPlan Block Out SQ Unit d accept)
    (cont : ∀ c, MaskSpongePlan Block Out SQ P' (rest c)) :
    MaskSpongePlan Block Out SQ (rp.Raw × P') (.draw d accept rest) :=
  ⟨P', rp, ⟨Equiv.refl _⟩, cont⟩

def round {Ctx Msg Chal Pads Wire P' α : Type}
    {d : Draw Chal} {accept : Chal → Bool}
    {unmask : Msg → Msg → Msg} {hinj : ∀ pad, Function.Injective (fun ct => unmask ct pad)}
    {rest : Chal → MaskPlan (Ctx × Msg) Pads Wire α}
    (rp : RoundPlan Block Out SQ Msg d accept)
    (cont : ∀ c, MaskSpongePlan Block Out SQ P' (rest c)) :
    MaskSpongePlan Block Out SQ ((Msg × rp.Raw) × P') (.round d accept unmask hinj rest) :=
  ⟨P', rp, ⟨Equiv.refl _⟩, cont⟩

/-- 1-round `MaskSpongePlan` for `MaskPlan.sendDraw` (`Proof = Msg × rp.Raw`). -/
def ofSendDraw {Ctx Msg Chal : Type}
    {unmask : Msg → Msg → Msg}
    {unmask_inj : ∀ pad : Msg, Function.Injective (fun ct => unmask ct pad)}
    {d : Draw Chal} {accept : Chal → Bool}
    (rp : RoundPlan Block Out SQ Msg d accept) :
    MaskSpongePlan Block Out SQ (Msg × rp.Raw)
      (MaskPlan.sendDraw Ctx Msg unmask unmask_inj d accept) :=
  (round rp fun _ => ret _).reindex (Equiv.prodPUnit (Msg × rp.Raw)).symm

/-- 1-round PoW-free `MaskSpongePlan` for `MaskPlan.sendDraw` (`Proof = Msg`). -/
def ofSendDrawNoPow {Ctx Msg Chal : Type}
    {unmask : Msg → Msg → Msg}
    {unmask_inj : ∀ pad : Msg, Function.Injective (fun ct => unmask ct pad)}
    {d : Draw Chal} {accept : Chal → Bool}
    (rp : RoundPlan Block Out SQ Msg d accept) [Unique rp.Raw] :
    MaskSpongePlan Block Out SQ Msg
      (MaskPlan.sendDraw Ctx Msg unmask unmask_inj d accept) :=
  (ofSendDraw rp).reindex
    { toFun := fun m => (m, default)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, r⟩ => Prod.ext rfl (Unique.eq_default r).symm }

/-- 1-round `MaskSpongePlan` for `MaskPlan.ofDraw` (`Proof = rp.Raw`). -/
def ofDraw {Ctx Chal : Type} {d : Draw Chal} {accept : Chal → Bool}
    (rp : RoundPlan Block Out SQ Unit d accept) :
    MaskSpongePlan Block Out SQ rp.Raw (MaskPlan.ofDraw Ctx d accept) :=
  (draw rp fun _ => ret _).reindex (Equiv.prodPUnit rp.Raw).symm

/-- 1-round PoW-free `MaskSpongePlan` for `MaskPlan.ofDraw` (`Proof = Unit`). -/
def ofDrawNoPow {Ctx Chal : Type} {d : Draw Chal} {accept : Chal → Bool}
    (rp : RoundPlan Block Out SQ Unit d accept) [Unique rp.Raw] :
    MaskSpongePlan Block Out SQ Unit (MaskPlan.ofDraw Ctx d accept) :=
  (ofDraw rp).reindex
    { toFun := fun _ => default
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun r => (Unique.eq_default r).symm }

/-- Transport `MaskSpongePlan` across `mp.comapCtx g` with identical `Proof` type! -/
def comapCtx {Proof Ctx Ctx' Pads Wire α : Type} (g : Ctx' → Ctx) :
    {mp : MaskPlan Ctx Pads Wire α} →
    MaskSpongePlan Block Out SQ Proof mp →
    MaskSpongePlan Block Out SQ Proof (mp.comapCtx g)
  | .ret _, ms => ms
  | .draw _ _ _, ms => ⟨ms.1, ms.2.1, ms.2.2.1, fun c => comapCtx g (ms.2.2.2 c)⟩
  | .round (Msg := Msg) _ _ _ _ _, ms =>
      ⟨ms.1, ms.2.1, ms.2.2.1, fun c =>
        comapCtx (fun cm : Ctx' × Msg => (g cm.1, cm.2)) (ms.2.2.2 c)⟩
  | .reindex _ _ inner, ms => comapCtx g (mp := inner) ms

/-- Sequential composition of `MaskSpongePlan`s across `mp₁.bind mp₂` (`Proof = P₁ × P₂`). -/
def bind {Proof₁ Proof₂ Ctx P₁ W₁ P₂ W₂ α β : Type} :
    {mp₁ : MaskPlan Ctx P₁ W₁ α} → {mp₂ : MaskPlan (Ctx × α) P₂ W₂ β} →
    MaskSpongePlan Block Out SQ Proof₁ mp₁ →
    MaskSpongePlan Block Out SQ Proof₂ mp₂ →
    MaskSpongePlan Block Out SQ (Proof₁ × Proof₂) (mp₁.bind mp₂)
  | .ret g, _, ms₁, ms₂ =>
      (ms₂.comapCtx fun ctx => (ctx, g ctx)).reindex
        ((Equiv.prodCongr ms₁.down (Equiv.refl Proof₂)).trans (Equiv.punitProd Proof₂))
  | .draw _ _ _, _, ms₁, ms₂ =>
      ⟨ms₁.1 × Proof₂, ms₁.2.1,
       ⟨(Equiv.prodCongr ms₁.2.2.1.down (Equiv.refl Proof₂)).trans
          (Equiv.prodAssoc _ ms₁.1 Proof₂)⟩,
       fun c => bind (ms₁.2.2.2 c) ms₂⟩
  | .round (Msg := Msg) _ _ _ _ _, _, ms₁, ms₂ =>
      ⟨ms₁.1 × Proof₂, ms₁.2.1,
       ⟨(Equiv.prodCongr ms₁.2.2.1.down (Equiv.refl Proof₂)).trans
          (Equiv.prodAssoc _ ms₁.1 Proof₂)⟩,
       fun c => bind (ms₁.2.2.2 c) (ms₂.comapCtx fun cma : (Ctx × Msg) × α => (cma.1.1, cma.2))⟩
  | .reindex _ _ inner, _, ms₁, ms₂ =>
      bind (mp₁ := inner) ms₁ ms₂

/-- `n`-round `MaskSpongePlan` loop with flat array proof `Fin n → StepProof`! -/
def loop {Ctx S Pad W StepProof : Type} :
    (n : ℕ) → {mpStep : Fin n → MaskPlan (Ctx × S) Pad W S} →
    (∀ i : Fin n, MaskSpongePlan Block Out SQ StepProof (mpStep i)) →
    MaskSpongePlan Block Out SQ (Fin n → StepProof) (MaskPlan.loop n mpStep)
  | 0, _, _ =>
      (ret _).reindex
        { toFun := fun _ => ()
          invFun := fun _ => Fin.elim0
          left_inv := fun f => funext fun i => Fin.elim0 i
          right_inv := fun ⟨⟩ => rfl }
  | n + 1, _, hstep =>
      ((hstep 0).bind ((loop n fun i : Fin n => hstep i.succ).comapCtx
        fun cs₁ => (cs₁.1.1, cs₁.2))).reindex
        { toFun := fun f => (f 0, fun i : Fin n => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }

/-- Lower `MaskSpongePlan` directly to a `SpongePlan` on `mp.wire Base`! -/
def toSpongePlan (Base : Oracles) {Proof Ctx Pads Wire α : Type} :
    {mp : MaskPlan Ctx Pads Wire α} →
    MaskSpongePlan Block Out SQ Proof mp →
    SpongePlan Block Out SQ Proof (mp.wire Base)
  | .ret _, ms => (SpongePlan.ret ()).reindex ms.down
  | .draw _ _ _, ms =>
      let rp := ms.2.1
      let eDraw : rp.Raw × ms.1 ≃ (Unit × rp.Raw) × ms.1 :=
        (Equiv.punitProd rp.Raw).symm.prodCongr (Equiv.refl ms.1)
      (SpongePlan.round rp fun _ c =>
        ((toSpongePlan Base (ms.2.2.2 c)).bindUnitRight fun w =>
          SpongePlan.ret (c, w))).reindex (ms.2.2.1.down.trans eDraw)
  | .round _ _ _ _ _, ms =>
      (SpongePlan.round ms.2.1 fun ct c =>
        ((toSpongePlan Base (ms.2.2.2 c)).bindUnitRight fun w =>
          SpongePlan.ret (ct, c, w))).reindex ms.2.2.1.down
  | .reindex _ equivW inner, ms =>
      (toSpongePlan Base (mp := inner) ms).bindUnitRight fun w =>
        SpongePlan.ret (equivW w)

/-- Pure `MaskCert` + `MaskSpongePlan` rate alignment predicate (recursive on `mc : MaskCert`!). -/
def Aligned (blockRefs : Block → Finset Digest) (rateFS : ℝ) :
    {Proof Ctx Pads Wire α : Type} →
    {P : AlgPot Ctx} → {Q : α → AlgPot Ctx} →
    {mp : MaskPlan Ctx Pads Wire α} →
    MaskCert P Q mp → MaskSpongePlan Block Out SQ Proof mp → Prop
  | _, _, _, _, _, _, _, _, .ret _ _, _ => True
  | _, _, _, _, _, _, _, _, .draw ε _ _ _ hcont, ms =>
      let rp := ms.2.1
      rp.scale * ε ≤ rateFS ∧
      (∀ j : Fin rp.S, blockRefs (rp.contBlock j) = ∅) ∧
      (rp.L = 0 ∧ Nonempty (Subsingleton rp.Raw)) ∧
      (∀ c, Aligned blockRefs rateFS (hcont c) (ms.2.2.2 c))
  | _, _, _, _, _, _, _, _, .round ε _ _ δ_msg _ _ _ hcont, ms =>
      let rp := ms.2.1
      rp.scale * ε ≤ rateFS ∧
      (∀ j : Fin rp.S, blockRefs (rp.contBlock j) = ∅) ∧
      ((rp.L = 0 ∧ Nonempty (Subsingleton rp.Raw)) ∨ (∀ ctx m, δ_msg ctx m = 0)) ∧
      (∀ c, Aligned blockRefs rateFS (hcont c) (ms.2.2.2 c))
  | _, _, _, _, _, _, _, _, .reindex hinner, ms =>
      Aligned blockRefs rateFS hinner ms

theorem aligned_reindex {blockRefs : Block → Finset Digest} {rateFS : ℝ}
    {P₁ P₂ Ctx Pads Wire α : Type} (e : P₂ ≃ P₁)
    {P : AlgPot Ctx} {Q : α → AlgPot Ctx} {mp : MaskPlan Ctx Pads Wire α}
    {mc : MaskCert P Q mp} {ms : MaskSpongePlan Block Out SQ P₁ mp}
    (h : Aligned blockRefs rateFS mc ms) :
    Aligned blockRefs rateFS mc (ms.reindex e) :=
  match mc, ms, h with
  | .ret _ _, _, _ => trivial
  | .draw _ _ _ _ _, _, h => h
  | .round _ _ _ _ _ _ _ _, _, h => h
  | .reindex hinner, ms, h => aligned_reindex e (mc := hinner) (ms := ms) h

theorem aligned_comapCtx {blockRefs : Block → Finset Digest} {rateFS : ℝ}
    {Ctx Ctx' Pads Wire Proof α : Type} (g : Ctx' → Ctx) :
    ∀ {P : AlgPot Ctx} {Q : α → AlgPot Ctx} {mp : MaskPlan Ctx Pads Wire α}
      {mc : MaskCert P Q mp} {ms : MaskSpongePlan Block Out SQ Proof mp},
      Aligned blockRefs rateFS mc ms →
      Aligned blockRefs rateFS (mc.comapCtx g) (ms.comapCtx g)
  | _, _, _, .ret _ _, _, _ => trivial
  | _, _, _, .draw _ _ _ _ hcont, ms, h =>
      ⟨h.1, h.2.1, h.2.2.1, fun c =>
        aligned_comapCtx g (mc := hcont c) (ms := ms.2.2.2 c) (h.2.2.2 c)⟩
  | _, _, _, .round (Msg := Msg) _ _ _ _ _ _ _ hcont, ms, h =>
      ⟨h.1, h.2.1,
       h.2.2.1.elim Or.inl (fun h2 => Or.inr fun ctx' m => h2 (g ctx') m),
       fun c =>
         aligned_comapCtx (fun cm : Ctx' × Msg => (g cm.1, cm.2))
           (mc := hcont c) (ms := ms.2.2.2 c) (h.2.2.2 c)⟩
  | _, _, _, .reindex hinner, ms, h =>
      aligned_comapCtx g (mc := hinner) (ms := ms) h

theorem aligned_conseqPre {blockRefs : Block → Finset Digest} {rateFS : ℝ}
    {Ctx Pads Wire Proof α : Type} :
    ∀ {P P' : AlgPot Ctx} {Q : α → AlgPot Ctx}
      (hleP : ∀ ctx, P'.σ ctx ≤ P.σ ctx ∧ P'.δ ctx ≤ P.δ ctx)
      {mp : MaskPlan Ctx Pads Wire α}
      {mc : MaskCert P' Q mp} {ms : MaskSpongePlan Block Out SQ Proof mp},
      Aligned blockRefs rateFS mc ms →
      Aligned blockRefs rateFS (mc.conseqPre hleP) ms
  | _, _, _, _, _, .ret _ _, _, _ => trivial
  | _, _, _, _, _, .draw _ _ _ _ _, _, h => h
  | _, _, _, _, _, .round _ _ _ _ _ _ _ _, _, h => h
  | _, _, _, hleP, _, .reindex hinner, ms, h => aligned_conseqPre hleP (mc := hinner) (ms := ms) h

theorem aligned_conseqPost {blockRefs : Block → Finset Digest} {rateFS : ℝ}
    {Ctx Pads Wire Proof α : Type} :
    ∀ {P : AlgPot Ctx} {Q Q' : α → AlgPot Ctx}
      (hleQ : ∀ a ctx, (Q' a).σ ctx ≤ (Q a).σ ctx ∧ (Q' a).δ ctx ≤ (Q a).δ ctx)
      {mp : MaskPlan Ctx Pads Wire α}
      {mc : MaskCert P Q mp} {ms : MaskSpongePlan Block Out SQ Proof mp},
      Aligned blockRefs rateFS mc ms →
      Aligned blockRefs rateFS (mc.conseqPost hleQ) ms
  | _, _, _, _, _, .ret _ _, _, _ => trivial
  | _, _, _, hleQ, _, .draw _ _ _ _ hcont, ms, h =>
      ⟨h.1, h.2.1, h.2.2.1, fun c =>
        aligned_conseqPost hleQ (mc := hcont c) (ms := ms.2.2.2 c) (h.2.2.2 c)⟩
  | _, _, _, hleQ, _, .round _ _ _ _ _ _ _ hcont, ms, h =>
      ⟨h.1, h.2.1, h.2.2.1, fun c =>
        aligned_conseqPost (fun a cm => hleQ a cm.1) (mc := hcont c) (ms := ms.2.2.2 c) (h.2.2.2 c)⟩
  | _, _, _, hleQ, _, .reindex hinner, ms, h =>
      aligned_conseqPost hleQ (mc := hinner) (ms := ms) h

theorem aligned_bind {blockRefs : Block → Finset Digest} {rateFS : ℝ}
    {Ctx P₁ W₁ P₂ W₂ Proof₁ Proof₂ α β : Type} :
    ∀ {P : AlgPot Ctx} {Q : AlgPot (Ctx × α)} {R : β → AlgPot Ctx}
      {mp₁ : MaskPlan Ctx P₁ W₁ α} {mp₂ : MaskPlan (Ctx × α) P₂ W₂ β}
      {mc₁ : MaskCert P
        (fun a => ⟨fun ctx => Q.σ (ctx, a), fun ctx => Q.δ (ctx, a),
          fun ctx => Q.σ_nonneg (ctx, a), fun ctx => Q.δ_nonneg (ctx, a)⟩) mp₁}
      {mc₂ : MaskCert Q (fun b => (R b).comap Prod.fst) mp₂}
      {ms₁ : MaskSpongePlan Block Out SQ Proof₁ mp₁}
      {ms₂ : MaskSpongePlan Block Out SQ Proof₂ mp₂},
      Aligned blockRefs rateFS mc₁ ms₁ →
      Aligned blockRefs rateFS mc₂ ms₂ →
      Aligned blockRefs rateFS (mc₁.bind mc₂) (ms₁.bind ms₂)
  | _, _, _, _, _, .ret g hle, _, _, ms₂, _, h₂ =>
      aligned_reindex _ (aligned_conseqPre hle (aligned_comapCtx (fun ctx => (ctx, g ctx)) (ms := ms₂) h₂))
  | _, _, _, _, _, .draw _ _ _ _ hcont, _, ms₁, _, h₁, h₂ =>
      ⟨h₁.1, h₁.2.1, h₁.2.2.1, fun c =>
        aligned_bind (mc₁ := hcont c) (ms₁ := ms₁.2.2.2 c) (h₁.2.2.2 c) h₂⟩
  | _, Q, _, _, _, .round (Msg := Msg) _ _ _ _ _ _ _ hcont, _, ms₁, ms₂, h₁, h₂ =>
      ⟨h₁.1, h₁.2.1, h₁.2.2.1, fun c =>
        aligned_bind (Q := Q.comap (fun cma : (Ctx × Msg) × α => (cma.1.1, cma.2)))
          (mc₁ := hcont c) (ms₁ := ms₁.2.2.2 c) (h₁.2.2.2 c)
          (aligned_comapCtx (fun cma : (Ctx × Msg) × α => (cma.1.1, cma.2)) (ms := ms₂) h₂)⟩
  | _, _, _, _, _, .reindex hinner, _, ms₁, _, h₁, h₂ =>
      aligned_bind (mc₁ := hinner) (ms₁ := ms₁) h₁ h₂

theorem aligned_loop {blockRefs : Block → Finset Digest} {rateFS : ℝ}
    {Ctx S Pad W StepProof : Type} (n : ℕ)
    {P : Fin (n + 1) → AlgPot (Ctx × S)}
    {mpStep : Fin n → MaskPlan (Ctx × S) Pad W S}
    {mcStep : ∀ i : Fin n,
      MaskCert (P i.castSucc)
        (fun s' => ⟨fun cs => (P i.succ).σ (cs.1, s'), fun cs => (P i.succ).δ (cs.1, s'),
          fun cs => (P i.succ).σ_nonneg (cs.1, s'),
          fun cs => (P i.succ).δ_nonneg (cs.1, s')⟩)
        (mpStep i)}
    {msStep : ∀ i : Fin n, MaskSpongePlan Block Out SQ StepProof (mpStep i)}
    (hstep : ∀ i : Fin n, Aligned blockRefs rateFS (mcStep i) (msStep i)) :
    Aligned blockRefs rateFS (MaskCert.loop n mcStep) (MaskSpongePlan.loop n msStep) := by
  induction n with
  | zero => exact aligned_reindex _ trivial
  | succ n ih =>
      have htail := ih (P := fun i => P i.succ) (mpStep := fun i => mpStep i.succ)
        (mcStep := fun i => mcStep i.succ) (msStep := fun i => msStep i.succ)
        (fun i => hstep i.succ)
      exact aligned_reindex _ (aligned_bind
        (Q := (P (Fin.succ 0)).comap fun cs₁ : (Ctx × S) × S => (cs₁.1.1, cs₁.2))
        (hstep 0)
        (aligned_comapCtx (fun cs₁ : (Ctx × S) × S => (cs₁.1.1, cs₁.2)) htail))

/-- **Universal OTP Wire Sponge Alignment Theorem (`wire_aligned`):**
proves `Chained.SpongeAligned` for `mc.wire_sound` and `ms.toSpongePlan Base` once and for all
in `Drift.Core` (zero `Eq.rec`, zero per-protocol `MaskSponge` glue)! -/
theorem wire_aligned {Base : Oracles} {BaseH : DigestHash Base Digest}
    {blockRefs : Block → Finset Digest} {rateFS : ℝ}
    (inRoots : Finset Digest)
    {Proof Ctx Pads Wire α : Type}
    {P : AlgPot Ctx} {Q : α → AlgPot Ctx}
    {mp : MaskPlan Ctx Pads Wire α}
    (mc : MaskCert P Q mp)
    (ms : MaskSpongePlan Block Out SQ Proof mp)
    (hal : Aligned blockRefs rateFS mc ms)
    (ctxOf : Log Base → Ctx) (padOf : Log Base → Pads)
    (hctx : ∀ ℓ i k y, CleanStepAvoiding BaseH inRoots ℓ i k y → ctxOf (Log.snoc ℓ i k y) = ctxOf ℓ)
    (hpad : ∀ ℓ i k y, CleanStepAvoiding BaseH inRoots ℓ i k y → padOf (Log.snoc ℓ i k y) = padOf ℓ) :
    SpongeAligned blockRefs rateFS
      (mc.wire_sound BaseH inRoots ctxOf padOf hctx hpad)
      (ms.toSpongePlan Base) := by
  induction mc generalizing Proof with
  | ret _ _ => exact SpongeAligned.reindex _ trivial
  | draw _ _ _ _ _ ih =>
      exact SpongeAligned.reindex _
        ⟨hal.1, hal.2.1, fun _ _ => Finset.empty_subset _, Or.inl hal.2.2.1, fun _ c =>
          SpongeAligned.monoIn (by simp)
            (SpongeAligned.bindUnitRight
              (ih c (ms.2.2.2 c) (hal.2.2.2 c) ctxOf padOf hctx hpad)
              (fun _ => trivial))⟩
  | round _ _ _ _ _ _ _ _ ih =>
      exact SpongeAligned.reindex _
        ⟨hal.1, hal.2.1, fun _ _ => Finset.empty_subset _,
         hal.2.2.1.elim Or.inl (fun h2 => Or.inr fun ℓ _ => h2 (ctxOf ℓ) _),
         fun _ c =>
           SpongeAligned.monoIn (by simp)
             (SpongeAligned.bindUnitRight
               (ih c (ms.2.2.2 c) (hal.2.2.2 c) _ _ _ _)
               (fun _ => trivial))⟩
  | reindex _ ih =>
      exact SpongeAligned.bindUnitRight
        (ih ms hal ctxOf _ hctx _)
        (fun _ => trivial)

end MaskSpongePlan

/-- Typeclass synthesizing a flat `Proof` type and `MaskSpongePlan` automatically for `MaskPlan`! -/
class HasMaskSponge {Digest : Type} (Block Out : Type) (SQ : SqueezeSpec Digest Out)
    {Ctx Pads Wire α : Type} (mp : MaskPlan Ctx Pads Wire α) (Proof : outParam Type) : Type 1 where
  plan : MaskSpongePlan Block Out SQ Proof mp

instance (priority := 100) instHasMaskSpongeRet {Digest Block Out Ctx α : Type}
    {SQ : SqueezeSpec Digest Out} (f : Ctx → α) :
    HasMaskSponge Block Out SQ (MaskPlan.ret f) Unit where
  plan := MaskSpongePlan.ret f

instance (priority := 100) instHasMaskSpongeDraw {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {Ctx Chal Pads Wire α PR PK P : Type}
    {d : Draw Chal} {accept : Chal → Bool} {rest : Chal → MaskPlan Ctx Pads Wire α}
    [rc : RoundCodec Block Out SQ Unit d accept PR]
    [hk : ∀ c, HasMaskSponge Block Out SQ (rest c) PK]
    [hc : CompactProd PR PK P] :
    HasMaskSponge Block Out SQ (.draw d accept rest) P where
  plan := (MaskSpongePlan.draw rc.rp (fun c => (hk c).plan)).reindex
    (hc.equiv.trans (Equiv.prodCongr (rc.equiv.trans (Equiv.punitProd rc.rp.Raw)) (Equiv.refl PK)))

instance (priority := 100) instHasMaskSpongeRound {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {Ctx Msg Chal Pads Wire α PR PK P : Type}
    {d : Draw Chal} {accept : Chal → Bool}
    {unmask : Msg → Msg → Msg} {hinj : ∀ pad, Function.Injective (fun ct => unmask ct pad)}
    {rest : Chal → MaskPlan (Ctx × Msg) Pads Wire α}
    [rc : RoundCodec Block Out SQ Msg d accept PR]
    [hk : ∀ c, HasMaskSponge Block Out SQ (rest c) PK]
    [hc : CompactProd PR PK P] :
    HasMaskSponge Block Out SQ (.round d accept unmask hinj rest) P where
  plan := (MaskSpongePlan.round rc.rp (fun c => (hk c).plan)).reindex
    (hc.equiv.trans (Equiv.prodCongr rc.equiv (Equiv.refl PK)))

instance (priority := 100) instHasMaskSpongeReindex {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {Ctx P₁ P₂ W₁ W₂ α Proof : Type}
    {projP : P₂ → P₁} {equivW : W₁ ≃ W₂} {inner : MaskPlan Ctx P₁ W₁ α}
    [hi : HasMaskSponge Block Out SQ inner Proof] :
    HasMaskSponge Block Out SQ (.reindex projP equivW inner) Proof where
  plan := hi.plan

instance (priority := 150) instHasMaskSpongeBind {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {Ctx P₁ W₁ P₂ W₂ α β Proof₁ Proof₂ P : Type}
    {mp₁ : MaskPlan Ctx P₁ W₁ α} {mp₂ : MaskPlan (Ctx × α) P₂ W₂ β}
    [h₁ : HasMaskSponge Block Out SQ mp₁ Proof₁]
    [h₂ : HasMaskSponge Block Out SQ mp₂ Proof₂]
    [hc : CompactProd Proof₁ Proof₂ P] :
    HasMaskSponge Block Out SQ (mp₁.bind mp₂) P where
  plan := (h₁.plan.bind h₂.plan).reindex hc.equiv

instance (priority := 150) instHasMaskSpongeLoop {Digest Block Out : Type}
    {SQ : SqueezeSpec Digest Out} {Ctx S Pad W StepP : Type}
    (n : ℕ) {mpStep : Fin n → MaskPlan (Ctx × S) Pad W S}
    [hstep : ∀ i : Fin n, HasMaskSponge Block Out SQ (mpStep i) StepP] :
    HasMaskSponge Block Out SQ (MaskPlan.loop n mpStep) (Fin n → StepP) where
  plan := MaskSpongePlan.loop n fun i => (hstep i).plan

end Chained

end
end Drift.Core
