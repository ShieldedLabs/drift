import Drift.Core.SoundSpec

/-!
# Additive One-Time-Pad Masking Handler (`Drift.Core.OtpMask`)

Provides an oracle-free, closure-free OTP masking specification `MaskPlan Ctx Pads Wire α`
together with its algebraic potential calculus `MaskCert`:

1. **Oracle-Free `MaskPlan Ctx Pads Wire α`:**
   - `mp.unmasked Base : Ctx → Interact Base α`: the unmasked public-coin protocol;
   - `mp.wire Base : Interact Base Wire`: the closure-free OTP-masked wire protocol returning
     only the first-order `(cts, chals) : Wire` transcript (fed straight into `CompilePads`);
   - `mp.replay : Wire → Ctx → Pads → α`: the pure mathematical unmasking evaluator;
   - Composes via `MaskPlan.bind` (`do`-notation), `MaskPlan.loop` (with flat `Fin n → Pad` and
     `Fin n → W` arrays!), `MaskPlan.comapCtx`, and `MaskPlan.reindex`.
2. **Dual Soundness Lifting (`MaskCert`):**
   From **one** pure algebraic `MaskCert P Q mp` (zero oracle logs, zero Merkle commitments,
   zero pad masks):
   - `mc.toUnmaskedSoundCert H inRoots ctx`: proves `SoundCert` for `mp.unmasked Base ctx`;
   - `mc.wire_sound` & `mc.otpMask_sound`: proves `SoundCert` for `mp.wire Base` at **identical
     per-round error `ε`** for any frozen `(witOf, padOf)` extractors!
-/

namespace Drift.Core

open Finset
open scoped BigOperators Classical

noncomputable section

/-! ## 1. Oracle-Free Masking Plans (`MaskPlan`) -/

/-- Oracle-free OTP masking plan with secret context `Ctx`, pad type `Pads`, first-order wire
transcript `Wire`, and unmasked output `α`. -/
inductive MaskPlan : Type → Type → Type → Type → Type 1 where
  | ret {Ctx α : Type} (f : Ctx → α) :
      MaskPlan Ctx Unit Unit α
  | draw {Ctx Chal Pads Wire α : Type}
      (d : Draw Chal) (accept : Chal → Bool)
      (rest : Chal → MaskPlan Ctx Pads Wire α) :
      MaskPlan Ctx Pads (Chal × Wire) α
  | round {Ctx Msg Chal Pads Wire α : Type}
      (d : Draw Chal) (accept : Chal → Bool)
      (unmask : Msg → Msg → Msg)
      (unmask_inj : ∀ pad : Msg, Function.Injective (fun ct => unmask ct pad))
      (rest : Chal → MaskPlan (Ctx × Msg) Pads Wire α) :
      MaskPlan Ctx (Msg × Pads) (Msg × Chal × Wire) α
  | reindex {Ctx P₁ P₂ W₁ W₂ α : Type}
      (projP : P₂ → P₁) (equivW : W₁ ≃ W₂)
      (inner : MaskPlan Ctx P₁ W₁ α) :
      MaskPlan Ctx P₂ W₂ α

namespace MaskPlan

/-- Render the unmasked protocol `Ctx → Interact Base α`. -/
def unmasked (Base : Oracles) {Ctx Pads Wire α : Type} :
    MaskPlan Ctx Pads Wire α → Ctx → Interact Base α
  | .ret f, ctx => .ret (f ctx)
  | .draw d accept rest, ctx =>
      .round (Msg := Unit) d accept fun _ c => (rest c).unmasked Base ctx
  | .round d accept _ _ rest, ctx =>
      .round d accept fun m c => (rest c).unmasked Base (ctx, m)
  | .reindex _ _ inner, ctx =>
      inner.unmasked Base ctx

/-- Render the closure-free OTP-masked wire protocol `Interact Base Wire`. -/
def wire (Base : Oracles) {Ctx Pads Wire α : Type} :
    MaskPlan Ctx Pads Wire α → Interact Base Wire
  | .ret _ => .ret ()
  | .draw d accept rest =>
      .round (Msg := Unit) d accept fun _ c =>
        (rest c).wire Base >>= fun w => .ret (c, w)
  | .round d accept _ _ rest =>
      .round d accept fun ct c =>
        (rest c).wire Base >>= fun w => .ret (ct, c, w)
  | .reindex _ equivW inner =>
      inner.wire Base >>= fun w => .ret (equivW w)

/-- Pure mathematical unmasking evaluator recovering `α` from `(w, ctx, pads)`. -/
def replay {Ctx Pads Wire α : Type} :
    MaskPlan Ctx Pads Wire α → Wire → Ctx → Pads → α
  | .ret f, _, ctx, _ => f ctx
  | .draw _ _ rest, cw, ctx, pads =>
      (rest cw.1).replay cw.2 ctx pads
  | .round _ _ unmask _ rest, ccw, ctx, pads =>
      (rest ccw.2.1).replay ccw.2.2 (ctx, unmask ccw.1 pads.1) pads.2
  | .reindex projP equivW inner, w₂, ctx, p₂ =>
      inner.replay (equivW.symm w₂) ctx (projP p₂)

/-- Pull back the secret message context along `g : Ctx' → Ctx`. -/
def comapCtx {Ctx Ctx' Pads Wire α : Type} (g : Ctx' → Ctx) :
    MaskPlan Ctx Pads Wire α → MaskPlan Ctx' Pads Wire α
  | .ret f => .ret (fun ctx' => f (g ctx'))
  | .draw d accept rest => .draw d accept (fun c => (rest c).comapCtx g)
  | .round d accept unmask hinj rest =>
      .round d accept unmask hinj (fun c => (rest c).comapCtx (fun cm => (g cm.1, cm.2)))
  | .reindex projP equivW inner =>
      .reindex projP equivW (inner.comapCtx g)

@[simp] theorem unmasked_comapCtx (Base : Oracles) {Ctx Ctx' Pads Wire α : Type}
    (g : Ctx' → Ctx) (mp : MaskPlan Ctx Pads Wire α) (ctx' : Ctx') :
    (mp.comapCtx g).unmasked Base ctx' = mp.unmasked Base (g ctx') := by
  induction mp generalizing Ctx' with
  | ret _ => rfl
  | draw d accept _ ih =>
      simp only [comapCtx, unmasked]
      exact congrArg (Interact.round d accept) (funext fun _ => funext fun c => ih c g ctx')
  | round d accept _ _ _ ih =>
      simp only [comapCtx, unmasked]
      exact congrArg (Interact.round d accept)
        (funext fun m => funext fun c => ih c (fun cm => (g cm.1, cm.2)) (ctx', m))
  | reindex _ _ _ ih => exact ih g ctx'

/-- `comapCtx` leaves `mp.wire Base` **100% unchanged**! -/
@[simp] theorem wire_comapCtx (Base : Oracles) {Ctx Ctx' Pads Wire α : Type}
    (g : Ctx' → Ctx) (mp : MaskPlan Ctx Pads Wire α) :
    (mp.comapCtx g).wire Base = mp.wire Base := by
  induction mp generalizing Ctx' with
  | ret _ => rfl
  | draw d accept _ ih =>
      simp only [comapCtx, wire]
      exact congrArg (Interact.round d accept) (funext fun _ => funext fun c =>
        congrArg (fun x => x >>= _) (ih c g))
  | round d accept _ _ _ ih =>
      simp only [comapCtx, wire]
      exact congrArg (Interact.round d accept) (funext fun _ => funext fun c =>
        congrArg (fun x => x >>= _) (ih c _))
  | reindex _ _ _ ih =>
      simp only [comapCtx, wire, ih g]

/-- `comapCtx` precomposes `mp.replay` with `g`! -/
@[simp] theorem replay_comapCtx {Ctx Ctx' Pads Wire α : Type}
    (g : Ctx' → Ctx) (mp : MaskPlan Ctx Pads Wire α) (w : Wire) (ctx' : Ctx') (pads : Pads) :
    (mp.comapCtx g).replay w ctx' pads = mp.replay w (g ctx') pads := by
  induction mp generalizing Ctx' with
  | ret _ => rfl
  | draw _ _ _ ih => exact ih w.1 g w.2 ctx' pads
  | round _ _ _ _ _ ih =>
      exact ih w.2.1 (fun cm => (g cm.1, cm.2)) w.2.2 (ctx', _) pads.2
  | reindex _ _ _ ih =>
      exact ih g _ ctx' _

/-- Single masked interactive round (`Pads = Msg`, `Wire = Msg × Chal`). -/
@[reducible] def sendDraw (Ctx Msg : Type) {Chal : Type}
    (unmask : Msg → Msg → Msg)
    (unmask_inj : ∀ pad : Msg, Function.Injective (fun ct => unmask ct pad))
    (d : Draw Chal) (accept : Chal → Bool := fun _ => true) :
    MaskPlan Ctx Msg (Msg × Chal) (Msg × Chal) :=
  MaskPlan.reindex (fun pad => (pad, ()))
    { toFun := fun w => (w.1, w.2.1)
      invFun := fun w => (w.1, w.2, ())
      left_inv := fun ⟨_, _, ⟨⟩⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
    (MaskPlan.round d accept unmask unmask_inj fun c => .ret fun cm => (cm.2, c))

/-- Single challenge-only squeeze (`Pads = Unit`, `Wire = Chal`). -/
@[reducible] def ofDraw (Ctx : Type) {Chal : Type}
    (d : Draw Chal) (accept : Chal → Bool := fun _ => true) :
    MaskPlan Ctx Unit Chal Chal :=
  MaskPlan.reindex id
    { toFun := Prod.fst
      invFun := fun c => (c, ())
      left_inv := fun ⟨_, ⟨⟩⟩ => rfl
      right_inv := fun _ => rfl }
    (MaskPlan.draw d accept fun c => .ret fun _ => c)

/-- Sequential composition of `MaskPlan`s (`m >>= f`). -/
def bind {Ctx P₁ W₁ P₂ W₂ α β : Type}
    (mp₁ : MaskPlan Ctx P₁ W₁ α)
    (mp₂ : MaskPlan (Ctx × α) P₂ W₂ β) :
    MaskPlan Ctx (P₁ × P₂) (W₁ × W₂) β :=
  match mp₁ with
  | .ret g =>
      MaskPlan.reindex Prod.snd
        { toFun := fun w₂ => ((), w₂)
          invFun := Prod.snd
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨⟩, _⟩ => rfl }
        (mp₂.comapCtx (fun ctx => (ctx, g ctx)))
  | .draw d accept rest =>
      MaskPlan.reindex id
        { toFun := fun cw => ((cw.1, cw.2.1), cw.2.2)
          invFun := fun cw => (cw.1.1, cw.1.2, cw.2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        (MaskPlan.draw d accept fun c => (rest c).bind mp₂)
  | .round d accept unmask hinj rest =>
      MaskPlan.reindex
        (fun p => (p.1.1, (p.1.2, p.2)))
        { toFun := fun w => ((w.1, w.2.1, w.2.2.1), w.2.2.2)
          invFun := fun w => (w.1.1, w.1.2.1, w.1.2.2, w.2)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
        (MaskPlan.round d accept unmask hinj fun c =>
          (rest c).bind (mp₂.comapCtx (fun cma => (cma.1.1, cma.2))))
  | .reindex projP equivW inner =>
      MaskPlan.reindex
        (fun p => (projP p.1, p.2))
        (equivW.prodCongr (Equiv.refl W₂))
        (inner.bind mp₂)

/-- `mp₁.bind mp₂` renders to monadic bind `mp₁.unmasked Base ctx >>= ...`! -/
theorem unmasked_bind (Base : Oracles) {Ctx P₁ W₁ P₂ W₂ α β : Type}
    (mp₁ : MaskPlan Ctx P₁ W₁ α) (mp₂ : MaskPlan (Ctx × α) P₂ W₂ β) (ctx : Ctx) :
    (mp₁.bind mp₂).unmasked Base ctx =
      (mp₁.unmasked Base ctx >>= fun a => mp₂.unmasked Base (ctx, a)) := by
  induction mp₁ generalizing P₂ W₂ β with
  | ret g =>
      simp [bind, unmasked, unmasked_comapCtx]
  | draw d accept _ ih =>
      simp only [bind, unmasked, Interact.bind_def, Interact.bind]
      exact congrArg (Interact.round d accept) (funext fun _ => funext fun c => ih c mp₂ ctx)
  | round d accept _ _ _ ih =>
      simp only [bind, unmasked, Interact.bind_def, Interact.bind]
      refine congrArg (Interact.round d accept) (funext fun m => funext fun c => ?_)
      rw [ih c (mp₂.comapCtx (fun cma => (cma.1.1, cma.2))) (ctx, m)]
      exact congrArg _ (funext fun a => unmasked_comapCtx Base _ mp₂ ((ctx, m), a))
  | reindex _ _ _ ih =>
      simpa [bind, unmasked] using ih mp₂ ctx

/-- `n`-round `MaskPlan` loop producing flat arrays `Fin n → Pad` and `Fin n → W`! -/
def loop {Ctx S Pad W : Type} :
    (n : ℕ) →
    (Fin n → MaskPlan (Ctx × S) Pad W S) →
    MaskPlan (Ctx × S) (Fin n → Pad) (Fin n → W) S
  | 0, _ =>
      MaskPlan.reindex
        (fun (_ : Fin 0 → Pad) => ())
        { toFun := fun _ => Fin.elim0
          invFun := fun _ => ()
          left_inv := fun ⟨⟩ => rfl
          right_inv := fun f => funext fun i => Fin.elim0 i }
        (MaskPlan.ret (fun cs : Ctx × S => cs.2))
  | n + 1, mpStep =>
      MaskPlan.reindex
        (fun (p : Fin (n + 1) → Pad) => (p 0, fun i : Fin n => p i.succ))
        { toFun := fun w => Fin.cases w.1 w.2
          invFun := fun f => (f 0, fun i : Fin n => f i.succ)
          left_inv := fun ⟨_, _⟩ => by ext <;> simp
          right_inv := fun f => funext fun i => by cases i using Fin.cases <;> rfl }
        ((mpStep 0).bind
          ((loop n (fun i : Fin n => mpStep i.succ)).comapCtx
            (fun cs₁ => (cs₁.1.1, cs₁.2))))

/-- `(MaskPlan.loop n mpStep).unmasked` equals `Interact.loop n`! -/
theorem unmasked_loop (Base : Oracles) {Ctx S Pad W : Type} (n : ℕ)
    (mpStep : Fin n → MaskPlan (Ctx × S) Pad W S) (ctx : Ctx) (s₀ : S) :
    (loop n mpStep).unmasked Base (ctx, s₀) =
      Interact.loop n (fun i s => (mpStep i).unmasked Base (ctx, s)) s₀ := by
  induction n generalizing s₀ with
  | zero => rfl
  | succ n ih =>
      simp only [loop, unmasked, unmasked_bind, Interact.loop]
      refine congrArg _ (funext fun s₁ => ?_)
      rw [unmasked_comapCtx]
      exact ih (fun i => mpStep i.succ) s₁

end MaskPlan

/-! ## 2. Oracle-Free Algebraic Potentials (`AlgPot`) & Certificates (`MaskCert`) -/

/-- Pure oracle-free score `σ ≥ 0` and carried risk `δ ≥ 0` on secret context `Ctx`. -/
structure AlgPot (Ctx : Type) where
  σ : Ctx → ℝ
  δ : Ctx → ℝ := fun _ => 0
  σ_nonneg : ∀ ctx, 0 ≤ σ ctx
  δ_nonneg : ∀ ctx, 0 ≤ δ ctx := by intros; exact le_rfl

namespace AlgPot

def zero (Ctx : Type) : AlgPot Ctx where
  σ := fun _ => 0
  δ := fun _ => 0
  σ_nonneg := fun _ => le_rfl
  δ_nonneg := fun _ => le_rfl

def accept (Ctx : Type) : AlgPot Ctx where
  σ := fun _ => 1
  δ := fun _ => 0
  σ_nonneg := fun _ => zero_le_one
  δ_nonneg := fun _ => le_rfl

def bool {Ctx : Type} (P : Ctx → Prop) : AlgPot Ctx where
  σ ctx := if P ctx then 1 else 0
  δ := fun _ => 0
  σ_nonneg _ := by split_ifs <;> norm_num
  δ_nonneg _ := le_rfl

def comap {Ctx Ctx' : Type} (g : Ctx' → Ctx) (P : AlgPot Ctx) : AlgPot Ctx' where
  σ ctx' := P.σ (g ctx')
  δ ctx' := P.δ (g ctx')
  σ_nonneg ctx' := P.σ_nonneg (g ctx')
  δ_nonneg ctx' := P.δ_nonneg (g ctx')

def toPot (Base : Oracles) {Ctx : Type} (P : AlgPot Ctx) (ctxOf : Log Base → Ctx) : Pot Base where
  σ ℓ := P.σ (ctxOf ℓ)
  δ ℓ := P.δ (ctxOf ℓ)
  σ_nonneg ℓ := P.σ_nonneg (ctxOf ℓ)
  δ_nonneg ℓ := P.δ_nonneg (ctxOf ℓ)

end AlgPot

/-- Pure algebraic soundness certificate over `mp : MaskPlan Ctx Pads Wire α`
(zero oracle logs, zero commitments, zero pad masks!). -/
inductive MaskCert :
    {Ctx Pads Wire α : Type} →
    AlgPot Ctx → (α → AlgPot Ctx) → MaskPlan Ctx Pads Wire α → Type 1 where
  | ret {Ctx α : Type} {P : AlgPot Ctx} {Q : α → AlgPot Ctx} (f : Ctx → α)
      (hle : ∀ ctx, (Q (f ctx)).σ ctx ≤ P.σ ctx ∧ (Q (f ctx)).δ ctx ≤ P.δ ctx) :
      MaskCert P Q (.ret f)
  | draw {Ctx Chal Pads Wire α : Type}
      {d : Draw Chal} {accept : Chal → Bool}
      {rest : Chal → MaskPlan Ctx Pads Wire α}
      {P : AlgPot Ctx} {Q : α → AlgPot Ctx}
      (ε : ℝ) (hε : 0 ≤ ε)
      (PM : Chal → AlgPot Ctx)
      (hdrift : ∀ ctx,
        d.mean (fun c =>
          if accept c then max ((PM c).σ ctx - P.σ ctx) 0 + (PM c).δ ctx else 0) ≤
        ε + P.δ ctx)
      (hcont : ∀ c, MaskCert (PM c) Q (rest c)) :
      MaskCert P Q (.draw d accept rest)
  | round {Ctx Msg Chal Pads Wire α : Type}
      {d : Draw Chal} {accept : Chal → Bool}
      {unmask : Msg → Msg → Msg}
      {unmask_inj : ∀ pad : Msg, Function.Injective (fun ct => unmask ct pad)}
      {rest : Chal → MaskPlan (Ctx × Msg) Pads Wire α}
      {P : AlgPot Ctx} {Q : α → AlgPot Ctx}
      (ε : ℝ) (hε : 0 ≤ ε)
      (PM : Chal → AlgPot (Ctx × Msg))
      (δ_msg : Ctx → Msg → ℝ)
      (hδ_nonneg : ∀ ctx m, 0 ≤ δ_msg ctx m)
      (hδ_sum : ∀ ctx (S : Finset Msg), ∑ m ∈ S, δ_msg ctx m ≤ P.δ ctx)
      (hdrift : ∀ ctx m,
        d.mean (fun c =>
          if accept c then max ((PM c).σ (ctx, m) - P.σ ctx) 0 + (PM c).δ (ctx, m) else 0) ≤
        ε + δ_msg ctx m)
      (hcont : ∀ c, MaskCert (PM c) (fun a => (Q a).comap Prod.fst) (rest c)) :
      MaskCert P Q (.round d accept unmask unmask_inj rest)
  | reindex {Ctx P₁ P₂ W₁ W₂ α : Type}
      {P : AlgPot Ctx} {Q : α → AlgPot Ctx}
      {projP : P₂ → P₁} {equivW : W₁ ≃ W₂} {inner : MaskPlan Ctx P₁ W₁ α}
      (hinner : MaskCert P Q inner) :
      MaskCert P Q (.reindex projP equivW inner)

namespace MaskCert

/-- Pull back a `MaskCert` along `g : Ctx' → Ctx`. -/
def comapCtx {Ctx Ctx' Pads Wire α : Type}
    {P : AlgPot Ctx} {Q : α → AlgPot Ctx} {mp : MaskPlan Ctx Pads Wire α}
    (g : Ctx' → Ctx) :
    MaskCert P Q mp →
    MaskCert (P.comap g) (fun a => (Q a).comap g) (mp.comapCtx g)
  | .ret f hle => .ret (fun ctx' => f (g ctx')) (fun ctx' => hle (g ctx'))
  | .draw ε hε PM hdrift hcont =>
      .draw ε hε (fun c => (PM c).comap g) (fun ctx' => hdrift (g ctx'))
        (fun c => (hcont c).comapCtx g)
  | .round (Msg := Msg) ε hε PM δ_msg hδ_nn hδ_sum hdrift hcont =>
      .round ε hε (fun c => (PM c).comap (fun cm : Ctx' × Msg => (g cm.1, cm.2)))
        (fun ctx' m => δ_msg (g ctx') m)
        (fun ctx' m => hδ_nn (g ctx') m)
        (fun ctx' S => hδ_sum (g ctx') S)
        (fun ctx' m => hdrift (g ctx') m)
        (fun c => (hcont c).comapCtx (fun cm : Ctx' × Msg => (g cm.1, cm.2)))
  | .reindex hinner => .reindex (hinner.comapCtx g)

/-- Strengthen precondition `P' ≤ P` on `MaskCert`. -/
def conseqPre {Ctx Pads Wire α : Type}
    {P P' : AlgPot Ctx} {Q : α → AlgPot Ctx} {mp : MaskPlan Ctx Pads Wire α}
    (hleP : ∀ ctx, P'.σ ctx ≤ P.σ ctx ∧ P'.δ ctx ≤ P.δ ctx)
    (mc : MaskCert P' Q mp) : MaskCert P Q mp :=
  match mc with
  | .ret f hle =>
      .ret f fun ctx =>
        ⟨(hle ctx).1.trans (hleP ctx).1, (hle ctx).2.trans (hleP ctx).2⟩
  | @MaskCert.draw _ _ _ _ _ d _ _ _ _ ε hε PM hdrift hcont =>
      .draw ε hε PM
        (fun ctx => by
          have ⟨hσ, hδ⟩ := hleP ctx
          refine (d.mean_mono fun c _ => ?_).trans ((hdrift ctx).trans (by linarith))
          split_ifs
          · have hmax : max ((PM c).σ ctx - P.σ ctx) 0 ≤ max ((PM c).σ ctx - P'.σ ctx) 0 :=
              max_le_max_right 0 (by linarith)
            linarith
          · exact le_rfl)
        hcont
  | @MaskCert.round _ _ _ _ _ _ d _ _ _ _ _ _ ε hε PM δ_msg hδ_nn hδ_sum hdrift hcont =>
      .round ε hε PM δ_msg hδ_nn
        (fun ctx S => (hδ_sum ctx S).trans (hleP ctx).2)
        (fun ctx m => by
          have ⟨hσ, _⟩ := hleP ctx
          refine (d.mean_mono fun c _ => ?_).trans (hdrift ctx m)
          split_ifs
          · have hmax : max ((PM c).σ (ctx, m) - P.σ ctx) 0 ≤
                max ((PM c).σ (ctx, m) - P'.σ ctx) 0 :=
              max_le_max_right 0 (by linarith)
            linarith
          · exact le_rfl)
        hcont
  | .reindex hinner => .reindex (hinner.conseqPre hleP)

/-- Weaken postcondition `Q' ≤ Q` on `MaskCert`. -/
def conseqPost {Ctx Pads Wire α : Type}
    {P : AlgPot Ctx} {Q Q' : α → AlgPot Ctx} {mp : MaskPlan Ctx Pads Wire α}
    (hleQ : ∀ a ctx, (Q' a).σ ctx ≤ (Q a).σ ctx ∧ (Q' a).δ ctx ≤ (Q a).δ ctx) :
    MaskCert P Q mp → MaskCert P Q' mp
  | .ret f hle =>
      .ret f fun ctx =>
        ⟨(hleQ (f ctx) ctx).1.trans (hle ctx).1, (hleQ (f ctx) ctx).2.trans (hle ctx).2⟩
  | .draw ε hε PM hdrift hcont =>
      .draw ε hε PM hdrift (fun c => (hcont c).conseqPost hleQ)
  | .round ε hε PM δ_msg hδ_nn hδ_sum hdrift hcont =>
      .round ε hε PM δ_msg hδ_nn hδ_sum hdrift
        (fun c => (hcont c).conseqPost (Q := fun a => (Q a).comap Prod.fst)
          (Q' := fun a => (Q' a).comap Prod.fst) (fun a cm => hleQ a cm.1))
  | .reindex hinner => .reindex (hinner.conseqPost hleQ)

/-- Compose `MaskCert` across `mp₁.bind mp₂`! -/
def bind {Ctx P₁ W₁ P₂ W₂ α β : Type}
    {P : AlgPot Ctx} {Q : AlgPot (Ctx × α)} {R : β → AlgPot Ctx}
    {mp₁ : MaskPlan Ctx P₁ W₁ α}
    {mp₂ : MaskPlan (Ctx × α) P₂ W₂ β}
    (mc₁ : MaskCert P (fun a => ⟨fun ctx => Q.σ (ctx, a), fun ctx => Q.δ (ctx, a),
      fun ctx => Q.σ_nonneg (ctx, a), fun ctx => Q.δ_nonneg (ctx, a)⟩) mp₁)
    (mc₂ : MaskCert Q (fun b => (R b).comap Prod.fst) mp₂) :
    MaskCert P R (mp₁.bind mp₂) :=
  match mc₁ with
  | .ret g hle =>
      .reindex (conseqPre hle (comapCtx (fun ctx => (ctx, g ctx)) mc₂))
  | .draw ε hε PM hdrift hcont =>
      .reindex (.draw ε hε PM hdrift fun c => bind (hcont c) mc₂)
  | .round (Msg := Msg) ε hε PM δ_msg hδ_nn hδ_sum hdrift hcont =>
      .reindex (.round ε hε PM δ_msg hδ_nn hδ_sum hdrift fun c =>
        bind (Q := Q.comap (fun cma : (Ctx × Msg) × α => (cma.1.1, cma.2))) (hcont c)
          (comapCtx (fun cma : (Ctx × Msg) × α => (cma.1.1, cma.2)) mc₂))
  | .reindex hinner =>
      .reindex (bind hinner mc₂)

/-- Compositional `MaskCert` for `MaskPlan.loop n mpStep`! -/
def loop {Ctx S Pad W : Type} :
    (n : ℕ) →
    {P : Fin (n + 1) → AlgPot (Ctx × S)} →
    {mpStep : Fin n → MaskPlan (Ctx × S) Pad W S} →
    (∀ i : Fin n,
      MaskCert (P i.castSucc)
        (fun s' => ⟨fun cs => (P i.succ).σ (cs.1, s'), fun cs => (P i.succ).δ (cs.1, s'),
          fun cs => (P i.succ).σ_nonneg (cs.1, s'),
          fun cs => (P i.succ).δ_nonneg (cs.1, s')⟩)
        (mpStep i)) →
    MaskCert (P 0)
      (fun sFinal => ⟨fun cs => (P (Fin.last n)).σ (cs.1, sFinal),
        fun cs => (P (Fin.last n)).δ (cs.1, sFinal),
        fun cs => (P (Fin.last n)).σ_nonneg (cs.1, sFinal),
        fun cs => (P (Fin.last n)).δ_nonneg (cs.1, sFinal)⟩)
      (MaskPlan.loop n mpStep)
  | 0, _, _, _ =>
      .reindex (.ret (fun cs : Ctx × S => cs.2) fun _ => ⟨le_rfl, le_rfl⟩)
  | n + 1, P, mpStep, mcStep =>
      .reindex (bind
        (Q := (P (Fin.succ 0)).comap (fun cs₁ : (Ctx × S) × S => (cs₁.1.1, cs₁.2)))
        (mcStep 0)
        (comapCtx (fun cs₁ : (Ctx × S) × S => (cs₁.1.1, cs₁.2))
          (loop n (P := fun i => P i.succ) (mpStep := fun i => mpStep i.succ)
            (fun i => mcStep i.succ))))

/-- 1-round `MaskCert` constructor for `MaskPlan.sendDraw` (`δ_msg = 0`). -/
def ofSendDraw {Ctx Msg Chal : Type}
    {P : AlgPot Ctx} {Q : Msg × Chal → AlgPot Ctx}
    (unmask : Msg → Msg → Msg)
    (unmask_inj : ∀ pad : Msg, Function.Injective (fun ct => unmask ct pad))
    (d : Draw Chal) (accept : Chal → Bool := fun _ => true)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hdrift : ∀ ctx m,
      d.mean (fun c =>
        if accept c then max ((Q (m, c)).σ ctx - P.σ ctx) 0 + (Q (m, c)).δ ctx else 0) ≤ ε) :
    MaskCert P Q (MaskPlan.sendDraw Ctx Msg unmask unmask_inj d accept) :=
  .reindex (.round ε hε
    (fun c => ⟨fun cm : Ctx × Msg => (Q (cm.2, c)).σ cm.1,
      fun cm : Ctx × Msg => (Q (cm.2, c)).δ cm.1,
      fun cm : Ctx × Msg => (Q (cm.2, c)).σ_nonneg cm.1,
      fun cm : Ctx × Msg => (Q (cm.2, c)).δ_nonneg cm.1⟩)
    (fun _ _ => 0)
    (fun _ _ => le_rfl)
    (fun ctx _ => by simp [P.δ_nonneg ctx])
    (fun ctx m => (hdrift ctx m).trans_eq (add_zero ε).symm)
    (fun c => .ret (fun cm : Ctx × Msg => (cm.2, c)) fun _ => ⟨le_rfl, le_rfl⟩))

/-- 1-round `MaskCert` constructor for `MaskPlan.ofDraw`. -/
def ofDraw {Ctx Chal : Type}
    {P : AlgPot Ctx} {Q : Chal → AlgPot Ctx}
    (d : Draw Chal) (accept : Chal → Bool := fun _ => true)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hdrift : ∀ ctx,
      d.mean (fun c =>
        if accept c then max ((Q c).σ ctx - P.σ ctx) 0 + (Q c).δ ctx else 0) ≤ ε + P.δ ctx) :
    MaskCert P Q (MaskPlan.ofDraw Ctx d accept) :=
  .reindex (.draw ε hε Q hdrift fun c => .ret (fun _ => c) fun _ => ⟨le_rfl, le_rfl⟩)

/-! ## 3. Standalone Unmasked Soundness & Closure-Free OTP-Masked Soundness Lifting -/

/-- **Standalone Unmasked Soundness (`toUnmaskedSoundCert`):**
converts `MaskCert` directly into a `SoundCert` for `mp.unmasked Base ctx`! -/
def toUnmaskedSoundCert {Base : Oracles} {Digest : Type} (H : DigestHash Base Digest)
    {Ctx Pads Wire α : Type}
    {P : AlgPot Ctx} {Q : α → AlgPot Ctx} {mp : MaskPlan Ctx Pads Wire α}
    (inRoots : Finset Digest) (ctx : Ctx) :
    MaskCert P Q mp →
    SoundCert H inRoots (fun _ => inRoots)
      (Pot.pure (P.σ ctx) (P.δ ctx) (P.σ_nonneg ctx) (P.δ_nonneg ctx))
      (fun a => Pot.pure ((Q a).σ ctx) ((Q a).δ ctx) ((Q a).σ_nonneg ctx) ((Q a).δ_nonneg ctx))
      (mp.unmasked Base ctx)
  | .ret f hle =>
      .ret (f ctx) Subset.rfl (Pot.pure_frozen _ _ _ _ _ _) fun _ _ _ => hle ctx
  | .draw ε hε PM hdrift hcont =>
      .round ε hε (fun _ => ∅)
        (fun _ c => Pot.pure ((PM c).σ ctx) ((PM c).δ ctx) ((PM c).σ_nonneg ctx) ((PM c).δ_nonneg ctx))
        (fun _ _ => P.δ ctx)
        (fun _ _ => P.δ_nonneg ctx)
        (fun _ S _ _ => by
          have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
          calc
            ∑ _ ∈ S, P.δ ctx = (S.card : ℝ) * P.δ ctx := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * P.δ ctx := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (P.δ_nonneg ctx)
            _ = P.δ ctx := one_mul _)
        (fun _ _ _ _ _ _ => rfl)
        (Pot.pure_frozen _ _ _ _ _ _)
        (fun _ _ _ _ => hdrift ctx)
        (fun _ c => SoundCert.monoIn (by simp) ((hcont c).toUnmaskedSoundCert H inRoots ctx))
  | .round ε hε PM δ_msg hδ_nn hδ_sum hdrift hcont =>
      .round ε hε (fun _ => ∅)
        (fun m c => Pot.pure ((PM c).σ (ctx, m)) ((PM c).δ (ctx, m))
          ((PM c).σ_nonneg (ctx, m)) ((PM c).δ_nonneg (ctx, m)))
        (fun _ m => δ_msg ctx m)
        (fun _ m => hδ_nn ctx m)
        (fun _ S _ _ => hδ_sum ctx S)
        (fun _ _ _ _ _ _ => rfl)
        (Pot.pure_frozen _ _ _ _ _ _)
        (fun _ m _ _ => hdrift ctx m)
        (fun m c => SoundCert.monoIn (by simp)
          ((hcont c).toUnmaskedSoundCert H inRoots (ctx, m)))
  | .reindex hinner => hinner.toUnmaskedSoundCert H inRoots ctx

/-- **Core Closure-Free OTP-Masking Soundness Theorem (`wire_sound`):**
lifts `mc : MaskCert P Q mp` + frozen extractors `(ctxOf, padOf)` directly to a
`SoundCert` on `mp.wire Base : Interact Base Wire` at **identical per-round error `ε`**! -/
def wire_sound {Base : Oracles} {Digest : Type}
    (H : DigestHash Base Digest) (inRoots : Finset Digest) :
    {Ctx Pads Wire α : Type} →
    {P : AlgPot Ctx} → {Q : α → AlgPot Ctx} →
    {mp : MaskPlan Ctx Pads Wire α} →
    MaskCert P Q mp →
    (ctxOf : Log Base → Ctx) →
    (padOf : Log Base → Pads) →
    (∀ ℓ i k y, CleanStepAvoiding H inRoots ℓ i k y → ctxOf (Log.snoc ℓ i k y) = ctxOf ℓ) →
    (∀ ℓ i k y, CleanStepAvoiding H inRoots ℓ i k y → padOf (Log.snoc ℓ i k y) = padOf ℓ) →
    SoundCert H inRoots (fun _ => inRoots)
      (P.toPot Base ctxOf)
      (fun w => Pot.ofScore
        (fun ℓ => (Q (mp.replay w (ctxOf ℓ) (padOf ℓ))).σ (ctxOf ℓ))
        (fun ℓ => (Q (mp.replay w (ctxOf ℓ) (padOf ℓ))).δ (ctxOf ℓ))
        (fun ℓ => (Q _).σ_nonneg (ctxOf ℓ))
        (fun ℓ => (Q _).δ_nonneg (ctxOf ℓ)))
      (mp.wire Base)
  | _, _, _, _, _, _, _, .ret _ hle, ctxOf, _, hctx, _ =>
      .ret () Subset.rfl
        (fun ℓ i k y hc => by
          dsimp [AlgPot.toPot]; rw [hctx ℓ i k y hc]; exact ⟨rfl, rfl⟩)
        (fun ℓ _ _ => hle (ctxOf ℓ))
  | _, _, _, _, P, _, _, .draw ε hε PM hdrift hcont, ctxOf, padOf, hctx, hpad =>
      .round ε hε (fun _ => ∅)
        (fun _ c => (PM c).toPot Base ctxOf)
        (fun ℓ _ => P.δ (ctxOf ℓ))
        (fun ℓ _ => P.δ_nonneg (ctxOf ℓ))
        (fun ℓ S _ _ => by
          have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
          dsimp [AlgPot.toPot]
          calc
            ∑ _ ∈ S, P.δ (ctxOf ℓ) = (S.card : ℝ) * P.δ (ctxOf ℓ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * P.δ (ctxOf ℓ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (P.δ_nonneg (ctxOf ℓ))
            _ = P.δ (ctxOf ℓ) := one_mul _)
        (fun _ ℓ i x y hc => by
          rw [hctx ℓ i x y (hc.mono Finset.subset_union_left)])
        (fun ℓ i k y hc => by
          dsimp [AlgPot.toPot]; rw [hctx ℓ i k y hc]; exact ⟨rfl, rfl⟩)
        (fun ℓ _ _ _ => hdrift (ctxOf ℓ))
        (fun _ c =>
          SoundCert.monoIn (by simp)
            (SoundCert.bind
              (wire_sound H inRoots (hcont c) ctxOf padOf hctx hpad)
              (fun w' => .ret (c, w') Subset.rfl
                (fun ℓ i k y hc => by
                  dsimp [Pot.ofScore]
                  rw [hctx ℓ i k y hc, hpad ℓ i k y hc]
                  exact ⟨rfl, rfl⟩)
                (fun _ _ _ => ⟨le_rfl, le_rfl⟩))))
  | _, _, _, _, _, _, _,
    .round (unmask := unmask) (unmask_inj := unmask_inj) ε hε PM δ_msg hδ_nn hδ_sum hdrift hcont,
    ctxOf, padOf, hctx, hpad =>
      .round ε hε (fun _ => ∅)
        (fun ct c => (PM c).toPot Base (fun ℓ => (ctxOf ℓ, unmask ct (padOf ℓ).1)))
        (fun ℓ ct => δ_msg (ctxOf ℓ) (unmask ct (padOf ℓ).1))
        (fun ℓ ct => hδ_nn (ctxOf ℓ) (unmask ct (padOf ℓ).1))
        (fun ℓ S _ _ => by
          have himg : ∑ ct ∈ S, δ_msg (ctxOf ℓ) (unmask ct (padOf ℓ).1) =
              ∑ m ∈ S.image (fun ct => unmask ct (padOf ℓ).1), δ_msg (ctxOf ℓ) m := by
            rw [Finset.sum_image fun a _ b _ h => unmask_inj (padOf ℓ).1 h]
          rw [himg]
          exact hδ_sum (ctxOf ℓ) _)
        (fun ct ℓ i x y hc => by
          have hc' := hc.mono Finset.subset_union_left
          rw [hctx ℓ i x y hc', hpad ℓ i x y hc'])
        (fun ℓ i k y hc => by
          dsimp [AlgPot.toPot]; rw [hctx ℓ i k y hc]; exact ⟨rfl, rfl⟩)
        (fun ℓ ct _ _ => hdrift (ctxOf ℓ) (unmask ct (padOf ℓ).1))
        (fun ct c =>
          SoundCert.monoIn (by simp)
            (SoundCert.bind
              (wire_sound H inRoots (hcont c)
                (fun ℓ => (ctxOf ℓ, unmask ct (padOf ℓ).1))
                (fun ℓ => (padOf ℓ).2)
                (fun ℓ i k y hc => by rw [hctx ℓ i k y hc, hpad ℓ i k y hc])
                (fun ℓ i k y hc => by rw [hpad ℓ i k y hc]))
              (fun w' => .ret (ct, c, w') Subset.rfl
                (fun ℓ i k y hc => by
                  dsimp [Pot.ofScore, AlgPot.comap]
                  rw [hctx ℓ i k y hc, hpad ℓ i k y hc]
                  exact ⟨rfl, rfl⟩)
                (fun _ _ _ => ⟨le_rfl, le_rfl⟩))))
  | _, _, _, _, _, _, _,
    .reindex (projP := projP) (equivW := equivW) hinner,
    ctxOf, padOf, hctx, hpad =>
      SoundCert.bind
        (wire_sound H inRoots hinner ctxOf (fun ℓ => projP (padOf ℓ))
          hctx (fun ℓ i k y hc => congrArg projP (hpad ℓ i k y hc)))
        (fun w₁ => .ret (equivW w₁) Subset.rfl
          (fun ℓ i k y hc => by
            dsimp [Pot.ofScore]
            rw [hctx ℓ i k y hc, hpad ℓ i k y hc]
            exact ⟨rfl, rfl⟩)
          (fun _ _ _ => by
            dsimp [Pot.ofScore, MaskPlan.replay]
            rw [Equiv.symm_apply_apply]
            exact ⟨le_rfl, le_rfl⟩))

/-- **Top-Level `otpMask_sound`:**
for an unmasked `mp : MaskPlan Unit Pads Wire α` and witness-indexed
`mc : MaskCert P Q (mp.comapCtx (fun _ : Wit => ()))`, proves `SoundCert` directly on
`mp.wire Base : Interact Base Wire` (with zero closures!) for any frozen `(witOf, padOf)`! -/
def otpMask_sound {Base : Oracles} {Digest Wit Pads Wire α : Type}
    (H : DigestHash Base Digest) (inRoots : Finset Digest)
    {P : AlgPot Wit} {Q : α → AlgPot Wit}
    (mp : MaskPlan Unit Pads Wire α)
    (mc : MaskCert P Q (mp.comapCtx (fun _ : Wit => ())))
    (witOf : Log Base → Wit)
    (padOf : Log Base → Pads)
    (hwit : ∀ ℓ i k y, CleanStepAvoiding H inRoots ℓ i k y → witOf (Log.snoc ℓ i k y) = witOf ℓ)
    (hpad : ∀ ℓ i k y, CleanStepAvoiding H inRoots ℓ i k y → padOf (Log.snoc ℓ i k y) = padOf ℓ) :
    SoundCert H inRoots (fun _ => inRoots)
      (P.toPot Base witOf)
      (fun w => Pot.ofScore
        (fun ℓ => (Q (mp.replay w () (padOf ℓ))).σ (witOf ℓ))
        (fun ℓ => (Q (mp.replay w () (padOf ℓ))).δ (witOf ℓ))
        (fun ℓ => (Q _).σ_nonneg (witOf ℓ))
        (fun ℓ => (Q _).δ_nonneg (witOf ℓ)))
      (mp.wire Base) := by
  have hcert := mc.wire_sound H inRoots witOf padOf hwit hpad
  rw [MaskPlan.wire_comapCtx] at hcert
  exact SoundCert.conseqPost (fun _ => Subset.rfl)
    (fun w ℓ _ _ => by
      dsimp [Pot.ofScore]
      rw [MaskPlan.replay_comapCtx]
      exact ⟨le_rfl, le_rfl⟩)
    hcert

end MaskCert
end
end Drift.Core
