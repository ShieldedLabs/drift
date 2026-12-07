import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.PUnit
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Split-Exact Compositional Linear ZK Calculus (`Drift.LinearZK.MaskStep`)

Provides the `Drift.LinearZK` counterpart to `SoundCert.bind` / `SoundCert.dloop`: a
round-by-round and stage-by-stage linear surjection & kernel non-vanishing calculus that
eliminates monolithic global transcript flattens and manual multi-stage right-inverse inductions.

1. **`MaskStep F R_in Obs R_out`:**
   Packages a round/stage observation map `localMap : R_in →ₗ[F] Obs`, successor state fold
   `nextMap : R_in →ₗ[F] R_out`, and joint right inverse `rightInv : Obs × R_out → R_in`.
2. **Upper-Triangular Block Constructor (`MaskStep.ofSplit`):**
   Given a backward-marked round decomposition (`fold : R_in →ₗ R_out`, `lift : R_out →ₗ R_in`
   with `fold ∘ lift = id`, `zeroChild : ΔR →ₗ R_in` with `fold ∘ zeroChild = 0`, and local
   right inverse `s_local : Obs → ΔR` to `localMap ∘ zeroChild`), automatically cancels the
   cross-term `localMap (lift r_out)` via `lift r_out + zeroChild (s_local (obs - localMap (lift r_out)))`!
3. **Composition & Dependent Loops (`comp`, `loop`, `dloop`, `close`):**
   Composes `MaskStep`s sequentially (`comp`), across `n`-round fixed loops (`loop` with flat
   `Fin n → Obs`), across dependently-indexed domain-halving loops (`dloop` with automatic
   `AddCommGroup`, `Module F`, `Fintype` on `DloopObs Obs n`), and closes at a terminal isomorphism
   (`close`) to yield `(L_tr, s_tr, ∀ y, L_tr (s_tr y) = y)` ready for `ChainedMultiStageProto.IsZK`
   and `TriangularMultiStageProto.IsZK`!
4. **Forward & Backward Kernel Non-Vanishing Propagation (`ofSplit_nonvanishing`, `nonvanishing_pullback`):**
   - *Forward (`ofSplit_nonvanishing`, `comp_nonvanishing_left`):* any `δv ∈ ker (localMap ∘ zeroChild)` with
     `E (zeroChild δv) ≠ 0` has `nextMap (zeroChild δv) = 0`, so `zeroChild δv` automatically
     lies in `ker` of **every** downstream `comp` / `dloop` / `close` suffix!
   - *Backward (`nonvanishing_pullback`, `comp_nonvanishing_right`):* any `v_out ∈ ker L_rest` with
     `E_out v_out ≠ 0` lifts backward via `ms.rightInv (0, v_out)` into `ker` of the prefixed
     transcript map while preserving `(E_out.comp ms.nextMap) v = E_out v_out ≠ 0`!
-/

namespace Drift.LinearZK

open scoped Classical

noncomputable section

/-- Direct product of two `F`-linear maps `A →ₗ[F] B` and `A →ₗ[F] C` (`(f.prodLM g) r = (f r, g r)` by `rfl`). -/
def LinearMap.prodLM {F A B C : Type} [Semiring F]
    [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C]
    (f : A →ₗ[F] B) (g : A →ₗ[F] C) : A →ₗ[F] B × C where
  toFun a := (f a, g a)
  map_add' x y := Prod.ext (map_add f x y) (map_add g x y)
  map_smul' c x := Prod.ext (map_smul f c x) (map_smul g c x)

/-! ## 1. Core `MaskStep` Certificate & Upper-Triangular `ofSplit` Constructor -/

/-- Composable linear-algebraic ZK reduction step from incoming mask space `R_in` to local
observations `Obs` and successor mask space `R_out`, equipped with an explicit right inverse. -/
structure MaskStep (F : Type) [Semiring F] (R_in Obs R_out : Type)
    [AddCommGroup R_in] [Module F R_in]
    [AddCommGroup Obs] [Module F Obs]
    [AddCommGroup R_out] [Module F R_out] where
  localMap  : R_in →ₗ[F] Obs
  nextMap   : R_in →ₗ[F] R_out
  rightInv  : Obs × R_out → R_in
  local_inv : ∀ y : Obs × R_out, localMap (rightInv y) = y.1
  next_inv  : ∀ y : Obs × R_out, nextMap (rightInv y) = y.2

namespace MaskStep

section Basic

variable {F : Type} [Semiring F]
  {R_in Obs R_out : Type}
  [AddCommGroup R_in] [Module F R_in]
  [AddCommGroup Obs] [Module F Obs]
  [AddCommGroup R_out] [Module F R_out]

/-- Combined linear map `r ↦ (localMap r, nextMap r)`. -/
def jointMap (ms : MaskStep F R_in Obs R_out) : R_in →ₗ[F] Obs × R_out :=
  LinearMap.prodLM ms.localMap ms.nextMap

@[simp] theorem jointMap_apply (ms : MaskStep F R_in Obs R_out) (r : R_in) :
    ms.jointMap r = (ms.localMap r, ms.nextMap r) := rfl

@[simp] theorem jointMap_rightInv (ms : MaskStep F R_in Obs R_out) (y : Obs × R_out) :
    ms.jointMap (ms.rightInv y) = y :=
  Prod.ext (ms.local_inv y) (ms.next_inv y)

/-- Identity `0`-observation `MaskStep` (`Obs = PUnit`, `R_out = R_in`). -/
def refl (F : Type) [Semiring F] (R : Type) [AddCommGroup R] [Module F R] :
    MaskStep F R PUnit R where
  localMap := 0
  nextMap := LinearMap.id
  rightInv y := y.2
  local_inv _ := rfl
  next_inv _ := rfl

/-- Reindex `Obs` along an `F`-linear equivalence `e : Obs ≃ₗ[F] Obs'`. -/
def mapObs {Obs' : Type} [AddCommGroup Obs'] [Module F Obs']
    (ms : MaskStep F R_in Obs R_out) (e : Obs ≃ₗ[F] Obs') :
    MaskStep F R_in Obs' R_out where
  localMap := e.toLinearMap.comp ms.localMap
  nextMap := ms.nextMap
  rightInv y := ms.rightInv (e.symm y.1, y.2)
  local_inv y := by
    change e (ms.localMap (ms.rightInv (e.symm y.1, y.2))) = y.1
    rw [ms.local_inv]
    exact e.apply_symm_apply y.1
  next_inv y := ms.next_inv (e.symm y.1, y.2)

/-- **Upper-Triangular Split-Exact Round Constructor (`MaskStep.ofSplit`):**
builds a `MaskStep` from any backward-marked block decomposition `(fold, lift, zeroChild, localMap)`
even when `localMap ∘ lift ≠ 0` (automatically cancelling the lifted successor contribution!). -/
def ofSplit {ΔR : Type} [AddCommGroup ΔR] [Module F ΔR]
    (fold : R_in →ₗ[F] R_out)
    (lift : R_out →ₗ[F] R_in)
    (zeroChild : ΔR →ₗ[F] R_in)
    (localMap : R_in →ₗ[F] Obs)
    (s_local : Obs → ΔR)
    (h_fold_lift : ∀ r_out, fold (lift r_out) = r_out)
    (h_fold_zero : ∀ δr, fold (zeroChild δr) = 0)
    (h_local_inv : ∀ obs, localMap (zeroChild (s_local obs)) = obs) :
    MaskStep F R_in Obs R_out where
  localMap := localMap
  nextMap := fold
  rightInv y := lift y.2 + zeroChild (s_local (y.1 - localMap (lift y.2)))
  local_inv y := by
    rw [map_add, h_local_inv, add_sub_cancel]
  next_inv y := by
    rw [map_add, h_fold_lift, h_fold_zero, add_zero]

/-! ## 2. Sequential Composition, Terminal Closure, `loop`, & Dependently-Typed `dloop` -/

/-- Sequential composition of `ms₁ : R₀ ──▶ (Obs₁, R₁)` and `ms₂ : R₁ ──▶ (Obs₂, R₂)`. -/
def comp {R₀ Obs₁ R₁ Obs₂ R₂ : Type}
    [AddCommGroup R₀] [Module F R₀]
    [AddCommGroup Obs₁] [Module F Obs₁]
    [AddCommGroup R₁] [Module F R₁]
    [AddCommGroup Obs₂] [Module F Obs₂]
    [AddCommGroup R₂] [Module F R₂]
    (ms₁ : MaskStep F R₀ Obs₁ R₁) (ms₂ : MaskStep F R₁ Obs₂ R₂) :
    MaskStep F R₀ (Obs₁ × Obs₂) R₂ where
  localMap := LinearMap.prodLM ms₁.localMap (ms₂.localMap.comp ms₁.nextMap)
  nextMap := ms₂.nextMap.comp ms₁.nextMap
  rightInv y := ms₁.rightInv (y.1.1, ms₂.rightInv (y.1.2, y.2))
  local_inv y := by
    change (ms₁.localMap _, ms₂.localMap (ms₁.nextMap _)) = y.1
    rw [ms₁.local_inv, ms₁.next_inv, ms₂.local_inv]
  next_inv y := by
    change ms₂.nextMap (ms₁.nextMap _) = y.2
    rw [ms₁.next_inv, ms₂.next_inv]

/-- Close a `MaskStep F R_in Obs R_out` with a terminal linear surjection `endMap : R_out →ₗ[F] Obs_end`
(e.g. omitted-`h_end[0..1]` terminal transcript map), yielding a complete global linear surjection
`R_in →ₗ[F] Obs × Obs_end` with right inverse `Obs × Obs_end → R_in`! -/
def close {Obs_end : Type} [AddCommGroup Obs_end] [Module F Obs_end]
    (ms : MaskStep F R_in Obs R_out)
    (endMap : R_out →ₗ[F] Obs_end)
    (s_end : Obs_end → R_out)
    (h_end : ∀ o, endMap (s_end o) = o) :
    MaskStep F R_in (Obs × Obs_end) PUnit :=
  ms.comp
    { localMap := endMap
      nextMap := 0
      rightInv := fun y => s_end y.1
      local_inv := fun y => h_end y.1
      next_inv := fun _ => rfl }

theorem close_right_inv {Obs_end : Type} [AddCommGroup Obs_end] [Module F Obs_end]
    (ms : MaskStep F R_in Obs R_out)
    (endMap : R_out →ₗ[F] Obs_end)
    (s_end : Obs_end → R_out)
    (h_end : ∀ o, endMap (s_end o) = o)
    (y : Obs × Obs_end) :
    (ms.close endMap s_end h_end).localMap ((ms.close endMap s_end h_end).rightInv (y, ())) = y :=
  (ms.close endMap s_end h_end).local_inv (y, ())

end Basic

/-! ### Dependently-Indexed `DloopObs` & `MaskStep.dloop` -/

/-- Accumulated transcript observation space across an `n`-step dependent `dloop`. -/
def DloopObs (Obs : ℕ → Type) : ℕ → Type
  | 0 => PUnit
  | k + 1 => Obs k × DloopObs Obs k

instance instAddCommGroupDloopObs {Obs : ℕ → Type} [hO : ∀ k, AddCommGroup (Obs k)] :
    (n : ℕ) → AddCommGroup (DloopObs Obs n)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | k + 1 =>
      @Prod.instAddCommGroup (Obs k) (DloopObs Obs k)
        (hO k) (instAddCommGroupDloopObs k)

instance instModuleDloopObs {F : Type} [Semiring F] {Obs : ℕ → Type}
    [hO : ∀ k, AddCommGroup (Obs k)] [hM : ∀ k, Module F (Obs k)] :
    (n : ℕ) → Module F (DloopObs Obs n)
  | 0 => inferInstanceAs (Module F PUnit)
  | k + 1 =>
      @Prod.instModule F (Obs k) (DloopObs Obs k) _
        (hO k).toAddCommMonoid
        (instAddCommGroupDloopObs (Obs := Obs) k).toAddCommMonoid
        (hM k) (instModuleDloopObs k)

instance instFintypeDloopObs {Obs : ℕ → Type} [hF : ∀ k, Fintype (Obs k)] :
    (n : ℕ) → Fintype (DloopObs Obs n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k + 1 =>
      @instFintypeProd (Obs k) (DloopObs Obs k) (hF k) (instFintypeDloopObs (Obs := Obs) k)

instance instNonemptyDloopObs {Obs : ℕ → Type} [hN : ∀ k, Nonempty (Obs k)] :
    (n : ℕ) → Nonempty (DloopObs Obs n)
  | 0 => ⟨()⟩
  | k + 1 =>
      ⟨(@Classical.arbitrary (Obs k) (hN k),
        @Classical.arbitrary (DloopObs Obs k) (instNonemptyDloopObs (Obs := Obs) k))⟩

/-- Compositional `n`-step dependent loop `R n ──▶ (DloopObs Obs n, R 0)`! -/
def dloop {F : Type} [Semiring F]
    {R : ℕ → Type} {Obs : ℕ → Type}
    [∀ k, AddCommGroup (R k)] [∀ k, Module F (R k)]
    [∀ k, AddCommGroup (Obs k)] [∀ k, Module F (Obs k)]
    (step : ∀ k, MaskStep F (R (k + 1)) (Obs k) (R k)) :
    (n : ℕ) → MaskStep F (R n) (DloopObs Obs n) (R 0)
  | 0 => refl F (R 0)
  | k + 1 => (step k).comp (dloop step k)

/-- Fixed-observation `n`-round `MaskStep.loop` producing flat `Fin n → Obs` observations! -/
def loop {F : Type} [Semiring F] {Obs : Type}
    [AddCommGroup Obs] [Module F Obs] :
    (n : ℕ) → {R : Fin (n + 1) → Type} →
    [∀ i, AddCommGroup (R i)] → [∀ i, Module F (R i)] →
    (∀ i : Fin n, MaskStep F (R i.castSucc) Obs (R i.succ)) →
    MaskStep F (R 0) (Fin n → Obs) (R (Fin.last n))
  | 0, R, _, _, _ =>
      (refl F (R 0)).mapObs
        { toFun := fun _ => Fin.elim0
          invFun := fun _ => ()
          map_add' := fun _ _ => funext fun i => Fin.elim0 i
          map_smul' := fun _ _ => funext fun i => Fin.elim0 i
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => Fin.elim0 i }
  | k + 1, R, _, _, step =>
      ((step 0).comp (loop k (R := fun i => R i.succ) (fun i => step i.succ))).mapObs
        { toFun := fun p => Fin.cases p.1 p.2
          invFun := fun f => (f 0, fun i : Fin k => f i.succ)
          map_add' := fun _ _ => funext fun i => by cases i using Fin.cases <;> rfl
          map_smul' := fun _ _ => funext fun i => by cases i using Fin.cases <;> rfl
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun f => funext fun i => by cases i using Fin.cases <;> rfl }

/-! ## 3. Forward & Backward Kernel Non-Vanishing Propagation (`stage0` & `unopened` Hiding) -/

section NonVanishing

variable {F : Type} [Semiring F]

/-- **Forward Kernel Propagation (`ker_comp_of_ker_joint`):**
any vector `v ∈ ker ms₁.jointMap` (`ms₁.localMap v = 0 ∧ ms₁.nextMap v = 0`) automatically lies in
`ker (ms₁.comp ms₂).jointMap` for **any** downstream continuation `ms₂`! -/
theorem ker_comp_of_ker_joint
    {R₀ Obs₁ R₁ Obs₂ R₂ : Type}
    [AddCommGroup R₀] [Module F R₀]
    [AddCommGroup Obs₁] [Module F Obs₁]
    [AddCommGroup R₁] [Module F R₁]
    [AddCommGroup Obs₂] [Module F Obs₂]
    [AddCommGroup R₂] [Module F R₂]
    (ms₁ : MaskStep F R₀ Obs₁ R₁) (ms₂ : MaskStep F R₁ Obs₂ R₂)
    {v : R₀} (hloc : ms₁.localMap v = 0) (hnext : ms₁.nextMap v = 0) :
    (ms₁.comp ms₂).localMap v = 0 ∧ (ms₁.comp ms₂).nextMap v = 0 := by
  refine ⟨Prod.ext hloc ?_, ?_⟩
  · change ms₂.localMap (ms₁.nextMap v) = 0
    rw [hnext, map_zero]
  · change ms₂.nextMap (ms₁.nextMap v) = 0
    rw [hnext, map_zero]

/-- **Local Stage-End Leaf Non-Vanishing (`ofSplit_nonvanishing`):**
at an `ofSplit` round, any local perturbation `δv : ΔR` with `localMap (zeroChild δv) = 0` and
`E (zeroChild δv) ≠ 0` gives `v := zeroChild δv` vanishing on **both** `ms.localMap` and `ms.nextMap`
(and hence on every downstream round and terminal transcript!). -/
theorem ofSplit_nonvanishing
    {R_in ΔR Obs R_out Payload : Type}
    [AddCommGroup R_in] [Module F R_in]
    [AddCommGroup ΔR] [Module F ΔR]
    [AddCommGroup Obs] [Module F Obs]
    [AddCommGroup R_out] [Module F R_out]
    [AddCommGroup Payload] [Module F Payload]
    (fold : R_in →ₗ[F] R_out) (lift : R_out →ₗ[F] R_in) (zeroChild : ΔR →ₗ[F] R_in)
    (localMap : R_in →ₗ[F] Obs) (s_local : Obs → ΔR)
    (h_fold_lift : ∀ r_out, fold (lift r_out) = r_out)
    (h_fold_zero : ∀ δr, fold (zeroChild δr) = 0)
    (h_local_inv : ∀ obs, localMap (zeroChild (s_local obs)) = obs)
    (E : R_in →ₗ[F] Payload)
    {δv : ΔR} (hker : localMap (zeroChild δv) = 0) (hne : E (zeroChild δv) ≠ 0) :
    let ms := ofSplit fold lift zeroChild localMap s_local h_fold_lift h_fold_zero h_local_inv
    ∃ v : R_in, ms.localMap v = 0 ∧ ms.nextMap v = 0 ∧ E v ≠ 0 :=
  ⟨zeroChild δv, hker, h_fold_zero δv, hne⟩

/-- **Backward Kernel Lifting (`nonvanishing_pullback`):**
given any `v_out` in the kernel of a downstream transcript map `L_rest : R_out →ₗ[F] Tr_rest`
on which `E_out v_out ≠ 0`, `v := ms.rightInv (0, v_out)` lies in the kernel of
`LinearMap.prodLM ms.localMap (L_rest.comp ms.nextMap)` and satisfies `(E_out.comp ms.nextMap) v ≠ 0`! -/
theorem nonvanishing_pullback
    {R_in Obs R_out Tr_rest Payload : Type}
    [AddCommGroup R_in] [Module F R_in]
    [AddCommGroup Obs] [Module F Obs]
    [AddCommGroup R_out] [Module F R_out]
    [AddCommGroup Tr_rest] [Module F Tr_rest]
    [AddCommGroup Payload] [Module F Payload]
    (ms : MaskStep F R_in Obs R_out)
    (L_rest : R_out →ₗ[F] Tr_rest)
    (E_out : R_out →ₗ[F] Payload)
    {v_out : R_out} (hker : v_out ∈ LinearMap.ker L_rest) (hne : E_out v_out ≠ 0) :
    ∃ v ∈ LinearMap.ker (LinearMap.prodLM ms.localMap (L_rest.comp ms.nextMap)),
      (E_out.comp ms.nextMap) v ≠ 0 := by
  refine ⟨ms.rightInv (0, v_out), ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    refine Prod.ext (ms.local_inv (0, v_out)) ?_
    change L_rest (ms.nextMap (ms.rightInv (0, v_out))) = 0
    rw [ms.next_inv (0, v_out)]
    exact LinearMap.mem_ker.mp hker
  · change E_out (ms.nextMap (ms.rightInv (0, v_out))) ≠ 0
    rw [ms.next_inv (0, v_out)]
    exact hne

/-- Lift a non-vanishing kernel witness from `ms₂.localMap` across `ms₁.comp ms₂`! -/
theorem comp_nonvanishing_right
    {R₀ Obs₁ R₁ Obs₂ R₂ Payload : Type}
    [AddCommGroup R₀] [Module F R₀]
    [AddCommGroup Obs₁] [Module F Obs₁]
    [AddCommGroup R₁] [Module F R₁]
    [AddCommGroup Obs₂] [Module F Obs₂]
    [AddCommGroup R₂] [Module F R₂]
    [AddCommGroup Payload] [Module F Payload]
    (ms₁ : MaskStep F R₀ Obs₁ R₁) (ms₂ : MaskStep F R₁ Obs₂ R₂)
    (E₁ : R₁ →ₗ[F] Payload)
    (hex : ∃ v₁ ∈ LinearMap.ker ms₂.localMap, E₁ v₁ ≠ 0) :
    ∃ v₀ ∈ LinearMap.ker (ms₁.comp ms₂).localMap, (E₁.comp ms₁.nextMap) v₀ ≠ 0 := by
  rcases hex with ⟨v₁, hker, hne⟩
  exact nonvanishing_pullback ms₁ ms₂.localMap E₁ hker hne

/-- Propagate a stage-0/prefix non-vanishing witness `(ms₁.localMap v₀ = 0 ∧ ms₁.nextMap v₀ = 0)`
forward into `ker (ms₁.comp ms₂).localMap`! -/
theorem comp_nonvanishing_left
    {R₀ Obs₁ R₁ Obs₂ R₂ Payload : Type}
    [AddCommGroup R₀] [Module F R₀]
    [AddCommGroup Obs₁] [Module F Obs₁]
    [AddCommGroup R₁] [Module F R₁]
    [AddCommGroup Obs₂] [Module F Obs₂]
    [AddCommGroup R₂] [Module F R₂]
    [AddCommGroup Payload] [Module F Payload]
    (ms₁ : MaskStep F R₀ Obs₁ R₁) (ms₂ : MaskStep F R₁ Obs₂ R₂)
    (E₀ : R₀ →ₗ[F] Payload)
    {v₀ : R₀} (hloc : ms₁.localMap v₀ = 0) (hnext : ms₁.nextMap v₀ = 0) (hne : E₀ v₀ ≠ 0) :
    ∃ v ∈ LinearMap.ker (ms₁.comp ms₂).localMap, E₀ v ≠ 0 := by
  refine ⟨v₀, ?_, hne⟩
  rw [LinearMap.mem_ker]
  exact (ker_comp_of_ker_joint ms₁ ms₂ hloc hnext).1

end NonVanishing

end MaskStep
end
end Drift.LinearZK
