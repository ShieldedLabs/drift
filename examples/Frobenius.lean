module

public import examples.R1CS
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
/-! Seven rounds from a bit functional to a packed word functional.
Each message names the upper half of a twisted sum before the challenge.
The input functional can have unrelated coefficients at every bit. -/
noncomputable section
namespace DriftLab.Frobenius
open Binary R1CS
open scoped Classical

variable {H F : Type} [Field F] [Fintype F] [CharP F 2] {N k : ℕ}

abbrev phi (j : ℕ) : F ≃+* F := iterateFrobeniusEquiv F 2 j

def trace (x : F) := ∑ r : Fin 128, phi r.val x

structure Basis (F : Type) [Field F] [Fintype F] [CharP F 2] where
  size : Fintype.card F = 2^128
  basis : Fin 128 → F
  dual : Fin 128 → F
  pairing : ∀ i j, trace (dual i * basis j) = if i = j then 1 else 0

abbrev Words (F : Type) (N : ℕ) := Fin N → F

variable (B : Basis F) (fixed : H → Bits (N*128)) (keep : H → Bits (N*128) → Prop)

def pack (w : Bits (N*128)) : Words F N :=
  fun u => ∑ j, B.basis j * bit (w (finProdFinEquiv (u,j)))

def unpack (W : Words F N) : Bits (N*128) := fun i =>
  let (u,j) := finProdFinEquiv.symm i
  decide (trace (B.dual j * W u) = 1)

def input (d : Functional H F (N*128)) (w : Bits (N*128)) :=
  (w = fixed d.handle ∧ keep d.handle w) ∧ ∑ i, d.coeff i * bit (w i) = d.value

def bound (h : H) (W : Words F N) :=
  W = pack B (fixed h) ∧ keep h (unpack B W)

def output (d : Functional H F N) (W : Words F N) :=
  bound B fixed keep d.handle W ∧ ∑ u, d.coeff u * W u = d.value

/-- Definitional doubling lets the type itself track the active slots. -/
def width : ℕ → ℕ
  | 0 => 1
  | j+1 => width j + width j

structure State (H F : Type) (N k : ℕ) where
  handle : H
  q : Fin (width k) → Fin N → F
  c : Fin (width k) → F

def start (d : Functional H F (N*128)) : State H F N 7 where
  handle := d.handle
  q r u := ∑ j, B.dual j * (phi r.val).symm (d.coeff (finProdFinEquiv (u,j)))
  c r := if r.val = 0 then d.value else 0

def slot (x : State H F N k) (W : Words F N) (j : Fin (width k)) :=
  (∑ u, x.q j u * W u) + x.c j

def twisted (x : State H F N k) (W : Words F N) :=
  ∑ j, phi j.val (slot x W j)

def holds (x : State H F N k) (W : Words F N) :=
  bound B fixed keep x.handle W ∧ twisted x W = 0

def upper (x : State H F N (k+1)) (W : Words F N) :=
  ∑ j : Fin (width k), phi j.val (slot x W (Fin.natAdd (width k) j))

/-- At width two, both corrections contribute to the same slot. -/
def advance (x : State H F N (k+1)) (m r : F) : State H F N k where
  handle := x.handle
  q j u := x.q (j.castAdd (width k)) u + (phi j.val).symm r * x.q (Fin.natAdd (width k) j) u
  c j := x.c (j.castAdd (width k)) + (phi j.val).symm r * x.c (Fin.natAdd (width k) j)
    + (if j.val = 0 then r*m else 0) + (if j.val+1 = width k then m^2 else 0)

def result (x : State H F N 0) : Functional H F N := ⟨x.handle,x.q (0 : Fin 1),x.c (0 : Fin 1)⟩

structure Request (H F : Type) (N : ℕ) where
  level : ℕ
  state : State H F N (level+1)
  message : F

/-- An injectively tagged family of uniform field challenges in a shared log. -/
structure Oracle (H F : Type) (N : ℕ) {Q : Type} (O : Q → Type) where
  key : Request H F N ↪ Q
  draw : ∀ a, O (key a) ≃ F

variable {Q : Type} {O : Q → Type} (oracle : Oracle H F N O)

abbrev boundary (O : Q → Type) (k : ℕ) : Boundary O :=
  .input (holds (k := k) B fixed keep) (Words F N)

def enter : Reduction (O := O) (.input (input (F := F) fixed keep) (Bits (N*128)))
    (boundary B fixed keep O 7) Unit where
  reduce d _ := .done (start B d)
  prove _ w := .done ((),pack B w)
  extract _ _ _ W := some (unpack B W)

def round (k : ℕ) : Reduction (boundary B fixed keep O (k+1))
    (boundary B fixed keep O k) F where
  reduce x m := let a := Request.mk k x m
                .query (oracle.key a) fun r => .done (advance x m (oracle.draw a r))
  prove x W := .done (upper x W,W)
  extract _ _ _ := some

def rounds : (k : ℕ) → Reduction (boundary B fixed keep O k)
    (boundary B fixed keep O 0) (Messages F k)
  | 0 => .id _
  | k+1 => (round B fixed keep oracle k).compose (rounds k)

def protocol : Reduction (O := O) (.input (input (F := F) fixed keep) (Bits (N*128)))
    (.input (output B fixed keep) (Words F N)) (Messages F 7) :=
  ((enter B fixed keep).compose (rounds B fixed keep oracle 7)).repack
    (Equiv.uniqueProd _ _) result

def rate (k : ℕ) : Q → ℝ :=
  Function.extend oracle.key (fun a => if a.level < k then 1 / Fintype.card F else 0) (fun _ => 0)

def Security : Prop :=
  ∀ (H F : Type) [Field F] [Fintype F] [CharP F 2] (N : ℕ)
    (B : Basis F) (fixed : H → Bits (N*128)) (keep : H → Bits (N*128) → Prop)
    (Q : Type) (O : Q → Type) [∀ q, Fintype (O q)] [∀ q, Nonempty (O q)]
    (oracle : Oracle H F N O),
    Sound (protocol B fixed keep oracle) (Log.weightedCount (rate oracle 7))

end DriftLab.Frobenius
