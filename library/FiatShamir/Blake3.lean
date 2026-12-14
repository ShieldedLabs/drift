module

public import library.Core
public import Mathlib.Data.FinEnum

@[expose] public section
noncomputable section
namespace DriftLab.FiatShamir.Blake3

/-! The oracle has the widths of BLAKE3 compression. Every combination of
state, block, counter, length and flags is available to the adversary. -/

abbrev Word := BitVec 128
abbrev Digest := Word × Word
abbrev Block := Digest × Digest

/-- Message block, counter, byte length and flags. All combinations are queryable. -/
abbrev Input := Block × BitVec 64 × BitVec 32 × BitVec 32
abbrev Answer (_ : Digest × Input) := Digest × Digest

variable {F M : Type} (bits : F ≃ Word)

/-- The challenge overlaps the first half of the next state. -/
def challenge (out : Digest × Digest) : F := bits.symm out.1.1

def hash (u : Digest) (last : Input) : List Input → Algo Answer (Digest × F)
  | [] => .query (u,last) fun out => .done (out.1, challenge bits out)
  | b :: bs => .query (u,b) fun out => hash out.1 last bs

def pack (blocks : M → List Block × Block) (m : M) : List Input × Input :=
  ((blocks m).1.map (fun b => (b, 0, 64, 16)), ((blocks m).2, 0, 64, 24))

/-- Counter 1 binds the statement. Counter 0 frames the round messages. -/
def header (b : Block) : Input := (b, 1, 64, 16)

def start {I : Type} (wire : I ↪ List Block) (seed : Digest) (i : I) : Algo Answer Digest :=
  (hash bits seed (((0,0),(0,0)),1,0,24) ((wire i).map header)).bind fun a => .done a.1

def point (blocks : M → List Block × Block) (u : Digest) (m : M) : Algo Answer (Digest × F) :=
  let (bs,b) := pack blocks m
  hash bits u b bs

/-- Q counts every fresh raw query. N counts those tagged as the final
    block of a round message, including malformed attempts. -/
def bound (rate : ℝ) (l : Log Answer) : ℝ :=
  let N := (l.filter fun e =>
    let (_,_,counter,_,flags) := e.input
    flags == 24 && counter == 0).length
  let Q := (l.length : ℝ)
  N * rate + Q * (Q + 1) / 2^256

end DriftLab.FiatShamir.Blake3
