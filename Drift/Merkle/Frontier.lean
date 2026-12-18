module

/-! Bottom-up binary Merkle multiproofs. One pass emits exactly the ordered child
pairs to compress and leaves the rest of the wire to the next height. -/

@[expose] public section
namespace Drift.Frontier

abbrev Node (D : Type) := Nat × D

abbrev Pair (D : Type) := Nat × D × D

variable {D : Type}

def paired (i : Nat) (rest : List (Node D)) : Prop :=
  i % 2 = 0 ∧ rest.head?.map Prod.fst = some (i + 1)

instance (i : Nat) (rest : List (Node D)) : Decidable (paired i rest) := by
  unfold paired
  infer_instance

def emit (p : Pair D) (result : Option (List (Pair D) × List D)) :=
  result.map fun (ps,ss) => (p :: ps,ss)

def layer : List (Node D) → List D → Option (List (Pair D) × List D)
  | [], ss => some ([],ss)
  | (i,x) :: rest, ss =>
    if h : paired i rest then
      let y := rest.head (by intro e; simp [paired,e] at h)
      emit (i/2,x,y.2) (layer rest.tail ss)
    else
      match ss with
      | [] => none
      | d :: ds =>
        let p := if i % 2 = 0 then (i/2,x,d) else (i/2,d,x)
        emit p (layer rest ds)
termination_by xs _ => xs.length
decreasing_by all_goals simp <;> omega

def merge (hash : D → D → D) (p : Pair D) : Node D := (p.1,hash p.2.1 p.2.2)

def root (hash : D → D → D) : Nat → List (Node D) → List D → Option D
  | 0, [(0,d)], [] => some d
  | 0, _, _ => none
  | n+1, xs, ss => do
    let (ps, tail) ← layer xs ss
    root hash n (ps.map (merge hash)) tail

/-- Parse an opening inside a longer message. Only complete sibling digests
are visible here. The byte cursor retains any partial trailing block. -/
def parse (hash : D → D → D) : Nat → List (Node D) → List D → Option (D × List D)
  | 0, [(0,d)], ss => some (d,ss)
  | 0, _, _ => none
  | n+1, xs, ss => do
    let (ps, tail) ← layer xs ss
    parse hash n (ps.map (merge hash)) tail

variable (hash : D → D → D)

/-- Independent shape calculation. Two live children need no sibling.
A lone child adds one. Neither the hash nor the wire is an input. -/
def shape : List Nat → List Nat × Nat
  | [] => ([],0)
  | i::xs =>
    let pair := i % 2 = 0 ∧ xs.head? = some (i+1)
    let (parents,cost) := shape (if pair then xs.tail else xs)
    (i/2 :: parents, if pair then cost else cost+1)
termination_by xs => xs.length
decreasing_by split <;> simp <;> omega

def siblingCount : Nat → List Nat → Nat
  | 0, _ => 0
  | n+1, xs => (shape xs).2 + siblingCount n (shape xs).1

end Drift.Frontier
