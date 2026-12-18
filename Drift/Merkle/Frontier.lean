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

theorem cut_layer {xs : List (Node D)} {ss tail : List D} {ps : List (Pair D)}
    (run : layer xs ss = some (ps,tail)) :
    ∃ used, ss = used ++ tail ∧ ∀ rest, layer xs (used ++ rest) = some (ps,rest) := by
  induction xs,ss using layer.induct generalizing ps with
  | case1 =>
    rw [layer.eq_def] at run
    simp at run
    exact ⟨[],run.2,fun rest => by rw [layer.eq_def,run.1]; rfl⟩
  | case2 i a xs ss hp ih =>
    rw [layer.eq_def] at run
    simp only [hp,↓reduceDIte,emit,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at run
    obtain ⟨qs,_,pass,rfl,rfl⟩ := run
    obtain ⟨used,rfl,more⟩ := ih pass
    refine ⟨used,rfl,fun rest => ?_⟩
    rw [layer.eq_def]
    simp [hp,more,emit]
  | case3 i a xs hp =>
    rw [layer.eq_def] at run
    simp [hp] at run
  | case4 i a xs hp d ds ih =>
    rw [layer.eq_def] at run
    simp only [hp,↓reduceDIte,emit,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at run
    obtain ⟨qs,_,pass,rfl,rfl⟩ := run
    obtain ⟨used,rfl,more⟩ := ih pass
    refine ⟨d::used,rfl,fun rest => ?_⟩
    rw [layer.eq_def]
    simp [hp,more,emit]

variable (hash : D → D → D)

theorem exact_iff {n : Nat} {xs : List (Node D)} {ss : List D} {d : D} :
    root hash n xs ss = some d ↔ parse hash n xs ss = some (d,[]) := by
  induction n generalizing xs ss with
  | zero =>
    rw [root.eq_def,parse.eq_def]
    split <;> split <;> simp_all
  | succ n ih =>
    rw [root.eq_def,parse.eq_def]
    simp only [bind,Option.bind_eq_some_iff,Prod.exists,ih]

/-- The consumed prefix works with every suffix, including the empty one. -/
theorem cut {n : Nat} {xs : List (Node D)} {ss tail : List D} {d : D}
    (run : parse hash n xs ss = some (d,tail)) :
    ∃ used, ss = used ++ tail ∧ ∀ rest, parse hash n xs (used ++ rest) = some (d,rest) := by
  induction n generalizing xs ss with
  | zero =>
    rw [parse.eq_def] at run
    split at run
    · cases run
      exact ⟨[],rfl,fun rest => by rw [parse.eq_def]; rfl⟩
    all_goals contradiction
  | succ n ih =>
    rw [parse.eq_def] at run
    simp only [bind,Option.bind_eq_some_iff,Prod.exists] at run
    obtain ⟨ps,rem,pass,next⟩ := run
    obtain ⟨a,rfl,first⟩ := cut_layer pass
    obtain ⟨b,rfl,more⟩ := ih next
    refine ⟨a++b,(List.append_assoc ..).symm,fun rest => ?_⟩
    rw [List.append_assoc,parse.eq_def]
    simp [first,more]

/-- The prefix consumed on the wire is exactly a standalone proof.
In particular two distinct lengths cannot both be valid on the same wire. -/
theorem take_iff {n k : Nat} {xs : List (Node D)} {ss : List D} {d : D} :
    root hash n xs (ss.take k) = some d ↔ parse hash n xs ss = some (d,ss.drop k) := by
  rw [exact_iff]
  constructor
  · intro run
    obtain ⟨used,hu,more⟩ := cut hash run
    simp only [List.append_nil] at hu
    subst used
    simpa using more (ss.drop k)
  · intro run
    obtain ⟨used,hu,more⟩ := cut hash run
    have e : ss.take k = used := List.append_cancel_right ((List.take_append_drop k ss).trans hu)
    simpa [e] using more []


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

theorem shape_layer {xs : List (Node D)} {ss tail : List D} {ps : List (Pair D)}
    (run : layer xs ss = some (ps,tail)) :
    (shape (xs.map Prod.fst)).1 = ps.map Prod.fst ∧
      ss.length = (shape (xs.map Prod.fst)).2 + tail.length := by
  induction xs,ss using layer.induct generalizing ps with
  | case1 =>
    rw [layer.eq_def] at run
    simp at run
    simp [run.1,run.2,shape]
  | case2 i a xs ss hp ih =>
    rw [layer.eq_def] at run
    simp only [hp,↓reduceDIte,emit,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at run
    obtain ⟨qs,_,pass,rfl,rfl⟩ := run
    obtain ⟨e,c⟩ := ih pass
    unfold paired at hp
    simp only [List.map_cons,shape.eq_def (i :: xs.map Prod.fst),List.head?_map,
      hp,ite_true,← List.map_tail,e,true_and]
    exact c
  | case3 i a xs hp =>
    rw [layer.eq_def] at run
    simp [hp] at run
  | case4 i a xs hp d ds ih =>
    rw [layer.eq_def] at run
    simp only [hp,↓reduceDIte,emit,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at run
    obtain ⟨qs,_,pass,rfl,rfl⟩ := run
    obtain ⟨e,c⟩ := ih pass
    unfold paired at hp
    simp only [List.map_cons,shape.eq_def (i :: xs.map Prod.fst),List.head?_map,
      hp,ite_false,e,List.cons.injEq,List.length_cons]
    split <;> simp <;> omega

theorem count_eq {n : Nat} {xs : List (Node D)} {ss : List D} {d : D}
    (run : root hash n xs ss = some d) :
    ss.length = siblingCount n (xs.map Prod.fst) := by
  induction n generalizing xs ss with
  | zero =>
    rw [root.eq_def] at run
    split at run
    · rfl
    all_goals contradiction
  | succ n ih =>
    rw [root.eq_def] at run
    simp only [bind,Option.bind_eq_some_iff,Prod.exists] at run
    obtain ⟨ps,tail,pass,next⟩ := run
    obtain ⟨parents,cost⟩ := shape_layer pass
    rw [cost,ih next,siblingCount,parents,List.map_map]
    rfl

end Drift.Frontier
