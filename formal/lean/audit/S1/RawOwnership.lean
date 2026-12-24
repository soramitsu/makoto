import SchemaSyntax

/-! A move takes a whole executable local. Component destruction changes
    the validator's notion of visibility immediately, but Rust can keep
    the old value in that slot until an overwrite or root consumption. -/
namespace Makoto.S1.Raw.Ownership
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Slots (V : Type) := Nat → Option V
variable {V : Type}

def clear (s : Slots V) (i : Nat) : Slots V := fun j => if j = i then none else s j

def take (constant : ConstVal → Option V) (s : Slots V) : Operand → Option (V × Slots V)
  | .Const c => return (← constant c,s)
  | .Copy i => return (← s i,s)
  | .Move i => return (← s i,clear s i)

def operands (constant : ConstVal → Option V) : Slots V → List Operand → Option (List V × Slots V)
  | s,[] => some ([],s)
  | s,o::os => do
    let (v,t) ← take constant s o
    let (vs,u) ← operands constant t os
    return (v::vs,u)

def moves : List Operand → List Nat
  | [] => []
  | .Move i :: more => i :: moves more
  | _::more => moves more

theorem taken {constant : ConstVal → Option V} {s t : Slots V} {xs : List Operand} {vs : List V}
    (ok : operands constant s xs = some (vs,t)) :
    vs.length = xs.length ∧ (moves xs).Nodup ∧
    (∀ i ∈ moves xs, (s i).isSome) ∧ ∀ i, t i = if i ∈ moves xs then none else s i := by
  induction xs generalizing s vs with
  | nil => simp [operands] at ok; obtain ⟨rfl,rfl⟩ := ok; simp [moves]
  | cons x xs ih =>
    simp only [operands,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨v,m⟩,read,⟨values,u⟩,rest,rfl,rfl⟩ := ok
    obtain ⟨count,distinct,present,final⟩ := ih rest
    cases x <;> simp only [take,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at read <;>
      obtain ⟨value,got,rfl,rfl⟩ := read <;> dsimp only at present final
    · exact ⟨by simp [count],distinct,present,final⟩
    · rename_i i
      have fresh : i ∉ moves xs := by
        intro member
        have := present i member
        simp [clear] at this
      refine ⟨by simp [count],by simp [moves,fresh,distinct],?_,?_⟩
      · intro j inside
        simp [moves] at inside
        rcases inside with rfl|mem
        · simp [got]
        · have := present j mem
          simpa [clear,show j ≠ i from fun eq => fresh (eq ▸ mem)] using this
      · intro j
        dsimp only; rw [final]
        by_cases h : j = i <;> simp [moves,clear,h]
    · exact ⟨by simp [count],distinct,present,final⟩

/-- The front end traverses sorted live local identifiers backwards.
    An owned local is released exactly when it does not belong to keep. -/
def trim (live keep : List Nat) :=
  live.reverse.filter fun i => decide (i ∉ keep)

def destroy (s : Slots V) (ids : List Nat) := ids.foldl clear s

theorem destroyed (s : Slots V) (ids : List Nat) (i : Nat) :
    destroy s ids i = if i ∈ ids then none else s i := by
  induction ids generalizing s with
  | nil => simp [destroy]
  | cons h t ih =>
    change destroy (clear s h) t i = _
    rw [ih]
    by_cases yes : i = h <;> simp [clear,yes]

theorem reverseOrder (s : Slots V) (live keep : List Nat) (ordered : live.Pairwise (· < ·)) :
    (trim live keep).Pairwise (· > ·) ∧
    ∀ i, destroy s (trim live keep) i = if i ∈ live ∧ i ∉ keep then none else s i := by
  constructor
  · exact (List.pairwise_reverse.mpr ordered).filter _
  · intro i
    simp [destroyed,trim]

/-- Atom coordinates of a resolved aggregate. An index or range is
    interpreted in the pre-state that determined the place. -/
abbrev Address := Nat × List Nat
abbrev Layout (V : Type) := Address → Option V
abbrev Indices := Nat → Option Nat

def region (index : Indices) : List Proj → List Nat → Bool
  | [],_ => true
  | .Field j :: tail, i::path => j == i && region index tail path
  | .Variant j :: tail, i::path => j == i && region index tail path
  | .Deref :: tail, 0::path => region index tail path
  | .Index j :: tail, i::path => index j == some i && region index tail path
  | [.Range lo hi], i::_ =>
    match index lo,index hi with
    | some a,some b => decide (a ≤ i ∧ i < b)
    | _,_ => false
  | _,_ => false

def hit (idx : Indices) (p : Place) (z : Address) :=
  p.localId == z.1 && region idx p.proj z.2

def replace (idx : Indices) (p : Place) (old contents : Layout V) : Layout V :=
  fun z => if hit idx p z then contents z else old z

def release (idx : Indices) (p : Place) (old : Layout V) :=
  replace idx p old (fun _ => none)

def rustDrop (idx : Indices) (p : Place) (old : Layout V) :=
  if p.proj.isEmpty then release idx p old else old

def Refines (spec concrete : Layout V) :=
  ∀ z v, spec z = some v → concrete z = some v

def Visible (idx : Indices) (p : Place) (s : Layout V) :=
  ∀ z, hit idx p z = true → (s z).isSome

theorem read {idx : Indices} {p : Place} {s c : Layout V}
    (agree : Refines s c) (ok : Visible idx p s) :
    ∀ z, hit idx p z = true → c z = s z := by
  intro z inside
  obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp (ok z inside)
  exact (agree z v found).trans found.symm

theorem dropped {idx : Indices} {p : Place} {s c : Layout V} (agree : Refines s c) :
    Refines (release idx p s) (rustDrop idx p c) := by
  intro z v live
  simp only [release,replace] at live
  split at live <;> try contradiction
  rename_i outside
  unfold rustDrop
  split
  · simpa [release,replace,outside] using agree z v live
  · exact agree z v live

theorem repaired {idx : Indices} {p : Place} {s c : Layout V} (agree : Refines s c)
    (new : Layout V) : Refines (replace idx p s new) (replace idx p c new) := by
  intro z v live
  unfold replace at *
  split at live <;> rename_i hit
  · simpa [hit] using live
  · simpa [hit] using agree z v live

theorem stale {idx : Indices} {p q : Place} {s : Layout V}
    (overlap : ∃ z, hit idx p z = true ∧ hit idx q z = true) :
    ¬ Visible idx q (release idx p s) := by
  obtain ⟨z,h,g⟩ := overlap
  intro valid
  have impossible := valid z g
  simp [release,replace,h] at impossible

theorem window (idx : Indices) (root lo hi a b : Nat)
    (left : idx lo = some a) (right : idx hi = some b) (i : Nat) (path : List Nat) :
    hit idx ⟨root,[.Range lo hi]⟩ (root,i::path) = true ↔ a ≤ i ∧ i < b := by
  simp [hit,region,left,right]

#print axioms taken
#print axioms reverseOrder
#print axioms dropped
#print axioms repaired
#print axioms stale
end Makoto.S1.Raw.Ownership
