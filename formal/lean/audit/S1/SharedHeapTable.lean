import DataBoxOracleOwners
import DataCallKeep

/-! Track whole Shared roots separately from Full's owning values.
    Each allocation owns its identifier and its payload exactly once.
    An optional result has one root, a bound handle has a nonempty list
    of aliases. A root is reserved in the caller by leaving its ordinary
    slot vacant. No copyable integer in the value store is a handle. -/
namespace Makoto.S1.Raw.Full.SharedHeap
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Cell where
  id : Nat
  value : Full.Value

def Cell.ids (c : Cell) : List Nat := c.id :: c.value.owners

inductive Entry where
  | pending (slot : Nat) (cell : Option Cell)
  | active (slot : Nat) (others : List Nat) (cell : Cell)

def Entry.roots : Entry → List Nat
  | .pending j _ => [j]
  | .active j js _ => j::js

def Entry.ids : Entry → List Nat
  | .pending _ none => []
  | .pending _ (some c) | .active _ _ c => c.ids

structure State where
  data : BoxOracle.State
  cells : List Entry

def State.roots (s : State) := s.cells.flatMap Entry.roots
def State.books (s : State) :=
  s.data.store.inventory ++ s.cells.flatMap Entry.ids ++ s.data.stock

def Vacant (t : Store) (l : Nat) : Prop := t.locals[l]? = some empty

/-- All issued identities, unissued stock, live owners and retired
    payloads are disjoint. No handle can alias an ordinary local. -/
structure Good (s : State) : Prop where
  owners : s.books.Nodup
  unique : s.roots.Nodup
  holes : ∀ i ∈ s.roots, Vacant s.data.store i

def pick (i : Nat) : List Entry → Option (Entry × List Entry)
  | [] => none
  | e :: es =>
    if i ∈ e.roots then some (e,es)
    else (pick i es).map fun (b,bs) => (b,e::bs)

theorem selected {i : Nat} {es rest : List Entry} {e : Entry}
    (ok : pick i es = some (e,rest)) :
    i ∈ e.roots ∧ (e::rest).Perm es := by
  induction es generalizing rest with
  | nil => contradiction
  | cons a as ih =>
    rw [pick] at ok
    split at ok
    · cases ok; exact ⟨by assumption,.refl _⟩
    · simp only [Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at ok
      obtain ⟨_,xs,found,rfl,rfl⟩ := ok
      obtain ⟨hit,perm⟩ := ih found
      exact ⟨hit,(List.Perm.swap _ _ _).trans (perm.cons _)⟩

theorem focus {s : State} {i : Nat} {rest : List Entry} {e : Entry}
    (ok : pick i s.cells = some (e,rest)) :
    i ∈ e.roots ∧ ((e::rest).flatMap Entry.roots).Perm s.roots ∧
    ((e::rest).flatMap Entry.ids).Perm (s.cells.flatMap Entry.ids) := by
  obtain ⟨hit,perm⟩ := selected ok
  exact ⟨hit,perm.flatMap_right _,perm.flatMap_right _⟩

/-- Check the ordinary destination as well as the side table. -/
def free (s : State) (l : Nat) : Bool :=
  decide (l ∉ s.roots) && (s.data.store.locals[l]?).any fun v => decide (v.kind = .hole) && v.children.isEmpty

theorem vacant {s : State} {l : Nat} (ok : free s l = true) :
    l ∉ s.roots ∧ Vacant s.data.store l := by
  simp only [free,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨absent,⟨⟨k,xs⟩,atL,kind,empty⟩⟩ := ok
  simp only [Value.kind,Value.children,List.isEmpty_iff] at kind empty
  subst k xs
  exact ⟨absent,atL⟩

theorem Good.grow {s t : State} {l : Nat} (h : Good s)
    (available : free s l = true) (books : t.books.Perm s.books)
    (roots : t.roots.Perm (l :: s.roots))
    (kept : ∀ i ∈ l::s.roots, Vacant s.data.store i → Vacant t.data.store i) : Good t := by
  obtain ⟨fresh,hole⟩ := vacant available
  refine ⟨books.nodup_iff.mpr h.owners,roots.nodup_iff.mpr (List.nodup_cons.mpr ⟨fresh,h.unique⟩),?_⟩
  intro i hi
  have hit := roots.mem_iff.mp hi
  apply kept i hit
  rcases List.mem_cons.mp hit with rfl | before
  · exact hole
  · exact h.holes i before

end Makoto.S1.Raw.Full.SharedHeap
