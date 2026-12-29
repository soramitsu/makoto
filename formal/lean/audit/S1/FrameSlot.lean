import FrameExecution

/-! Slot capabilities in the arithmetic fragment of the reviewed
    interpreter. Values denote the contents of an owned slot, an Arc
    or an immutable reference. Pointer identities, allocator effects
    and the payloads of non-executable slots are unobserved. -/

namespace NativeProof.Frames.Storage
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

inductive Kind where | val | shared | borrowed

structure Live where
  kind : Kind
  value : Value

inductive Cell where
  | uninit
  | live (x : Live)
  | ghost
  | unknown

abbrev Locals := Array Cell

def Cell.executable : Cell → Option Live
  | .live x => some x
  | _ => none

def Cell.value (c : Cell) : Option Value := c.executable.map Live.value
def view (s : Locals) : Slots := s.map Cell.value

/-- Of the aggregates eligible for shared snapshots, only arrays
    occur among typed kernel values. -/
def Live.snapshot (x : Live) : Live :=
  match x.kind,x.value with
  | .val,.words ns => ⟨.shared,.words ns⟩
  | _,_ => x

/-- Mutating a borrowed value materializes an owned copy. A write
    through an Arc uses the detached value while retaining Arc storage. -/
def Live.modified (x : Live) (v : Value) : Live :=
  match x.kind with
  | .borrowed => ⟨.val,v⟩
  | k => ⟨k,v⟩

def fetch (s : Locals) (i : Nat) : Option Live := s[i]?.bind Cell.executable

def store (s : Locals) (i : Nat) (x : Live) : Option Locals :=
  if i < s.size then some (s.setIfInBounds i (.live x)) else none

def loan (s : Locals) (i : Nat) : Option (Live × Locals) := do
  let x ← fetch s i
  let y := x.snapshot
  return (y,s.setIfInBounds i (.live y))

def take (s : Locals) (i : Nat) : Option (Live × Locals) := do
  let x ← fetch s i
  return (x,s.setIfInBounds i .uninit)

def operand (s : Locals) : TOp → Option (Live × Locals)
  | .copy i => loan s i
  | .bool b => some (⟨.val,.flag b⟩,s)
  | .number ty n => some (⟨.val,.number ty n⟩,s)

variable {s t : Locals} {i : Nat} {x : Live} {o : TOp}

theorem snapshotValue (x : Live) : x.snapshot.value = x.value := by
  rcases x with ⟨k,v⟩
  cases k <;> cases v <;> rfl

theorem modifiedValue (x : Live) (v : Value) : (x.modified v).value = v := by
  rcases x with ⟨k,_⟩
  cases k <;> rfl

theorem fetched (ok : fetch s i = some x) :
    (view s)[i]? = some (some x.value) := by
  obtain ⟨c,found,cell⟩ := Option.bind_eq_some_iff.mp ok
  simp [view,found,Cell.value,cell]

theorem readAt (ok : fetch s i = some x) : read (view s) i = some x.value := by
  simp [RuntimeFrame.read,fetched ok]

theorem stored (ok : store s i x = some t) : put (view s) i x.value = some (view t) := by
  unfold store at ok
  split at ok
  · rename_i fit
    cases ok
    simp [put,view,fit,Cell.value,Cell.executable]
  · contradiction

theorem loaned (ok : loan s i = some (x,t)) :
    read (view s) i = some x.value ∧ view t = view s := by
  simp only [loan,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨v,found,rfl,rfl⟩ := ok
  rw [snapshotValue]
  refine ⟨readAt found,?_⟩
  apply Array.ext_getElem?
  intro j
  unfold view
  rw [Array.map_setIfInBounds]
  change ((view s).setIfInBounds i (some v.snapshot.value))[j]? = (view s)[j]?
  by_cases same : i = j
  · subst j
    obtain ⟨fit,_⟩ := Array.getElem?_eq_some_iff.mp (fetched found)
    rw [Array.getElem?_setIfInBounds_self_of_lt fit,snapshotValue,fetched found]
  · exact Array.getElem?_setIfInBounds_ne same

theorem taken (ok : take s i = some (x,t)) :
    read (view s) i = some x.value ∧ view t = (view s).setIfInBounds i none := by
  simp only [take,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨v,found,rfl,rfl⟩ := ok
  exact ⟨readAt found,Array.map_setIfInBounds⟩

theorem copied (ok : operand s o = some (x,t)) :
    o.typed (read (view s)) = some x.value ∧ view t = view s := by
  cases o with
  | copy i => exact loaned ok
  | bool b | number ty n => cases ok; exact ⟨rfl,rfl⟩

end NativeProof.Frames.Storage
