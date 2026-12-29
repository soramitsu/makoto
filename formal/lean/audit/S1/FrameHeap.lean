import FrameSlotDriver

/-! Slots referring to a shared allocation use a common address space
    across the stack. Borrowed references point into a separate immutable
    input. Only live addresses are observed. A retired address may be
    reused, and a sole holder may mutate its allocation in place. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

structure Heap where
  shared : Nat → Value
  borrowed : Nat → Value

inductive Slot where
  | val (v : Value)
  | shared (a : Nat)
  | borrowed (a : Nat)
  | uninit
  | ghost
  | unknown

def Slot.read (h : Heap) : Slot → Cell
  | .val v => .live ⟨.val,v⟩
  | .shared a => .live ⟨.shared,h.shared a⟩
  | .borrowed a => .live ⟨.borrowed,h.borrowed a⟩
  | .uninit => .uninit
  | .ghost => .ghost
  | .unknown => .unknown

abbrev File := Array Slot

def cells (h : Heap) (s : File) : Locals := s.map (Slot.read h)

structure Frame where
  slots : File
  conts : List Cursor.Cursor
  link : Cursor.Link

def Frame.read (h : Heap) (f : Frame) : Activation := ⟨cells h f.slots,f.conts,f.link⟩

/-- All suspended frames are protected. External holders can also
    include old snapshots and temporary arguments between operations. -/
structure Roots where
  stack : List Frame
  saved : List Nat

def Roots.holds (r : Roots) (a : Nat) : Prop :=
  a ∈ r.saved ∨ ∃ f ∈ r.stack, ∃ j : Nat, f.slots[j]? = some (Slot.shared a)

/-- The old contents of the target slot may be discarded. -/
def Free (r : Roots) (s : File) (i a : Nat) : Prop :=
  ¬ r.holds a ∧ ∀ j, j ≠ i → s[j]? ≠ some (Slot.shared a)

def Heap.put (h : Heap) (a : Nat) (v : Value) : Heap :=
  ⟨fun b => if b = a then v else h.shared b,h.borrowed⟩

def Keeps (r : Roots) (h h' : Heap) : Prop :=
  h'.borrowed = h.borrowed ∧ ∀ a, r.holds a → h'.shared a = h.shared a

variable {r : Roots} {s : File} {i j a : Nat} {v : Value} {h h' h'' : Heap} {x y : Slot} {y' : Live}

theorem Keeps.same : Keeps r h h := ⟨rfl,fun _ _ => rfl⟩

theorem Keeps.trans (ab : Keeps r h h') (bc : Keeps r h' h'') : Keeps r h h'' :=
  ⟨bc.1.trans ab.1,fun a live => (bc.2 a live).trans (ab.2 a live)⟩

theorem Free.keeps (free : Free r s i a) : Keeps r h (h.put a v) := by
  refine ⟨rfl,?_⟩
  intro b live
  have different : b ≠ a := by rintro rfl; exact free.1 live
  simp [Heap.put,different]

theorem Keeps.stack (safe : Keeps r h h') :
    r.stack.map (Frame.read h') = r.stack.map (Frame.read h) := by
  apply List.map_congr_left
  intro f member
  simp only [Frame.read,Activation.mk.injEq,and_true]
  apply Array.ext_getElem?
  intro j
  simp only [cells,Array.getElem?_map]
  cases eq : f.slots[j]? with
  | none => rfl
  | some x =>
    cases x with
    | shared b =>
      have live : r.holds b := Or.inr ⟨f,member,j,eq⟩
      simp [Slot.read,safe.2 b live]
    | borrowed => simp [Slot.read,safe.1]
    | _ => rfl

theorem Free.localSlot (free : Free r s i a) (different : j ≠ i) :
    (cells (h.put a v) s)[j]? = (cells h s)[j]? := by
  simp only [cells,Array.getElem?_map]
  cases eq : s[j]? with
  | none => rfl
  | some x =>
    cases x with
    | shared b =>
      have distinct : b ≠ a := by rintro rfl; exact free.2 j different eq
      simp [Slot.read,Heap.put,distinct]
    | _ => rfl

theorem Free.write (free : Free r s i a) :
    cells (h.put a v) (s.setIfInBounds i x) =
    (cells h s).setIfInBounds i (x.read (h.put a v)) := by
  unfold cells
  rw [Array.map_setIfInBounds]
  apply Array.ext_getElem?
  intro j
  by_cases same : j = i
  · subst j
    simp [Array.getElem?_setIfInBounds]
  · simpa [cells,Array.getElem?_setIfInBounds,same,Ne.symm same] using
      free.localSlot (h := h) (v := v) same

theorem found (atSlot : s[i]? = some x) (live : x.read h = .live y') :
    fetch (cells h s) i = some y' := by
  simp [fetch,cells,atSlot,live,Cell.executable]

theorem replaced (atSlot : s[i]? = some x) (live : y.read h = .live y') :
    store (cells h s) i y' = some (cells h (s.setIfInBounds i y)) := by
  have size : i < s.size := (Array.getElem?_eq_some_iff.mp atSlot).choose
  simp [store,cells,size,live]

/-- One permitted heap effect during a slot operation. -/
inductive Effect (r : Roots) (s : File) (i : Nat) (h : Heap) : Heap → Prop where
  | unchanged : Effect r s i h h
  | write {a : Nat} (v : Value) (free : Free r s i a) : Effect r s i h (h.put a v)

theorem Effect.keeps (ok : Effect r s i h h') : Keeps r h h' := by
  cases ok with
  | unchanged => exact Keeps.same
  | write _ free => exact free.keeps

theorem Effect.localFile (ok : Effect r s i h h') :
    cells h' (s.setIfInBounds i x) = (cells h s).setIfInBounds i (x.read h') := by
  cases ok with
  | unchanged => exact Array.map_setIfInBounds
  | write _ free => exact free.write

theorem Effect.store (ok : Effect r s i h h') (atSlot : s[i]? = some x)
    (live : y.read h' = .live y') :
    Storage.store (cells h s) i y' = some (cells h' (s.setIfInBounds i y)) := by
  have size : i < s.size := (Array.getElem?_eq_some_iff.mp atSlot).choose
  rw [ok.localFile,live]
  simp [Storage.store,cells,size]

run_cmd do
  checkNativeProofAxioms ``Keeps.stack
  checkNativeProofAxioms ``Free.write

end NativeProof.Frames.Storage.Memory
