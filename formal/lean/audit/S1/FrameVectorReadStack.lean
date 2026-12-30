import FrameVectorReadParts

/-! An observed frame contains the link, continuation positions and
    all slot contents. Share indices identify the same allocation
    across active and suspended frames. The observation omits the
    actual addresses and the code in each continuation. -/

namespace NativeProof.Frames.Vector.Readback
open RuntimeFrame RuntimeEntry RuntimeTrace TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive Cell where
  | empty
  | owned (v : Value)
  | shared (index owners : Nat) (v : Value)

def cell (h : Heap) (addrs : List Nat) : Slot → Cell
  | .val v => .owned v
  | .shared a => .shared (addrs.eraseDups.idxOf a) (addrs.count a) (h.shared a)
  | _ => .empty

def readCell : Reader Cell
  | 0::tail => some (.empty,tail)
  | 1::raw => do
    let (v,tail) ← readValue raw
    return (.owned v,tail)
  | 2::index::count::raw => do
    let (.words xs,tail) ← readValue raw | none
    return (.shared index count (.words xs),tail)
  | _ => none

variable {h : Heap} {s : File} {x : Slot} {ts : List Ty}
    {frames : List Frame} {f : Frame} {ticks : Nat}

theorem slot (typed : Typed ts (values h s)) (origin : Origin.FileOK h s)
    (mem : x ∈ s) (addrs tail : List Nat) :
    readCell (Trace.slot h addrs x ++ tail) = some (cell h addrs x,tail) := by
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
  rcases Origin.classification origin hit with rfl | ⟨v,rfl⟩ | ⟨a,xs,rfl,words⟩
  · rfl
  · have size : i < ts.length := by
      rw [← typed.1]
      simpa [values] using (Array.getElem?_eq_some_iff.mp hit).choose
    have ok : Fits v ts[i] := typed.2 i _ _
      (by simp [RuntimeFrame.read,values,hit,Slot.contents]) (List.getElem?_eq_getElem size)
    simp [Trace.slot,readCell,cell,value ok]
  · simp [Trace.slot,readCell,cell,words,array]

structure Activation where
  link : Cursor.Link
  conts : List Position
  slots : List Cell

def activation (h : Heap) (addrs : List Nat) (f : Frame) : Activation :=
  ⟨f.link,f.conts.map position,f.slots.toList.map (cell h addrs)⟩

def readFrame (raw : List Nat) : Option (Activation × List Nat) := do
  let (l,c::rest) ← readLink raw | none
  let (k,n::raw) ← many readCursor c rest | none
  let (s,tail) ← many readCell n raw
  return (⟨l,k,s⟩,tail)

theorem frame (typed : Typed ts (values h f.slots)) (origin : Origin.FileOK h f.slots)
    (addrs tail : List Nat) :
    readFrame (Trace.frame h addrs f ++ tail) = some (activation h addrs f,tail) := by
  have slots := sequence (item := readCell) (write := Trace.slot h addrs)
    (observe := cell h addrs) f.slots.toList tail
    (fun _ mem => slot typed origin (by simpa using mem) addrs)
  have cursors := fun tail => sequence (item := readCursor) (write := Trace.cursor)
    (observe := position) f.conts tail (fun c _ => cursor c)
  simp only [Array.length_toList] at slots
  simp [Trace.frame,readFrame,link,cursors,slots,activation]

structure View where
  ticks : Nat
  frames : List Activation

def addresses (frames : List Frame) : List Nat :=
  frames.flatMap fun f => f.slots.toList.filterMap Slot.address

def observe (ticks : Nat) (h : Heap) (frames : List Frame) : View :=
  ⟨ticks,frames.map (activation h (addresses frames))⟩

def decode : List Nat → Option View
  | n::count::raw => do
    let (frames,[]) ← many readFrame count raw | none
    return ⟨n,frames⟩
  | _ => none

def TypedStack (h : Heap) (frames : List Frame) : Prop :=
  ∀ f ∈ frames, ∃ ts, Typed ts (values h f.slots)

theorem fields (typed : TypedStack h frames) (origin : Origin.StackOK h frames)
    (tail : List Nat) :
    many readFrame frames.length (frames.flatMap (Trace.frame h (addresses frames)) ++ tail) =
      some (frames.map (activation h (addresses frames)),tail) := by
  apply sequence
  intro f mem
  obtain ⟨_,ok⟩ := typed f mem
  exact frame ok (origin f mem) _

theorem stack (typed : TypedStack h frames) (origin : Origin.StackOK h frames) :
    decode (Trace.snapshot ticks h frames) = some (observe ticks h frames) := by
  have rows := fields typed origin []
  simp only [List.append_nil] at rows
  change decode (ticks :: frames.length :: frames.flatMap (Trace.frame h (addresses frames))) = _
  simp [decode,rows,observe]

theorem suffix (typed : TypedStack h frames) (origin : Origin.StackOK h frames)
    {extra : List Nat} (more : extra ≠ []) :
    decode (Trace.snapshot ticks h frames ++ extra) = none := by
  change decode (ticks :: frames.length :: (frames.flatMap (Trace.frame h (addresses frames)) ++ extra)) = _
  cases extra with
  | nil => contradiction
  | cons => simp [decode,fields typed origin]

run_cmd do
  checkNativeProofAxioms ``slot
  checkNativeProofAxioms ``frame
  checkNativeProofAxioms ``stack
  checkNativeProofAxioms ``suffix

end NativeProof.Frames.Vector.Readback
