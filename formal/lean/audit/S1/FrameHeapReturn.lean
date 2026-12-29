import FrameHeapBind

/-! Return consumes only the recorded parameter slots. Each transfer
    moves the slot itself, including a borrowed reference or a shared
    address. The caller's destination receives the return value last. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def restore (h : Heap) (finals caller : File) : Cursor.Roots → Option File
  | [] => some caller
  | (k,d)::tail => do
    let x ← finals[k]?
    guard (x.contents h).isSome
    guard (d < caller.size)
    restore h (finals.setIfInBounds k .uninit) (caller.setIfInBounds d x) tail

def truncate (s : File) (n : Nat) : File := (s.toList.take n).toArray

inductive State where
  | active (ticks : Nat) (frames : List Frame)
  | returned (ticks : Nat) (v : Value) (finals : File)

def State.read (h : Heap) : State → Machine
  | .active n frames => .active n (frames.map (Frame.read h))
  | .returned n v finals => .returned n v (cells h finals)

def finish (h : Heap) (n : Nat) (s : File) (link : Cursor.Link) (rest : List Frame)
    (v : Value) : Option State := do
  let finals := truncate s link.nparams
  let some pending := link.pending | return .returned n v finals
  let caller :: stack := rest | none
  let post ← restore h finals caller.slots pending.writeback
  guard (pending.dst < post.size)
  return .active n ({caller with slots := post.setIfInBounds pending.dst (.val v)} :: stack)

theorem cutRead (h : Heap) (s : File) (n : Nat) :
    cut (cells h s) n = cells h (truncate s n) := by
  simp [cells,cut,truncate,List.map_take]

theorem restoreRead (h : Heap) (finals caller : File) (roots : Cursor.Roots) :
    writeRoots (cells h finals) (cells h caller) roots =
      (restore h finals caller roots).map (cells h) := by
  induction roots generalizing finals caller with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨k,d⟩
    cases atSlot : finals[k]? with
    | none => simp [restore,writeRoots,take,fetch,cells,atSlot]
    | some x =>
      have rest := ih (finals.setIfInBounds k .uninit) (caller.setIfInBounds d x)
      simp only [cells,Array.map_setIfInBounds] at rest
      cases x <;> by_cases inRange : d < caller.size <;>
        simp [restore,writeRoots,take,fetch,store,cells,atSlot,guard,inRange,
          Slot.contents,Slot.read,Cell.executable] at rest ⊢ <;> first | rfl | exact rest

theorem finishRead (h : Heap) (n : Nat) (s : File) (link : Cursor.Link) (rest : List Frame)
    (v : Value) :
    Storage.finish n (cells h s) link (rest.map (Frame.read h)) v =
      (finish h n s link rest v).map (State.read h) := by
  rcases link with ⟨count,pending⟩
  cases pending with
  | none => simp [Storage.finish,finish,cutRead,State.read]
  | some record =>
    cases rest with
    | nil => rfl
    | cons caller stack =>
      simp only [Storage.finish,finish,List.map_cons,Frame.read,cutRead,restoreRead]
      cases restore h (truncate s count) caller.slots record.writeback with
      | none => rfl
      | some post =>
        by_cases inRange : record.dst < post.size <;>
          simp [Storage.store,State.read,Frame.read,guard,inRange,cells,Slot.read] <;> rfl

theorem ret (h : Heap) (p : Program) (n : Nat) (s : File) (k : List Cursor.Cursor)
    (link : Cursor.Link) (rest : List Frame) (o : TOp) :
    Storage.statement p n (cells h s) k link (rest.map (Frame.read h)) (.ret o) =
      ((o.typed (peek h s)).bind (finish h n s link rest)).map (State.read h) := by
  simp only [Storage.statement,reads,Option.bind_eq_bind]
  cases o.typed (peek h s) with
  | none => rfl
  | some v => exact finishRead h n s link rest v

run_cmd do
  checkNativeProofAxioms ``restoreRead
  checkNativeProofAxioms ``finishRead
  checkNativeProofAxioms ``ret

end NativeProof.Frames.Storage.Memory
