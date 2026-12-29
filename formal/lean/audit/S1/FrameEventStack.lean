import FrameHeapPaths

/-! The active frame and active continuation occur last in the Rust
    vectors. Returning pops the callee, truncates its locals and uses
    its pending record to restore the new last frame. -/

namespace NativeProof.Frames.Storage.Memory.Events
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def flipFrame (f : Frame) : Frame := {f with conts := f.conts.reverse}

def stack (rest : List Frame) : List Frame := rest.reverse.map flipFrame

def state : State → State
  | .active n frames => .active n (stack frames)
  | .returned n value finals => .returned n value finals

def flip (x : World) : World := ⟨x.heap,state x.state⟩

theorem pushed (rest : List Frame) (f : Frame) :
    stack (rest ++ [f]) = flipFrame f :: stack rest := by simp [stack]

theorem flipped (rest : List Frame) : stack (stack rest) = rest := by
  simp [stack,List.map_reverse,List.map_map,Function.comp_def,flipFrame]

theorem twice (x : State) : state (state x) = x := by cases x <;> simp [state,flipped]

theorem inverse (x : World) : flip (flip x) = x := by simp [flip,twice]

def active (h : Heap) (n : Nat) (s : File) (k : List Cursor.Cursor)
    (l : Cursor.Link) (rest : List Frame) : World :=
  ⟨h,.active n (rest ++ [⟨s,k,l⟩])⟩

theorem current (h : Heap) (n : Nat) (s : File) (k : List Cursor.Cursor)
    (l : Cursor.Link) (rest : List Frame) :
    flip (active h n s k l rest) = Memory.active h n s k.reverse l (stack rest) := by
  simp [flip,active,state,pushed,flipFrame,Memory.active]

def pop (h : Heap) (n : Nat) (s : File) (l : Cursor.Link) (rest : List Frame)
    (v : Value) : Option State := do
  let finals := truncate s l.nparams
  let some pending := l.pending | return .returned n v finals
  let caller ← rest.getLast?
  let post ← restore h finals caller.slots pending.writeback
  guard (pending.dst < post.size)
  let updated := {caller with slots := post.setIfInBounds pending.dst (.val v)}
  return .active n (rest.dropLast ++ [updated])

theorem popped (h : Heap) (n : Nat) (s : File) (l : Cursor.Link)
    (rest : List Frame) (v : Value) :
    (pop h n s l rest v).map state = finish h n s l (stack rest) v := by
  rcases l with ⟨count,pending⟩
  cases pending with
  | none => rfl
  | some record =>
    obtain ⟨other,eq⟩ : ∃ other : List Frame, rest = other.reverse :=
      ⟨rest.reverse,(List.reverse_reverse _).symm⟩
    subst rest
    cases other with
    | nil => rfl
    | cons caller tail =>
      simp only [List.reverse_cons,pop,finish,pushed,flipFrame,List.getLast?_concat,
        List.dropLast_concat,Option.bind_eq_bind,Option.bind_some]
      cases restore h (truncate s count) caller.slots record.writeback with
      | none => rfl
      | some post =>
        by_cases fit : record.dst < post.size <;>
          simp [fit,guard,state,pushed,flipFrame] <;> rfl

inductive Signal where
  | next
  | enter (body : List TStmt)
  | loop (head : List TStmt) (cond : TOp) (body : List TStmt)
  | call (callee : Frame)
  | ret (v : Value)

def handle (h : Heap) (n : Nat) (s : File) (k : List Cursor.Cursor)
    (l : Cursor.Link) (rest : List Frame) : Signal → Option State
  | .next => some (.active n (rest ++ [⟨s,k,l⟩]))
  | .enter body => some (.active n (rest ++ [⟨s,k ++ [.block body 0],l⟩]))
  | .loop head cond body => some (.active n (rest ++ [⟨s,k ++ [.loop head cond body .top],l⟩]))
  | .call callee => do
    guard (rest.length + 1 < maxDepth)
    return .active n ((rest ++ [⟨s,k,l⟩]) ++ [callee])
  | .ret v => pop h n s l rest v

theorem noCallAtLimit (h : Heap) (n : Nat) (s : File) (k : List Cursor.Cursor)
    (l : Cursor.Link) (rest : List Frame) (child : Frame) (full : maxDepth ≤ rest.length+1) :
    handle h n s k l rest (.call child) = none := by
  simp [handle,guard,Nat.not_lt.mpr full]

run_cmd do
  checkNativeProofAxioms ``inverse
  checkNativeProofAxioms ``popped
  checkNativeProofAxioms ``noCallAtLimit

end NativeProof.Frames.Storage.Memory.Events
