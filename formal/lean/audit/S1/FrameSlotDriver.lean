import FrameSlotCalls

/-! Contract-disabled cursor execution with storage-preserving slots.
    Primitive operations inspect the value of each active slot. The
    pending record lives in the callee and the frames retain storage
    tags until they are retired. -/

namespace NativeProof.Frames.Storage
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

structure Activation where
  slots : Locals
  conts : List Cursor.Cursor
  link : Cursor.Link

def Activation.project (fr : Activation) : Cursor.Activation :=
  ⟨view fr.slots,fr.conts,fr.link⟩

inductive Machine where
  | active (ticks : Nat) (frames : List Activation)
  | returned (ticks : Nat) (v : Value) (finals : Locals)

def Machine.project : Machine → Cursor.Machine
  | .active n frames => .active n (frames.map Activation.project)
  | .returned n v finals => .returned n v (view finals)

def fresh (f : TypedFn) (args : List Live) (pending : Option Cursor.Pending) : Activation :=
  ⟨resize f.locals.length args,[.block f.body 0],⟨args.length,pending⟩⟩

/-- The harness borrows only structures. Its words, arrays and lengths
    are cloned into ordinary value slots. -/
def start (f : TypedFn) (args : List Value) : Machine :=
  .active 0 [fresh f (args.map fun v => ⟨.val,v⟩) none]

def finish (n : Nat) (s : Locals) (link : Cursor.Link) (rest : List Activation)
    (v : Value) : Option Machine := do
  let finals := cut s link.nparams
  let some record := link.pending | return .returned n v finals
  let caller :: callers := rest | none
  let post ← writeRoots finals caller.slots record.writeback
  let updated ← store post record.dst ⟨.val,v⟩
  return .active n ({ caller with slots := updated } :: callers)

def statement (p : Program) (n : Nat) (s : Locals) (k : List Cursor.Cursor)
    (l : Cursor.Link) (rest : List Activation) : TStmt → Option Machine
  | .letv d e => do
    let (x,source) ← rvalue s e
    let t ← store source d x
    return .active n (⟨t,k,l⟩ :: rest)
  | .assign pl o => do
    let t ← assign s pl o
    return .active n (⟨t,k,l⟩ :: rest)
  | .bounds d o pl => do
    let i ← Cursor.index (view s) o
    let size ← Cursor.length (view s) pl
    let t ← bounds s d i size
    return .active n (⟨t,k,l⟩ :: rest)
  | .branch o yes no => do
    let b ← Cursor.flag (view s) o
    return .active n (⟨s,.block (if b then yes else no) 0 :: k,l⟩ :: rest)
  | .loop h o b => some (.active n (⟨s,.loop h o b .top :: k,l⟩ :: rest))
  | .call d id args => do
    let f ← p id
    guard (args.length = f.signature.params.length)
    let built ← bind s 0 args
    guard (built.params.length ≤ f.locals.length)
    guard (rest.length + 1 < maxDepth)
    let child := fresh f built.params (some ⟨d,built.roots⟩)
    return .active n (child :: ⟨built.slots,k,l⟩ :: rest)
  | .ret o => do
    let v ← o.typed (read (view s))
    finish n s l rest v

def next (p : Program) : Machine → Option Machine
  | .active n (⟨s,c::k,l⟩ :: rest) => do
    match c with
    | .block stmts pc =>
      if pc = stmts.length then return .active n (⟨s,k,l⟩ :: rest)
      let a ← stmts[pc]?
      let m ← RuntimeEntry.step n maxSteps
      statement p m s (.block stmts (pc+1) :: k) l rest a
    | .loop h o b .top =>
      let m ← RuntimeEntry.step n maxSteps
      return .active m (⟨s,.block h 0 :: .loop h o b .head :: k,l⟩ :: rest)
    | .loop h o b .head =>
      if ← Cursor.flag (view s) o then
        return .active n (⟨s,.block b 0 :: .loop h o b .body :: k,l⟩ :: rest)
      else return .active n (⟨s,k,l⟩ :: rest)
    | .loop h o b .body =>
      return .active n (⟨s,.loop h o b .top :: k,l⟩ :: rest)
  | _ => none

theorem freshFrame (f : TypedFn) (args : List Live) (pending : Option Cursor.Pending) :
    (fresh f args pending).project = Cursor.fresh f (args.map Live.value) pending := by
  simp [fresh,Activation.project,Cursor.fresh,resized]

theorem initial (f : TypedFn) (args : List Value) :
    (start f args).project = Cursor.start f args := by
  simp [start,Machine.project,Cursor.start,freshFrame,List.map_map,Function.comp_def]

theorem finished {n : Nat} {s : Locals} {l : Cursor.Link} {rest : List Activation}
    {v : Value} {y : Machine} (ran : finish n s l rest v = some y) :
    Cursor.finish n (view s) l (rest.map Activation.project) v = some y.project := by
  rcases l with ⟨count,pend⟩
  cases pend with
  | none =>
    simp [finish] at ran
    subst y
    simp [Cursor.finish,Machine.project,truncated]
  | some record =>
    cases rest with
    | nil => cases ran
    | cons parent rest =>
      simp only [finish,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at ran
      obtain ⟨post,copy,next,dest,rfl⟩ := ran
      have roots := restored copy
      rw [truncated] at roots
      have write : put (view post) record.dst v = some (view next) := stored dest
      simp [Cursor.finish,roots,write,Machine.project,Activation.project]

end NativeProof.Frames.Storage
