import FramePending
import FrameAdmission

/-! One iteration of the contract-disabled arithmetic fragment. Lists
    represent the two runtime stacks with the active end first. Each
    block retains its entire statement slice. A caller's return record
    travels in the callee, with no copy of the original arguments. -/

namespace NativeProof.Frames.Cursor
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000


inductive Phase where | top | head | body

inductive Cursor where
  | block (stmts : List TStmt) (pc : Nat)
  | loop (head : List TStmt) (cond : TOp) (body : List TStmt) (phase : Phase)

structure Pending where
  dst : Nat
  writeback : Roots

structure Link where
  nparams : Nat
  pending : Option Pending

structure Activation where
  slots : Slots
  conts : List Cursor
  link : Link

inductive Machine where
  | active (ticks : Nat) (frames : List Activation)
  | returned (ticks : Nat) (v : Value) (finals : Slots)

def fresh (f : TypedFn) (args : List Value) (pending : Option Pending) : Activation :=
  ⟨setup f.locals.length args,[.block f.body 0],⟨args.length,pending⟩⟩

def start (f : TypedFn) (args : List Value) : Machine :=
  .active 0 [fresh f args none]

def finish (n : Nat) (s : Slots) (link : Link) (rest : List Activation)
    (v : Value) : Option Machine := do
  let finals := truncate s link.nparams
  let some record := link.pending | return .returned n v finals
  let caller :: callers := rest | none
  let post ← writeRoots finals caller.slots record.writeback
  let updated ← put post record.dst v
  return .active n ({ caller with slots := updated } :: callers)

def flag (s : Slots) (o : TOp) : Option Bool := do
  let .flag b ← o.typed (read s) | none
  return b

def index (s : Slots) (o : TOp) : Option Nat := do
  let .number _ i ← o.typed (read s) | none
  return i

def length (s : Slots) (place : Place) : Option Nat := do
  let .words ns ← atPlace s place | none
  return ns.length

/-- The statement counter already points past the current statement. -/
def statement (p : Program) (n : Nat) (s : Slots) (k : List Cursor)
    (l : Link) (rest : List Activation) : TStmt → Option Machine
  | .letv d e => do
    let v ← RuntimeEval.eval s e
    let t ← put s d v.val
    return .active n (⟨t,k,l⟩ :: rest)
  | .assign pl o => do
    let v ← o.typed (read s)
    let t ← writeAt s pl v
    return .active n (⟨t,k,l⟩ :: rest)
  | .bounds d o pl => do
    let i ← index s o
    let size ← length s pl
    let t ← storeBounds s d i size
    return .active n (⟨t,k,l⟩ :: rest)
  | .branch o yes no => do
    let b ← flag s o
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
    let v ← o.typed (read s)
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
      if ← flag s o then
        return .active n (⟨s,.block b 0 :: .loop h o b .body :: k,l⟩ :: rest)
      else return .active n (⟨s,k,l⟩ :: rest)
    | .loop h o b .body =>
      return .active n (⟨s,.loop h o b .top :: k,l⟩ :: rest)
  | _ => none

/-- Read only the unexecuted suffix of each cursor. -/
def project : Cursor → Cont
  | .block stmts pc => .block (stmts.drop pc)
  | .loop h o b .top => .top h o b
  | .loop h o b .head => .head h o b
  | .loop h o b .body => .body h o b

/-- The suspended caller's destination and original arguments are
    recovered relationally. The actual pending record is sparse. -/
inductive Links : Link → List Activation → List Caller → Prop where
  | base {size : Nat} : Links ⟨size,none⟩ [] []
  | push {l : Link} {rest : List Activation} {stack : List Caller}
      {s : Slots} {k : List Cursor} {d : Nat} {args : List TArg}
      (parent : Links l rest stack) :
      Links ⟨args.length,some ⟨d,entries 0 args⟩⟩ (⟨s,k,l⟩ :: rest)
        (⟨s,k.map project,d,args⟩ :: stack)

inductive Matches : Machine → State → Prop where
  | live {n : Nat} {s : Slots} {k : List Cursor} {l : Link} {rest : List Activation}
      {stack : List Caller} (linked : Links l rest stack) :
      Matches (.active n (⟨s,k,l⟩ :: rest)) (.live n stack s (k.map project))
  | done {n size : Nat} {v : Value} {s : Slots} :
      Matches (.returned n v (truncate s size)) (.done n [] s v)

variable {l : Link} {rest : List Activation} {stack : List Caller}

theorem depth (linked : Links l rest stack) : rest.length = stack.length := by
  induction linked with
  | base => rfl
  | push _ ih => exact congrArg Nat.succ ih

theorem suffix {stmts : List TStmt} {pc : Nat} {a : TStmt} (found : stmts[pc]? = some a) :
    stmts.drop pc = a :: stmts.drop (pc+1) := by
  obtain ⟨within,rfl⟩ := List.getElem?_eq_some_iff.mp found
  exact List.drop_eq_getElem_cons within

end NativeProof.Frames.Cursor
