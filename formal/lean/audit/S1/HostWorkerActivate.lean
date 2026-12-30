import HostWorkerUniversal
import HostTaskClockHandles

/-! Read the actual descriptor and waiter from the captured frame.
    Only the quiet worker and the real main task are eligible. The
    incoming room must match this worker budget before the Core call. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor.Entry.Dispatch.Rules.Levels

def capture (q : Start) : Option (Int × Int) := do
  let some (.shared (.mutex 1)) := q.aux 1 | none
  let some (.shared (.atomic 2)) := q.aux 2 | none
  let some (Raw.Full.Value.node (.number x .I64) []) := (store q).locals[0]? | none
  let some (Raw.Full.Value.node (.number y .U64) []) := (store q).locals[3]? | none
  guard (workerCall q && clearAfterArgs q.aux && decide (0 < x) && Raw.Data.inRange .I64 x &&
    (y == 0 || y == 1) && (store q).locals == (Child.scalars x y).locals)
  return (x,y)

def activate (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Start := do
  guard (q.ctrl.live.fid == 14 && q.ctrl.ticks == 0 && q.data.host.calls.room == b.depth-1)
  let (x,y) ← capture q
  let w ← Child.enter p b q
  guard (w.data.host.calls.room == b.depth-2 && (store w).locals[0]? == some (number x .I64) &&
    (store w).locals[3]? == some (number y .U64))
  return w

structure Captured (q : Start) (x y : Int) : Prop where
  mutex : q.aux 1 = some (.shared (.mutex 1))
  counter : q.aux 2 = some (.shared (.atomic 2))
  call : workerCall q = true
  vacant : clearAfterArgs q.aux = true
  socket : 0 < x ∧ Raw.Data.inRange .I64 x = true
  waiter : y = 0 ∨ y = 1
  locals : (store q).locals = (Child.scalars x y).locals

theorem captured {x y : Int} (ok : capture q = some (x,y)) : Captured q x y := by
  unfold capture at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,⟨⟨⟨⟨⟨shape,spare⟩,pos⟩,range⟩,id⟩,slots⟩,rfl,rfl⟩ := ok
  exact ⟨by assumption,by assumption,shape,spare,⟨pos,range⟩,id,slots⟩

structure Activated (p : Schema.Program) (b : Raw.Budget) (q v : Start) : Prop where
  fresh : q.ctrl.live.fid = 14 ∧ q.ctrl.ticks = 0
  depth : q.data.host.calls.room = b.depth-1 ∧ v.data.host.calls.room = b.depth-2
  replay : Child.enter p b q = some v
  transfer : ∃ x y, Captured q x y ∧ (store v).locals[0]? = some (number x .I64) ∧
    (store v).locals[3]? = some (number y .U64)
  handles : v.aux 1 = some (.shared (.mutex 1)) ∧ v.aux 2 = some (.shared (.atomic 2))
  valid : InWorker v ∧ v.ctrl.ticks = 1 ∧ 1 ≤ b.steps

theorem activated (ok : activate p b q = some v) : Activated p b q v := by
  simp only [activate,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨ready,inRoom⟩,x,y,h,_,ran,_,⟨⟨outRoom,socket⟩,waiter⟩,rfl⟩ := ok
  have got := captured h
  exact ⟨ready,⟨inRoom,outRoom⟩,ran,⟨x,y,got,socket,waiter⟩,
    Coverage.Clock.enteredHandles got.call got.mutex got.counter ran,child ran⟩

#print axioms captured
#print axioms activated

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
