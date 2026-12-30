import HostTaskVariableResume
import HostTaskCycleDriver

/-! Charge a refused worker once. Complete the close on the listener
    tape before issuing the atomic increment. Resume from the value
    actually returned by the scheduler, including repeated refusals. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {q u c : Start} {xs : List Nat} {x : Int} {again : Bool}
    {m : Mutex.Machine} {o : Heap.Oracle}

variable {d : Again.Increment}

def denied (p : Schema.Program) (b : Raw.Budget) (q : Start) :
    Option Again.Increment := do
  guard (q.ctrl.live.fid == 10 && Post.finished none q.ctrl)
  let some (.record 3 []) := q.aux 38 | none
  let d ← Cycle.recharge p b q
  guard (d.after.ticks == q.ctrl.ticks+3 && decide (d.after.ticks ≤ b.steps) &&
    d.here.data.host.world.history.length == q.data.host.world.history.length + 1)
  return d

def countedAt (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Start := do
  guard (q.ctrl.live.fid == 10 && (Constructor.current q).isNone &&
    Again.atPC q == 64 && Cycle.pending q)
  let u ← Again.ordinary b p [64,0,0,32] q
  guard (header u && u.ctrl.ticks == q.ctrl.ticks+1 && decide (u.ctrl.ticks ≤ b.steps))
  return u

theorem charged (hit : denied p b q = some d) :
    q.ctrl.live.fid = 10 ∧ Post.finished none q.ctrl = true ∧
    q.aux 38 = some (.record 3 []) ∧ Cycle.Charge p b q d ∧
    d.after.ticks = q.ctrl.ticks+3 ∧ d.after.ticks ≤ b.steps ∧
    d.here.data.host.world.history.length = q.data.host.world.history.length+1 := by
  simp only [denied,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨_,⟨fid,done⟩,hit⟩ := hit
  split at hit <;> try contradiction
  rename_i saved
  simp only [Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq,
    Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,path,_,⟨⟨time,paid⟩,hist⟩,rfl⟩ := hit
  exact ⟨fid,done,saved,Cycle.charged path,time,paid,hist⟩

theorem recorded (hit : countedAt p b q = some u) :
    Constructor.current q = none ∧ Again.atPC q = 64 ∧ Cycle.pending q = true ∧
    Again.Moved b p [64,0,0,32] q u ∧ header u = true ∧
    u.ctrl.ticks = q.ctrl.ticks+1 ∧ u.ctrl.ticks ≤ b.steps := by
  simp only [countedAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.isNone_iff_eq_none,
    Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,⟨⟨⟨_,no⟩,at64⟩,mark⟩,_,path,_,⟨⟨loop,time⟩,paid⟩,rfl⟩ := hit
  exact ⟨no,at64,mark,Again.moved path,loop,time,paid⟩

theorem noCharge (other : q.ctrl.live.fid ≠ 10) :
    denied p b q = none ∧ countedAt p b q = none := by
  simp [denied,countedAt,other,guard]


#print axioms charged
#print axioms recorded
#print axioms noCharge
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
