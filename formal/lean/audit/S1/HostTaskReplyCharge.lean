import HostTaskReplyPath

/-! The next ordinary position contains the failed-spawn increment.
    The checked input supplies a live atomic handle and a pair of
    receipt destinations. Request the word from the scheduler. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
open Schema Raw.Full Mutex.Accept
open Mutex (Start)
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b worker : Raw.Budget} {q u c v : Start}
    {body : Raw.Block} {l : Raw.Loop} {outer : Raw.Window} {i n k : Nat}
    {j : Post.Task} {ops : List EchoShared.Op} {op : EchoShared.Op}
    {xs : List Nat} {level minimum slice : Nat}

namespace Refusal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Raw.Full.Goal
variable {f g : Func} {x : Int} {a : Mem} {m : Marks} {s : Store} {t : Host.State}

def payment (body : Raw.Block) (l : Raw.Loop) (outer : Raw.Window) (m : Marks)
    (v : Start) (x : Int) : Again.Increment :=
  ⟨afterClose body l outer m v x,during body l outer m 3 (v.ctrl.ticks+3)⟩

theorem addStep (h : Prepared p f v x) (paid : v.ctrl.ticks+3 ≤ b.steps)
    (body : Raw.Block) (l : Raw.Loop) (outer : Raw.Window) (m : Marks) :
    Raw.step Raw.machine p b {} (afterClose body l outer m v x).ctrl =
      ⟨.next,.running,(payment body l outer m v x).after⟩ := by
  obtain ⟨g,idx,leaf⟩ := addLeaf h.counter
  let add : Stmt := ⟨.Call (some 42) (.Fn 21)
    [.Shared ⟨17,[.Deref]⟩,.Value (.Const (.Int "1" .U64))] [],63,m.add⟩
  have flat : Raw.plan p {} add = .next := by
    simp only [add,Raw.plan,Raw.invoke,idx,leaf]
    rfl
  exact linear (body := failure m) (i := 2) (stmt := add) (n := v.ctrl.ticks+2)
    rfl paid flat (cursor body l outer 17 v.ctrl.ticks).live.stack

theorem charge (h : Prepared p f v x) (pos : v.ctrl = pending body l outer m n)
    (paid : v.ctrl.ticks+3 ≤ b.steps) :
    Cycle.recharge p b v = some (payment body l outer m v x) := by
  have time : v.ctrl.ticks = n := by rw [pos];rfl
  have done := ordinary (b := b) h pos (by omega)
  let r := afterClose body l outer m v x
  have held : r.aux 17 = some (.shared (.atomic 2)) := h.held
  have free : Cycle.vacantWord r = true := (untouched h).2.2.2
  have step := addStep h paid body l outer m
  unfold r at held free
  simp only [Cycle.recharge,done,held,h.counter,free,Option.bind_eq_bind,Option.bind_some,
    Bool.and_self,guard,ite_true,Option.pure_def]
  change (do
    let e := Raw.step Raw.machine p b {} r.ctrl
    guard (e.status == Raw.Status.running && e.state.ticks == r.ctrl.ticks+1)
    return (⟨r,e.state⟩ : Again.Increment) : Option Again.Increment) = _
  unfold r
  have exactCost : (payment body l outer m v x).after.ticks =
      (afterClose body l outer m v x).ctrl.ticks + 1 := rfl
  rw [step]
  simp only [exactCost,beq_self_eq_true]
  rfl

theorem deny (h : Prepared p f v x) (pos : v.ctrl = pending body l outer m n)
    (err : v.aux 38 = some (.record 3 [])) (paid : v.ctrl.ticks+3 ≤ b.steps) :
    denied p b v = some (payment body l outer m v x) := by
  let d := payment body l outer m v x
  have fid : v.ctrl.live.fid = 10 := by rw [pos];rfl
  have done : Post.finished none v.ctrl = true := by rw [pos];rfl
  have ticks : d.after.ticks = v.ctrl.ticks + 3 := rfl
  have hist : d.here.data.host.world.history.length = v.data.host.world.history.length+1 :=
    history v.data x
  unfold d at ticks hist
  simp only [denied,fid,done,err,charge h pos paid,ticks,hist,decide_eq_true paid,
    beq_self_eq_true,Bool.and_self,guard,ite_true,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]

#print axioms addStep
#print axioms charge
#print axioms deny
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
