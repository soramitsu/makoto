import HostMixedShutdownFinish
import HostMixedShutdownRetry

/-! Identify the atomic load, test and final return on the service driver. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
open Mutex.Accept
open Listener.Positive
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {p : Schema.Program} {f : Schema.Func} {body : Raw.Block} {fd x : Int}
    {cap total n i : Nat} {b : Raw.Budget} {s : Store} {v w a : Mutex.Start}

variable {z : Spans}

open Offset.Alone
open Listener.Configured (time loopTop)
variable {level minimum slice : Nat} {worker caller : Raw.Budget} {o : Heap.Oracle}
    {base : Mutex.Machine} {act : Mutex.Act}

structure Site (v : Mutex.Start) (i : Nat) : Prop where
  fid : v.ctrl.live.fid = 10
  index : Again.atPC v = i
  current : Constructor.current v = none
  ordinary : sharedCopy v = false
  loop : loopTop v = false

theorem Site.dispatch (h : Site v i) (late : 38 ≤ v.ctrl.ticks) (other : i ≠ 25)
    (hit : Listener.Configured.shutdown p (time level minimum slice v) v = some act)
    (worker : Raw.Budget) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    (FirstPair.machineAt p level minimum slice worker base caller o).dispatch v = act := by
  have away : Raw.Full.place Raw.machine v.ctrl.live.stack ≠ 25 := fun eq => other (h.index.symm.trans eq)
  have ready : Response.Waiting p level v :=
    ⟨h.current,h.ordinary,Response.away away,late⟩
  have skip : Response.attempt p level minimum slice v = none := by
    simp [Response.attempt,Listener.Configured.receive,Listener.Configured.eligible,
      h.loop,away,guard]
  have step := ready.dispatch (m := OptionStep.returning p level minimum slice worker base)
    (worker := worker) (minimum := minimum) (slice := slice) (b := caller) (o := o)
  rw [skip] at step
  refine step.trans ?_
  change (OptionStep.returning p level minimum slice worker base).dispatch v = _
  simp [OptionStep.returning,Listener.Configured.finishAt,h.fid,hit]

theorem Ready.dispatch (h : Ready p f body z v fd cap total) (late : 38 ≤ v.ctrl.ticks)
    (hit : Listener.Positive.load p (time level minimum slice v) v = some act)
    (worker : Raw.Budget) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    (FirstPair.machineAt p level minimum slice worker base caller o).dispatch v = act := by
  have site : Site v 68 := by
    constructor
    · rw [h.ctrl]; rfl
    · rw [Again.atPC,h.ctrl]; rfl
    · rw [Constructor.current,h.ctrl]; rfl
    · rw [sharedCopy,h.ctrl]; rfl
    · rw [loopTop,h.ctrl]; rfl
  apply site.dispatch late (by decide) _ worker base caller o
  rw [Listener.Configured.shutdown,site.index]
  exact hit

theorem Loaded.dispatch (h : Loaded p f body z v fd cap total x) (late : 38 ≤ v.ctrl.ticks)
    {done : Bool}
    (hit : Listener.Positive.compareAt p (time level minimum slice v) v = some (done,w))
    (worker : Raw.Budget) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    (FirstPair.machineAt p level minimum slice worker base caller o).dispatch v = .next w := by
  have site : Site v 69 := by
    constructor
    · rw [h.ctrl]; rfl
    · rw [Again.atPC,h.ctrl]; rfl
    · rw [Constructor.current,h.ctrl]; rfl
    · rw [sharedCopy,h.ctrl]; rfl
    · rw [loopTop,h.ctrl]; rfl
  apply site.dispatch late (by decide) _ worker base caller o
  simp [Listener.Configured.shutdown,site.index,hit]

theorem Choice.dispatch (h : Choice p f body z v fd cap total true)
    (late : 38 ≤ v.ctrl.ticks)
    (hit : Listener.Positive.finish p (time level minimum slice v) v = some act)
    (worker : Raw.Budget) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    (FirstPair.machineAt p level minimum slice worker base caller o).dispatch v = act := by
  have site : Site v 71 := by
    constructor
    · rw [h.ctrl]; rfl
    · rw [Again.atPC,h.ctrl]; rfl
    · rw [Constructor.current,h.ctrl]; rfl
    · rw [sharedCopy,h.ctrl]; rfl
    · rw [loopTop,h.ctrl]; rfl
  apply site.dispatch late (by decide) _ worker base caller o
  rw [Listener.Configured.shutdown,site.index]
  exact hit

#print axioms Ready.dispatch
#print axioms Loaded.dispatch
#print axioms Choice.dispatch
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
