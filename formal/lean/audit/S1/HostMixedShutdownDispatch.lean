import HostMixedShutdownReady
import HostMixedShutdownExclusive

/-! The same driver that polls and forks must close the listener
    when its count reaches the limit. The service cannot observe
    an accept along the closing path. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
variable {p : Schema.Program} {f : Schema.Func}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u v w : Mutex.Start} {t s₀ : Mutex.Table} {z : SetupSpans} {base : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop} {cap : Nat}
    {mark : Spans} {hi lo : Schema.Span}

namespace Polling
open EchoParent (onCode doneCode)
open EchoReceive (bitLive)
variable {s : Store} {total : Nat} {tail : Raw.Spine Raw.Window} {xs : List Nat}


open Listener.Configured (finishAt)
variable {wait : Shutdown.Spans}

theorem Next.atLimit (h : Next p f body l fd cap total v)
    (loop : Raw.Retry.listener body = some l) (late : 38 ≤ v.ctrl.ticks)
    (hit : Listener.Positive.close p (time level minimum slice v) v = some w)
    (worker : Raw.Budget) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    (FirstPair.machineAt p level minimum slice worker base caller o).dispatch v = .next w := by
  have ready := h.waiting (level := level) loop late
  have step := ready.dispatch (m := OptionStep.returning p level minimum slice worker base)
    (worker := worker) (minimum := minimum) (slice := slice) (b := caller) (o := o)
  rw [Shutdown.Close.noAccept hit] at step
  refine step.trans ?_
  change (OptionStep.returning p level minimum slice worker base).dispatch v = _
  have parent : v.ctrl.live.fid = 10 := by rw [h.ctrl]; rfl
  have pc : Again.atPC v = 32 := by
    have site : l.site = 32 := by
      unfold Raw.Retry.listener at loop
      split at loop <;> cases loop
      rfl
    unfold Again.atPC
    rw [h.ctrl]
    simp [loopAt,state,Raw.Full.place,site]
  simp [OptionStep.returning,finishAt,parent,Listener.Configured.shutdown,pc,hit]

theorem Ready.dispatchStop (h : Ready p f body l fd cap total v) (layout : Layout p f body z)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (ops : Tail f l hi lo) (exit : Shutdown.Layout p f body wait)
    (close : Worker.Joint.Listener.accepts p f = true) (copy : field f 45 (.Int .I64) = true)
    (met : 0 < cap ∧ cap ≤ total) (wide : 11 ≤ slice) (level minimum : Nat)
    (worker : Raw.Budget) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    ∃ w, m.dispatch v = .next w ∧ Shutdown.Ready p f body wait w fd cap total ∧
      w.aux = v.aux ∧ w.ctrl.ticks = v.ctrl.ticks+11 := by
  obtain ⟨w,hit,out⟩ := h.stop layout loop src ops exit close copy met wide level minimum
  exact ⟨w,h.next.atLimit loop h.late hit worker base caller o,out⟩

#print axioms Next.atLimit
#print axioms Ready.dispatchStop
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
