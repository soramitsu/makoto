import HostMixedShutdownReached
import HostMixedShutdownCloseReady
import HostMixedPollingLateSlotsDispatch

/-! Both restored parents carry the room for the close status.
    An eleven-tick allowance suffices, including when it is taken
    from the rolling service slice. -/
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


variable {wait : Shutdown.Spans}

theorem Ready.stop (h : Ready p f body l fd cap total v) (layout : Layout p f body z)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (ops : Tail f l hi lo) (exit : Shutdown.Layout p f body wait)
    (close : Worker.Joint.Listener.accepts p f = true) (copy : field f 45 (.Int .I64) = true)
    (met : 0 < cap ∧ cap ≤ total) (wide : 11 ≤ slice) (level minimum : Nat) :
    ∃ w, Listener.Positive.close p (time level minimum slice v) v = some w ∧
      Shutdown.Ready p f body wait w fd cap total ∧
      w.aux = v.aux ∧ w.ctrl.ticks = v.ctrl.ticks+11 := by
  have paid : v.ctrl.ticks+11 ≤ (time level minimum slice v).steps := by
    simp only [time,Listener.allowance]
    omega
  obtain ⟨_,index,_⟩ := (Option.any_eq_true ..).mp copy
  have enough := (List.getElem?_eq_some_iff.mp index).choose
  have room := h.slots.available (by omega)
  obtain ⟨w,hit,done,live,rights,elapsed⟩ := h.next.shutdown layout loop src ops
    (Shutdown.Close.site layout.program close) (Shutdown.Close.checked exit layout.fn copy)
    room met paid
  have word := live.signedCount ops
  rw [Raw.Full.rangeEq] at word
  change 0 ≤ (total : Int) ∧ (total : Int) < 2^64 at word
  exact ⟨w,hit,done.ready exit live h.next.held ⟨met.1,met.2,by omega⟩,rights,elapsed⟩

#print axioms Ready.stop
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
