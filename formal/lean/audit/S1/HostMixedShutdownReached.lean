import HostMixedPollingBoundary
import HostMixedPollingReadyClose
import HostMixedShutdownCloseRun

/-! A listener at its positive limit takes eleven ticks to close
    and reach the worker poll. A running listener cannot take
    this transition, even with additional time. -/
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


open Listener.Positive (close reached)

theorem Next.noClose (h : Next p f body l fd cap total v) (ops : Tail f l hi lo)
    (openCap : cap = 0 ∨ total < cap) (b : Raw.Budget) :
    close p b v = none := by
  have skip : Listener.Positive.reached v = none := by rw [h.boundary ops,if_neg (by omega)]
  simp only [close,Option.bind_eq_bind,skip]
  cases guard (Listener.Positive.active v && Listener.header v) (f := Option) <;> rfl

theorem Next.shutdown (h : Next p f body l fd cap total v) (layout : Layout p f body z)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (ok : closeSite p f body = true) (checked : Shutdown.Close.check p = true)
    (room : HostLive.available (store v) 44 = true)
    (met : 0 < cap ∧ cap ≤ total) (paid : v.ctrl.ticks+11 ≤ b.steps) :
    ∃ w, close p b v = some w ∧
      Shutdown.Close.Reached p f body ⟨cap,total,fd⟩ (stopping v body cap) w ∧
      Count p f (store w) fd cap total ∧ w.aux = v.aux ∧ w.ctrl.ticks = v.ctrl.ticks+11 := by
  have site : l.site = 32 := by
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  obtain ⟨active,header⟩ := h.running site
  have ready := h.boundary ops
  rw [if_pos met] at ready
  have leave := h.leave loop src met (by omega : v.ctrl.ticks+7 ≤ b.steps)
  obtain ⟨call,live,_⟩ := h.call src ok room met
  have cut : (stopping v body cap).ctrl.ticks = v.ctrl.ticks+7 := rfl
  obtain ⟨t,w,run,wait,done,final⟩ := Shutdown.Close.runCount layout checked rfl call
    h.live.signed live (by rw [cut]; omega : (stopping v body cap).ctrl.ticks+4 ≤ b.steps)
  have time : w.ctrl.ticks = v.ctrl.ticks+11 := done.time
  have closed : Listener.Positive.closedSlots w ⟨cap,total,fd⟩
      (Listener.Positive.answerAt v ⟨cap,total,fd⟩) = true := done.closed
  refine ⟨w,?_,done,final,done.aux,time⟩
  simp only [close,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq]
  exact ⟨(),⟨active,header⟩,_,ready,_,layout.fn,_,leave,(),⟨call,cut⟩,_,run,_,wait,(),
    ⟨closed,time⟩,rfl⟩

#print axioms Next.noClose
#print axioms Next.shutdown
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
