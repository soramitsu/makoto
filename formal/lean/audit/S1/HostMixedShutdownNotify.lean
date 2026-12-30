import HostMixedShutdownDriver

/-! A blocked park cannot advance on its own. Actual notifications and cancellation restore a ready parent. -/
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

structure Retake (p : Schema.Program) (b : Raw.Budget) (f : Func) (body : Raw.Block) (z : Spans)
    (v w : Mutex.Start) (fd : Int) (cap total : Nat) (value : Raw.Full.Value) : Prop where
  awake : Listener.Positive.awake p b v value = some w
  ready : Ready p f body z w fd cap total
  elapsed : w.ctrl.ticks = v.ctrl.ticks+3
  held : w.aux = v.aux

structure Pending (p : Schema.Program) (b : Raw.Budget) (f : Func) (body : Raw.Block) (z : Spans)
    (v : Mutex.Start) (fd : Int) (cap total : Nat) : Prop where
  site : Again.atPC v = 72
  switch : Listener.Positive.park p b v = some (atPC body z 4 (v.ctrl.ticks+1))
  wait : ∀ now, Listener.Positive.sleep p b v now (Listener.Positive.status (.park false)) =
    some (Listener.Positive.status .waiting,none)
  blocked : Listener.Positive.wake p b v (Listener.Positive.status .waiting) = none
  retry : ∃ w, Retake p b f body z v w fd cap total codes.ok
  cancel : ∃ w, Retake p b f body z v w fd cap total codes.cancelled

theorem Choice.pending (h : Choice p f body z v fd cap total false) (src : Layout p f body z)
    (time : v.ctrl.ticks + 3 ≤ b.steps) :
    Pending p b f body z v fd cap total := by
  have switch := h.park src (by omega : v.ctrl.ticks < b.steps)
  obtain ⟨w,good,ready,elapsed,held⟩ := h.retry src time (Or.inl rfl)
  obtain ⟨u,stop,again,cost,same⟩ := h.retry src time (Or.inr rfl)
  exact ⟨by rw [Again.atPC,h.ctrl]; rfl,switch,fun now => (sleeps switch now).1,
    (sleeps switch 0).2,⟨w,good,ready,elapsed,held⟩,⟨u,stop,again,cost,same⟩⟩

theorem Pending.notified (h : Pending p b f body z v fd cap total) :
    let parked := Listener.Positive.status (.park false)
    let waiting := Listener.Positive.status .waiting
    let running := Listener.Positive.status (.load false)
    ∃ w u, Retake p b f body z v w fd cap total codes.ok ∧
      Retake p b f body z v u fd cap total codes.cancelled ∧
      (∀ now, Listener.Positive.sleep p b v now (Cooperative.unpark codes parked) =
        some (running,some w)) ∧
      Listener.Positive.wake p b v (Cooperative.unpark codes waiting) = some (running,w) ∧
      Listener.Positive.wake p b v (Cooperative.unpark codes (Cooperative.unpark codes waiting)) =
        some (Listener.Positive.status (.load true),w) ∧
      Listener.Positive.wake p b v (Cooperative.cancel codes waiting) =
        some ({running with cancelled := true},u) := by
  obtain ⟨w,ok⟩ := h.retry
  obtain ⟨u,stop⟩ := h.cancel
  exact ⟨w,u,ok,stop,fun now => Listener.Positive.early h.switch now ok.awake,
    (signalled ok.awake).1,(signalled ok.awake).2,Listener.Positive.cancelled stop.awake⟩

#print axioms Choice.pending
#print axioms Pending.notified
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
