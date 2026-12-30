import HostMixedPollingArrivalCount

/-! At a resumed header the stopping decision is determined by
    the actual counter. Zero is unbounded. A nonzero limit is
    reached precisely when the unsigned count is at least that limit. -/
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

variable {total : Nat}

theorem Next.running (h : Next p f body l fd cap total v) (site : l.site = 32) :
    Listener.Positive.active v = true ∧ Listener.header v = true := by
  have clear : vacant v.data = true := by
    change ((store v).locals[12]? == some Raw.Full.empty &&
      (store v).locals[17]? == some Raw.Full.empty) = true
    simp [h.live.mutex,h.live.counter]
  have calls : v.data.host.calls.live.fid = 10 := h.base.caller.active
  have saved : v.data.host.calls.saved = [] := h.base.saved
  have back : v.data.host.calls.live.back = [] := h.base.back
  have views : v.data.host.calls.live.views = [] := h.base.caller.views
  have ctrl := congrArg Raw.Config.live h.ctrl
  have stack := congrArg Raw.Config.saved h.ctrl
  simp [Listener.Positive.active,Listener.header,calls,saved,back,views,clear,ctrl,stack,loopAt,state,site]

theorem Next.boundary (h : Next p f body l fd cap total v) (ops : Tail f l hi lo) :
    Listener.Positive.reached v = if 0 < cap ∧ cap ≤ total then
      some ⟨cap,total,fd⟩ else none := by
  have word := h.live.signedCount ops
  rw [Raw.Full.rangeEq] at word
  change 0 ≤ (total : Int) ∧ (total : Int) < 2^64 at word
  have current := h.live.count
  have socket := h.live.listener
  have tag := h.live.parent
  have quota := h.live.limit
  by_cases ready : 0 < cap ∧ cap ≤ total
  · have pos : 0 < (cap : Int) ∧ (cap : Int) < 2^64 := by omega
    have count : (cap : Int) ≤ total ∧ (total : Int) < 2^64 ∧ 0 ≤ fd :=
      ⟨by omega,word.2,h.live.positive⟩
    have paid : Listener.Positive.limit v = some (cap : Int) := by
      simp only [Listener.Positive.limit,quota,number,guard,decide_eq_true_eq,if_pos pos]
      rfl
    simp only [Listener.Positive.reached,paid,Option.bind_eq_bind,Option.bind_some,current,socket,
      tag,waiter,if_neg (show cap ≠ 0 by omega),number,guard,decide_eq_true count,
      h.live.signed,beq_self_eq_true,Bool.and_self,if_pos ready]
    rfl
  simp only [if_neg ready]
  by_cases positive : 0 < (cap : Int) ∧ (cap : Int) < 2^64
  · have no : ¬ (cap : Int) ≤ total := by omega
    have paid : Listener.Positive.limit v = some (cap : Int) := by
      simp only [Listener.Positive.limit,quota,number,guard,decide_eq_true_eq,if_pos positive]
      rfl
    have neg : ¬ ((cap : Int) ≤ total ∧ (total : Int) < 2^64 ∧ 0 ≤ fd) := fun h => no h.1
    simp only [Listener.Positive.reached,paid,Option.bind_eq_bind,Option.bind_some,current,socket,
      number,guard,decide_eq_false neg,Bool.false_and]
    rfl
  simp only [Listener.Positive.reached,Listener.Positive.limit,quota,number,guard,decide_eq_true_eq,if_neg positive,
    Option.bind_eq_bind] <;> rfl

#print axioms Next.running
#print axioms Next.boundary
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
