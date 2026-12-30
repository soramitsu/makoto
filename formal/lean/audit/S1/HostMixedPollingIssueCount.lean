import HostMixedPollingSpare

/-! The retained option error does not alter the active caller
    layout, the checked shared copy or the captured socket. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {v w child : Mutex.Start} {status : Int} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

variable {total : Nat} {rights : S1.Frame} {flag : Bool}

namespace WaitingFork

structure Actual (p : Schema.Program) (f : Func) (v : Mutex.Start) : Prop where
  caller : EchoParent.Caller p f v.data.host.calls
  saved : v.data.host.calls.saved = []
  back : v.data.host.calls.live.back = []

theorem actual (h : WaitingFork p f body l fd cap total v status) : Actual p f v :=
  ⟨h.base.caller,h.base.saved,h.base.back⟩

theorem data (h : WaitingFork p f body l fd cap total v status) :
    Calls.shape p v.data.host.calls = true ∧ vacant v.data = true :=
  h.base.valid h.live.toLocal v.ctrl

theorem free (h : WaitingFork p f body l fd cap total v status) :
    EchoDetach.Free (Listener.Configured.frame v) := by
  unfold Listener.Configured.frame
  rcases h.held with fixed | denied
  · rw [fixed]
    exact ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  rw [denied]
  exact ⟨rfl,rfl,rfl,rfl,.inr rfl⟩

theorem slots (h : WaitingFork p f body l fd cap total v status) :
    parentSlots v = some (Mutex.attach v status (waiter cap)) := by
  simp only [parentSlots,h.socket,h.live.parent,number]
  rfl

theorem passed (h : WaitingFork p f body l fd cap total v status)
    (loop : Raw.Retry.listener body = some l) (ops : Tail f l hi lo) :
    sharedCopy v = true ∧ atLoop v 10 v.ctrl.ticks = true ∧ vacant v.data = true := by
  have site : l.site = 32 := by
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  obtain ⟨_,last⟩ := ops.shared
  refine ⟨?_,?_,h.data.2⟩
  · unfold sharedCopy
    rw [h.ctrl]
    simp only [Capacity.cursor,Raw.machine,Raw.advance,last]
    rfl
  · unfold atLoop
    rw [h.ctrl,h.actual.caller.active,h.actual.saved,h.actual.caller.views,h.actual.back]
    simp [Capacity.cursor,spine,site]


#print axioms actual
#print axioms data
#print axioms free
#print axioms slots
#print axioms passed
end WaitingFork
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
