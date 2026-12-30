import HostMixedPollingReturned

/-! Recover the parent frame, initialized count, worker socket
    and wake tag from the concrete path through site 49. -/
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

structure Snapshot (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap : Nat) (v : Mutex.Start) (status : Int) : Prop where
  frame : Frame p f v
  live : Local p f (store v) fd cap
  cursor : v.ctrl = Capacity.cursor l.body 10 (spine body l) v.ctrl.ticks
  count : (store v).locals[22]? = some (number 1 .U64)
  parent : (store v).locals[21]? = some (number (waiter cap) .U64)
  socket : (store v).locals[27]? = some (number status .I64)
  signed : Raw.Data.inRange .I64 status = true
  positive : 0 < status

theorem Arrived.snapshot (h : Arrived p f body l fd cap v status)
    (src : Script p f l mark) (ops : Tail f l hi lo) :
    Snapshot p f body l fd cap v status := by
  obtain ⟨a,s,n,base,live,rfl,pos,rfl⟩ := h
  obtain ⟨_,valid,_,_,slot,_⟩ := slots (next live src).2.2.1 src a
  obtain ⟨_,bump,last,_,_,count⟩ := changes valid ops
  refine ⟨⟨⟨base.caller.fn,base.caller.active,base.caller.views⟩,base.saved,base.back,base.held⟩,
    last,rfl,count,?_,socketSlot slot,EchoParent.signed _ _,pos⟩
  exact (putOther (by decide : 22 ≠ 21)).trans bump.parent

theorem Snapshot.slots (h : Snapshot p f body l fd cap v status) :
    parentSlots v = some (Worker.Joint.Single.cells.parent status (waiter cap)) := by
  simp only [parentSlots,h.socket,h.parent,number,Mutex.attach,h.frame.held]
  rfl

theorem Snapshot.data (h : Snapshot p f body l fd cap v status) :
    Calls.shape p v.data.host.calls = true ∧ vacant v.data = true :=
  h.frame.valid h.live v.ctrl

theorem Snapshot.passed (h : Snapshot p f body l fd cap v status)
    (loop : Raw.Retry.listener body = some l) (ops : Tail f l hi lo) :
    sharedCopy v = true ∧ atLoop v 10 v.ctrl.ticks = true ∧ vacant v.data = true := by
  have site : l.site = 32 := by
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  obtain ⟨_,last⟩ := ops.shared
  refine ⟨?_,?_,h.data.2⟩
  · unfold sharedCopy
    rw [h.cursor]
    simp only [Capacity.cursor,Raw.machine,Raw.advance,last]
    rfl
  · unfold atLoop
    rw [h.cursor,h.frame.caller.active,h.frame.saved,h.frame.caller.views,h.frame.back]
    simp [Capacity.cursor,spine,site]

#print axioms Arrived.snapshot
#print axioms Snapshot.slots
#print axioms Snapshot.data
#print axioms Snapshot.passed
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
