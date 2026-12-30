import HostMixedPollingRun
import HostMixedPollingChild

/-! A checked source and the unused ordinary option slot suffice
    for a real send. The actual clone budget is exactly five ticks. -/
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

def production (p : Schema.Program) :=
  returns p && EchoShared.check p && EchoStart.verify p

theorem Snapshot.send (h : Snapshot p f body l fd cap v status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ops : Tail f l hi lo) (ok : production p = true)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (blank : (store v).locals[35]? = some empty)
    (paid : v.ctrl.ticks+5 ≤ b.steps) :
    ∃ child, Listener.Configured.send p b worker v = some (offeredAt v body l,child) := by
  obtain ⟨both,verified⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ret,shared⟩ := Bool.and_eq_true_iff.mp both
  have launch := h.executed (window layout loop shared) (Bool.and_eq_true_iff.mp ret).1 paid
  obtain ⟨copy,pc,clear⟩ := h.passed loop ops
  let u := offeredAt v body l
  have free : hole u 35 = true := by
    change ((store v).locals[35]? == some empty && (v.aux 35).isNone) = true
    rw [blank,h.frame.held]
    rfl
  have ticks : u.ctrl.ticks = v.ctrl.ticks+5 := rfl
  obtain ⟨child,w,ran⟩ := h.startWorker verified space u
  refine ⟨child,?_⟩
  change Mutex.Accept.route p b v EchoShared.launch = some u at launch
  simp only [Listener.Configured.send,copy,pc,clear,launch,free,ticks,beq_self_eq_true,
    decide_eq_true paid,Bool.and_self,guard,ite_true,Option.bind_eq_bind,Option.bind_some,
    h.slots,h.prepare shared]
  change (Relay.run p (Relay.request installedCells status (waiter cap)) 4 7
    (Relay.echo installedCells status (waiter cap)) worker u >>= fun pair =>
      some (u,pair.1)) = some (u,child)
  rw [ran]
  rfl

#print axioms Snapshot.send
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
