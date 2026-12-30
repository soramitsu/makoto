import HostMixedPollingCloseCount
import HostMixedPollingRetainCount

/-! On grant the parent re-enters its original polling loop
    with both the updated count and any prior refusal record. -/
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

open Listener.Configured.Reply (Resumed)
variable {lim : Raw.Budget} {task : Post.Task}

theorem source (h : WaitingFork p f body l fd cap total v status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ok : returns p = true) : Listener.Configured.Reply.source v = true := by
  simp only [returns,layout.fn,Option.any_some,layout.program,loop,Bool.and_eq_true] at ok
  unfold Listener.Configured.Reply.source
  rw [h.ctrl]
  exact ok.2

theorem control (h : WaitingFork p f body l fd cap total v status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ok : returns p = true) (res : Resumed p lim (offeredAt v body l) task w) :
    ∃ m, Listener.Configured.Reply.Tail l.body l ⟨body,22⟩ m ∧
      w.ctrl = Listener.Configured.Reply.destination l.body l ⟨body,22⟩ m task (v.ctrl.ticks+9) := by
  have checks := (Bool.and_eq_true_iff.mp ok).1
  simp only [returns,layout.fn,Option.any_some,layout.program,loop,Bool.and_eq_true,
    Option.isSome_iff_exists] at ok
  obtain ⟨_,m,read⟩ := ok
  have label : l.site = 32 := by
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  have shape := Listener.Configured.Reply.decoded (outer := ⟨body,22⟩) read label rfl
  let u := offeredAt v body l
  have cursor : u.ctrl = Listener.Configured.Reply.cursor l.body l ⟨body,22⟩ 15 u.ctrl.ticks := rfl
  have free : EchoDetach.Free (Listener.Configured.frame u) := h.free
  have paid : u.ctrl.ticks+4 ≤ lim.steps := by rw [← res.paid]; exact res.reply.paid
  have ran := Listener.Configured.Reply.resultAt shape checks cursor free paid task
  exact ⟨m,shape,congrArg Node.ctrl (Prod.mk.inj (Option.some.inj (res.result.symm.trans ran))).2⟩

theorem granted {id : Tasks.TaskId} (h : WaitingFork p f body l fd cap total v status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ok : returns p = true) (spare : Spare v)
    (hit : Listener.Configured.send p b worker v = some (offeredAt v body l,child))
    (res : Resumed p lim (offeredAt v body l) (some id) w) :
    Next p f body l fd cap total w ∧ Spare w := by
  obtain ⟨_,_,ctrl⟩ := h.control layout loop ok res
  have data : w.data = v.data := res.state
  have aux : w.aux = v.aux := res.granted.2
  refine ⟨⟨by rw [ctrl]; rfl,?_,?_,by rw [aux]; exact h.held⟩,spare.granted hit res⟩
  · refine ⟨⟨h.actual.caller.fn,?_,?_⟩,?_,?_,rfl⟩
    all_goals simp only [data]
    · exact h.actual.caller.active
    · exact h.actual.caller.views
    · exact h.actual.saved
    · exact h.actual.back
  unfold store
  rw [data]
  exact h.live

#print axioms source
#print axioms control
#print axioms granted
end WaitingFork
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
