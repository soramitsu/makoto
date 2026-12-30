import HostMixedPollingResumeCount

/-! When the worker is refused, the actual new socket is closed
    and the reply word is saved. A previous error record can stay. -/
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
open Listener.Configured.Reply.Refusal (Requested Rejoined)
variable {lim cost budget : Raw.Budget} {d : Again.Increment} {prior : Int}

theorem declined (h : WaitingFork p f body l fd cap total v status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ok : returns p = true) (closeOK : closing p = true) (spare : Spare v)
    (hit : Listener.Configured.send p b worker v = some (offeredAt v body l,child))
    (res : Resumed p lim (offeredAt v body l) none a)
    (call : Requested p cost a status d) (last : Rejoined p budget d prior w)
    (word : Raw.Data.inRange .U64 prior = true) : Next p f body l fd cap total w ∧ Spare w := by
  obtain ⟨m,shape,ctrl⟩ := h.control layout loop ok res
  have state : a.data = v.data := res.state
  have aux : a.aux = setSlot Mutex.Accept.fixed 38 (some (.record 3 [])) := by
    rw [res.slots]
    change setSlot v.aux 38 (some (.record 3 [])) = _
    rcases h.held with held | held
    · rw [held]
    rw [held]
    funext i
    by_cases same : i = 38 <;> simp [setSlot,same]
  have ready := Listener.Configured.Reply.Refusal.prepared hit (h.inspect closeOK spare) res
  have live : Count p f (store a) fd cap total := by
    unfold store
    rw [state]
    exact h.live
  have dest : Listener.Configured.Reply.Refusal.slots f = true := by
    simp only [closing,h.actual.caller.fn,Option.any_some,Bool.and_eq_true] at closeOK
    exact closeOK.2.2
  refine ⟨⟨?_,?_,live.retained ready call last dest word,.inr ?_⟩,
    spare.declined hit res ready call last⟩
  · have pos : a.ctrl = Listener.Configured.Reply.pending l.body l ⟨body,22⟩ m
        (v.ctrl.ticks+9) := ctrl
    have paid : a.ctrl.ticks+3 ≤ cost.steps := by
      rw [← call.spent]
      exact (Listener.Configured.charged call.check).2.2.2.2.2.1
    have check := Listener.Configured.Reply.Refusal.deny ready pos res.refused.2 paid
    have which := Option.some.inj (call.check.symm.trans check)
    have room : d.after.ticks+1 ≤ budget.steps := by
      rw [← last.ticks]
      exact (Listener.Configured.recorded last.check).2.2.2.2.2.2
    have first : a.aux 37 = none := by rw [aux]; rfl
    have endAt := Listener.Configured.Reply.Refusal.resume ready call shape which first dest word room
    rw [Option.some.inj (last.check.symm.trans endAt)]
    rfl
  · refine ⟨⟨h.actual.caller.fn,?_,?_⟩,?_,?_,rfl⟩
    all_goals simp only [last.data,call.data,state]
    · exact h.actual.caller.active
    · exact h.actual.caller.views
    · exact h.actual.saved
    · exact h.actual.back
  rw [last.slots,call.path.closed.same,aux]

#print axioms declined
end WaitingFork
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
