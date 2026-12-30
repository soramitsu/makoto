import HostMixedPollingAll
import HostMixedFirstReturned

/-! The actual accept path supplies the two checked switches
    at return and leaves all auxiliary option slots free. -/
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

def returns (p : Schema.Program) :=
  Listener.Configured.Reply.checked p && (p.fns[10]?.any fun f =>
    f.body.any fun body => (Raw.Retry.listener body).any fun l =>
      (Listener.Configured.Reply.decode l.body).isSome)

theorem Arrived.held (h : Arrived p f body l fd cap v status) : v.aux = Mutex.Accept.fixed := by
  obtain ⟨a,s,n,caller,_,_,_,rfl⟩ := h
  exact caller.held

theorem Arrived.free (h : Arrived p f body l fd cap v status) :
    EchoDetach.Free (Listener.Configured.frame v) := by
  unfold Listener.Configured.frame
  rw [h.held]
  exact ⟨rfl,rfl,rfl,rfl,.inl rfl⟩

theorem Arrived.source (h : Arrived p f body l fd cap v status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ok : returns p = true) : Listener.Configured.Reply.source v = true := by
  obtain ⟨a,s,n,_,_,_,_,rfl⟩ := h
  simp only [returns,layout.fn,Option.any_some,layout.program,loop,Bool.and_eq_true] at ok
  exact ok.2

theorem Arrived.offered (h : Arrived p f body l fd cap v status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ok : returns p = true) (wide : 4 ≤ slice)
    (hit : send p ⟨v.ctrl.ticks+5,level⟩ worker v = some (u,child))
    (fallback : Mutex.Machine) (t : Mutex.Table) :
    let m := FirstPair.machineAt p level minimum slice worker base b o
    let returned := fun j => Listener.Configured.Reply.Resumed p
      (time level minimum slice (Mutex.Accept.back u j)) u j
    ∃ no yes, returned none no ∧ returned (some t.tasks.next) yes ∧
      (Response.offered p level worker fallback m t v ↔ FirstPair.successors m t u child no yes) :=
  FirstPair.offered hit (Bool.and_eq_true_iff.mp ok).1 (h.source layout loop ok)
    h.free wide fallback t

#print axioms Arrived.held
#print axioms Arrived.free
#print axioms Arrived.source
#print axioms Arrived.offered
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
