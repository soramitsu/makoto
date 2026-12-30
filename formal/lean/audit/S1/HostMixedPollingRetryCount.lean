import HostMixedPollingReadCount

/-! A retry after any number of forks retains both the true
    count and the actual auxiliary frame, including a refusal. -/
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

def fixedAt (v : Mutex.Start) := carry v Mutex.Accept.fixed

theorem Next.enter (h : Next p f body l fd cap total v) :
    enterAt (fixedAt v) body l false v.ctrl.ticks (store v) = fixedAt v := by
  have reset : Mutex.movedTo (fixedAt v) v.ctrl (store v) = fixedAt v := rfl
  exact (congrArg (fun c => Mutex.movedTo (fixedAt v) c (store v)) h.ctrl.symm).trans reset

theorem Next.negative (h : Next p f body l fd cap total v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (openCap : cap = 0 ∨ total < cap) (failure : answer v fd < 0)
    (paid : v.ctrl.ticks+errorCost cap ≤ b.steps) :
    ∃ w, Listener.Configured.receive p b v = some (true,w,answer v fd) ∧
      w.ctrl.ticks = v.ctrl.ticks+errorCost cap ∧ w.aux = v.aux ∧ Next p f body l fd cap total w := by
  have ticks : v.ctrl.ticks+due cap+5 = v.ctrl.ticks+errorCost cap := by
    unfold due errorCost
    split <;> omega
  obtain ⟨hit,_,base,live⟩ := Count.errorResult (a := fixedAt v) h.base h.live
    loop src failure openCap (by rw [ticks];exact paid : v.ctrl.ticks+due cap+5 ≤ b.steps) false
  rw [h.enter] at hit
  have found := carryRead hit v.aux
  refine ⟨_,found,ticks,rfl,rfl,?_,live,h.held⟩
  exact ⟨⟨base.caller.fn,base.caller.active,base.caller.views⟩,base.saved,base.back,rfl⟩

theorem Next.retry (h : Next p f body l fd cap total v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (openCap : cap = 0 ∨ total < cap) (failure : answer v fd < 0)
    (wide : 11 ≤ slice) :
    ∃ w, Response.attempt p level minimum slice v = some (true,w,answer v fd) ∧
      w.ctrl.ticks = v.ctrl.ticks+errorCost cap ∧ w.aux = v.aux ∧ Next p f body l fd cap total w := by
  have cost : errorCost cap ≤ slice := by unfold errorCost; split <;> omega
  have paid : v.ctrl.ticks+errorCost cap ≤ (time level minimum slice v).steps :=
    Nat.le_trans (Nat.add_le_add_left cost _) (Nat.le_max_right _ _)
  exact h.negative loop src openCap failure paid

#print axioms Next.enter
#print axioms Next.negative
#print axioms Next.retry
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
