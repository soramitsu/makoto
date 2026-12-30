import HostMixedPollingRecurring
import HostMixedPollingTrace

/-! The first concrete launch gives both forms of resumed
    parent the late clock and the slots needed by the next round. -/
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

open Listener.Configured Listener.Configured.Reply
variable {d : Again.Increment} {lim cost budget : Raw.Budget} {prior : Int}

variable {out : Outcome} {s₀ : Mutex.Table}

structure Repeatable (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (v : Mutex.Start) : Prop where
  next : Next p f body l fd cap total v
  free : Spare v
  late : 38 ≤ v.ctrl.ticks

theorem Trace.repeatable (trace : Trace p level minimum slice worker t w u status out)
    (continued : Continued p f body l fd cap t w u out)
    (arrived : Arrived p f body l fd cap w status)
    (src : Script p f l mark) (ops : Tail f l hi lo)
    (closeOK : closing p = true) (blank : Blank (store w)) (late : 38 ≤ w.ctrl.ticks) :
    Repeatable p f body l fd cap 1 out.back ∧ Repeatable p f body l fd cap 1 out.yes := by
  have spare := arrived.spare src ops blank
  have input := (arrived.snapshot src ops).inspect closeOK blank
  have ready := Refusal.prepared trace.sent input trace.refused
  have left := spare.declined trace.sent trace.refused ready trace.request trace.rejoin
  have right := spare.granted trace.sent trace.granted
  have launch := (Listener.Configured.sent trace.sent).elapsed
  have no := trace.refused.paid
  have yes := trace.granted.paid
  have paid := trace.request.spent
  have final := trace.rejoin.ticks
  exact ⟨⟨continued.single,left,by omega⟩,⟨continued.shared,right,by omega⟩⟩

theorem Trace.afterRetries (trace : Trace p level minimum slice worker t w u (answer v fd) out)
    (continued : Continued p f body l fd cap t w u out)
    (arrived : Arrived p f body l fd cap w (answer v fd))
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (closeOK : closing p = true) (wide : 14 ≤ slice)
    (root : Stable p f body l fd cap level minimum slice a)
    {initial : Mutex.Table} (late : 38 ≤ a.ctrl.ticks)
    (chain : Response.Retry p level minimum slice initial a n s₀ v)
    (hit : Response.attempt p level minimum slice v = some (false,w,answer v fd)) :
    Repeatable p f body l fd cap 1 out.back ∧ Repeatable p f body l fd cap 1 out.yes := by
  have blank := (stableAlong root loop src ops wide chain _ _ _ hit).1
  have after : 38 ≤ v.ctrl.ticks := by
    clear hit blank trace arrived
    induction chain with
    | first => exact late
    | more _ ran ih =>
      have step := (Listener.Configured.received ran).time.1
      omega
  exact trace.repeatable continued arrived src ops closeOK blank (Response.socket after hit).1

#print axioms Trace.repeatable
#print axioms Trace.afterRetries
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
