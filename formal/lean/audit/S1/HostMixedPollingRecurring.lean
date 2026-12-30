import HostMixedPollingRoundCount

/-! One complete open-capacity polling round on the installed
    service. This covers repeated errors and every permitted fork response. -/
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

theorem Next.waiting (h : Next p f body l fd cap total v)
    (loop : Raw.Retry.listener body = some l) (late : 38 ≤ v.ctrl.ticks) :
    Response.Waiting p level v := by
  have site : l.site = 32 := by
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  refine ⟨?_,?_,Response.away ?_,late⟩
  · unfold Constructor.current
    rw [h.ctrl]
    rfl
  · unfold sharedCopy
    rw [h.ctrl]
    rfl
  rw [h.ctrl]
  simp [loopAt,state,Raw.Full.place,site]

theorem Next.round (h : Next p f body l fd cap total v)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo)
    (ok : production p = true) (closeOK : closing p = true)
    (spare : Spare v) (late : 38 ≤ v.ctrl.ticks) (openCap : cap = 0 ∨ total < cap)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (wide : 14 ≤ slice)
    (level minimum : Nat) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    ∃ w, m.dispatch v = .next w ∧ w.aux = v.aux ∧ Spare w ∧
      if answer v fd < 0 then
        w.ctrl.ticks = v.ctrl.ticks+errorCost cap ∧ Next p f body l fd cap total w
      else
        w.ctrl.ticks = v.ctrl.ticks+socketCost cap ∧
        WaitingFork p f body l fd cap (EchoCounter.increment total) w (answer v fd) ∧
        ∃ child, ReturnsAt p f body l fd cap (EchoCounter.increment total) m w child := by
  intro m
  obtain ⟨flag,w,hit,held,result⟩ :=
    h.poll (level := level) (minimum := minimum) loop src ops openCap wide
  have fresh := h.retains loop src ops openCap spare wide hit
  have available := h.waiting (level := level) loop late
  have step := available.dispatch (m := OptionStep.returning p level minimum slice worker base)
    (worker := worker) (minimum := minimum) (slice := slice) (b := caller) (o := o)
  rw [hit] at step
  refine ⟨w,step,held,fresh,?_⟩
  cases flag with
  | true =>
    have failed := (Response.another (level := level) late hit).2
    rw [if_pos failed]
    exact result
  | false =>
    obtain ⟨paid,_,pos⟩ := Response.socket late hit
    rw [if_neg (by omega : ¬ answer v fd < 0)]
    simp only [Bool.false_eq_true,if_false] at result
    obtain ⟨child,_,ran⟩ := result.2.returnsAt layout loop ops ok closeOK fresh paid
      space (by omega : 5 ≤ slice) level minimum base caller o
    exact ⟨result.1,result.2,child,ran⟩

#print axioms Next.waiting
#print axioms Next.round
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
