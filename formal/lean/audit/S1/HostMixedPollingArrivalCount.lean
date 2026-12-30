import HostMixedPollingSocketCount
import HostMixedPollingRetryCount

/-! Carry the count, socket, wake tag and both permitted auxiliary
    frames to the repeated launch site on every successful poll. -/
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

structure WaitingFork (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (v : Mutex.Start) (status : Int) : Prop where
  ctrl : v.ctrl = Capacity.cursor l.body 10 (spine body l) v.ctrl.ticks
  base : Frame p f (fixedAt v)
  live : Count p f (store v) fd cap total
  held : v.aux = Mutex.Accept.fixed ∨
    v.aux = setSlot Mutex.Accept.fixed 38 (some (.record 3 []))
  socket : (store v).locals[27]? = some (number status .I64)
  positive : 0 < status
  signed : Raw.Data.inRange .I64 status = true

theorem Next.positive (h : Next p f body l fd cap total v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (openCap : cap = 0 ∨ total < cap) (good : 0 ≤ answer v fd)
    (paid : v.ctrl.ticks+socketCost cap ≤ b.steps) :
    ∃ w, Listener.Configured.receive p b v = some (false,w,answer v fd) ∧
      w.ctrl.ticks = v.ctrl.ticks+socketCost cap ∧ w.aux = v.aux ∧
        WaitingFork p f body l fd cap (EchoCounter.increment total) w (answer v fd) := by
  have ticks : v.ctrl.ticks+due cap+8 = v.ctrl.ticks+socketCost cap := by
    unfold due socketCost
    split <;> omega
  obtain ⟨hit,_,pos⟩ := Count.socketResult (a := fixedAt v) h.base h.live loop src ops openCap good
    (by rw [ticks];exact paid : v.ctrl.ticks+due cap+8 ≤ b.steps) false
  rw [h.enter] at hit
  have found := carryRead hit v.aux
  obtain ⟨_,valid,_,_,slot,_⟩ := Count.slots (Count.next h.live src).2.2.1 src (fixedAt v)
  have recorded := (valid.changes ops).2.2.1
  refine ⟨_,found,ticks,rfl,rfl,?_,recorded,h.held,
    Count.socketSlot (total := total) slot,pos,EchoParent.signed _ _⟩
  have base := h.base
  exact ⟨⟨base.caller.fn,base.caller.active,base.caller.views⟩,base.saved,base.back,rfl⟩

theorem Next.poll (h : Next p f body l fd cap total v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (openCap : cap = 0 ∨ total < cap) (wide : 14 ≤ slice) :
    ∃ flag w, Response.attempt p level minimum slice v = some (flag,w,answer v fd) ∧
      w.aux = v.aux ∧ (if flag then
        w.ctrl.ticks = v.ctrl.ticks+errorCost cap ∧ Next p f body l fd cap total w
      else
        w.ctrl.ticks = v.ctrl.ticks+socketCost cap ∧
          WaitingFork p f body l fd cap (EchoCounter.increment total) w (answer v fd)) := by
  by_cases failed : answer v fd < 0
  · obtain ⟨w,hit,ticks,aux,after⟩ := h.retry (level := level) (minimum := minimum)
      (slice := slice) loop src openCap failed (by omega)
    exact ⟨true,w,hit,aux,ticks,after⟩
  have cost : socketCost cap ≤ slice := by unfold socketCost; split <;> omega
  have paid : v.ctrl.ticks+socketCost cap ≤ (time level minimum slice v).steps :=
    Nat.le_trans (Nat.add_le_add_left cost _) (Nat.le_max_right _ _)
  obtain ⟨w,hit,ticks,aux,after⟩ := h.positive loop src ops openCap (Int.not_lt.mp failed) paid
  exact ⟨false,w,hit,aux,ticks,after⟩

#print axioms Next.positive
#print axioms Next.poll
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
