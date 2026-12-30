import HostMixedPollingArrivalCount

/-! A launch needs a blank option target. The close and atomic
    destinations can hold receipts from a previous refusal. -/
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

structure Spare (v : Mutex.Start) : Prop where
  option : (store v).locals[35]? = some empty
  record : (store v).locals[38]? = some empty
  close : HostLive.available (store v) 40 = true
  save : Refusal.writable (store v) = true
  words : Cycle.vacantWord v = true

theorem Arrived.spare (h : Arrived p f body l fd cap v status)
    (src : Script p f l mark) (ops : Tail f l hi lo) (blank : Blank (store v)) : Spare v := by
  have clean := (h.snapshot src ops).live.tickets
  refine ⟨blank 35 (by decide) (by decide),blank 38 (by decide) (by decide),?_,?_,?_⟩
  · rw [HostLive.available,blank 40 (by decide) (by decide)]
  · simp [Refusal.writable,blank 41 (by decide) (by decide),empty,Raw.Full.Value.owners,
      Raw.Full.Kind.owns]
  simp only [Cycle.vacantWord,h.held,clean,blank 42 (by decide) (by decide),
    blank 43 (by decide) (by decide)]
  rfl

theorem Spare.retain (h : Spare v)
    (same : ∀ i, 31 ≤ i → (store w).locals[i]? = (store v).locals[i]?)
    (tickets : (store w).tickets = (store v).tickets) (aux : w.aux = v.aux) : Spare w := by
  refine ⟨(same 35 (by decide)).trans h.option,(same 38 (by decide)).trans h.record,?_,?_,?_⟩
  · rw [HostLive.available,same 40 (by decide)]
    exact h.close
  · rw [Refusal.writable,same 41 (by decide)]
    exact h.save
  simp only [Cycle.vacantWord,aux,tickets,same 42 (by decide),same 43 (by decide)]
  exact h.words

theorem Spare.granted {id : Tasks.TaskId} (h : Spare v)
    (hit : send p b worker v = some (u,child)) (res : Resumed p lim u (some id) w) :
    Spare w := by
  have state := res.state.trans (Listener.Configured.sent hit).memory
  have held := res.granted.2.trans (Listener.Configured.sent hit).frame
  exact h.retain (by intro i _;unfold store;rw [state]) (by unfold store;rw [state]) held

theorem Spare.declined (h : Spare v) (hit : send p b worker v = some (u,child))
    (res : Resumed p lim u none a) (ready : Refusal.Prepared p f a status)
    (call : Refusal.Requested p cost a status d) (last : Refusal.Rejoined p budget d prior w) :
    Spare w := by
  have state := res.state.trans (Listener.Configured.sent hit).memory
  obtain ⟨_,slot,_⟩ := Refusal.statuses ready
  have kept (i : Nat) (lo : i < 40) : (store w).locals[i]? = (store v).locals[i]? := by
    unfold store
    rw [last.data,call.data]
    simp [Refusal.receipt,Refusal.put,Machine.put,EchoCounter.put,Refusal.saved,Refusal.closed,
      Refusal.update,HostLive.write,state,show 40 ≠ i by omega,show 41 ≠ i by omega,
      show 42 ≠ i by omega,show 43 ≠ i by omega]
  refine ⟨(kept 35 (by decide)).trans h.option,(kept 38 (by decide)).trans h.record,
    ?_,?_,last.free⟩
  · unfold HostLive.available store
    rw [last.data,call.data]
    simp [Refusal.receipt,Refusal.put,Machine.put,EchoCounter.put,slot,number]
  unfold Refusal.writable store
  rw [last.data,call.data]
  simp [Refusal.receipt,Refusal.put,Machine.put,EchoCounter.put,(Refusal.statuses ready).2.2]

#print axioms Arrived.spare
#print axioms Spare.retain
#print axioms Spare.granted
#print axioms Spare.declined
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
