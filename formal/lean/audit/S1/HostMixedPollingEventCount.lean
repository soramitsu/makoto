import HostMixedPollingLiveCount

/-! Write the admitted accept result while retaining the
    live count and the caller's original wake identifier. -/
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

namespace Count

open EchoParent (acceptSite)
open Relay.Entry.Suffix (asked)

theorem returnedOK (live : Count p f s fd cap total) (src : Script p f l mark) (a : Mutex.Start) :
    Count p f (returned s (answer a fd)) fd cap total :=
  live.status (by decide) src.status _ (EchoParent.signed _ _)

theorem event (base : Frame p f a) (live : Count p f s fd cap total) (src : Script p f l mark) :
    let q := Mutex.movedTo a (cursor l.body 3 tail n) s
    asked p q = [(acceptSite fd,(a.data.host.tape 0 (acceptSite fd)).val)] := by
  intro q
  obtain ⟨_,_,_,tag,_⟩ := src.leaf
  obtain ⟨loc,seen⟩ := src.call
  have fetch : Raw.machine.fetch ⟨l.body,3⟩ =
      some (⟨acceptOp,40,loc⟩,⟨l.body,4⟩) := by simp [Raw.machine,Raw.advance,seen]
  have prep := EchoParent.acceptReady src.host live.listener live.signed live.avail live.tickets
  have call : Machine.check p q.data.host.calls acceptOp = some (f,acceptSite fd) := by
    change Machine.check p (Machine.put a.data.host.calls s) _ = _
    simp [Machine.check,Machine.put,base.caller.active,base.caller.fn,prep,
      Machine.writable,base.caller.views,guard]
  have ctrl : q.ctrl = cursor l.body 3 tail n := rfl
  simp only [asked,Constructor.Entry.Transcript.ask,ctrl,cursor,fetch,Option.bind_eq_bind,
    Option.bind_some,tag,ite_true,call]
  rfl

theorem host (base : Frame p f a) (live : Count p f s fd cap total) (src : Script p f l mark)
    (paid : n < b.steps) :
    let q := Mutex.movedTo a (cursor l.body 3 tail n) s
    let v := Mutex.movedTo (charged a) (cursor l.body 4 tail (n+1)) (returned s (answer a fd))
    runPathAt b p f [40] q = some v := by
  intro q v
  obtain ⟨g,slot,no,_,plain,heap⟩ := src.leaf
  obtain ⟨loc,seen⟩ := src.call
  have fetch : Raw.machine.fetch ⟨l.body,3⟩ =
      some (⟨acceptOp,40,loc⟩,⟨l.body,4⟩) := by simp [Raw.machine,Raw.advance,seen]
  have prep := EchoParent.acceptReady src.host live.listener live.signed live.avail live.tickets
  have ctrl : q.ctrl = cursor l.body 3 tail n := rfl
  have here : Raw.Full.place Raw.machine q.ctrl.live.stack = 40 ∧
      Mutex.independent p q.ctrl.live.stack = true ∧ spent Raw.machine b q.ctrl = false := by
    simp [ctrl,cursor,Raw.Full.place,Mutex.independent,spent,fetch,paid,plain,heap]
  have did : effectAt Raw.machine (Mutex.generic grant) p f q.data q.ctrl.live.stack =
      .ok ⟨v.data,{},none⟩ := by
    change effectAt _ _ _ _ q.data (.block ⟨l.body,3⟩ :: tail) = _
    simp only [effectAt,fetch,Mutex.generic,HostReserve.engine,HostReserve.perform,plain,
      Bool.false_eq_true,ite_false,HostBox.perform,heap]
    have called : Machine.perform p q.data.host acceptOp = .ok ⟨v.data.host,{},none⟩ :=
      EchoParent.hostStep base.caller prep rfl live.tickets a.data.host.world a.data.host.tape
    rw [called]
    rfl
  have evt : Raw.step Raw.machine p b {} q.ctrl = ⟨.next,.running,v.ctrl⟩ := by
    rw [ctrl]
    simp only [Raw.step,cursor,Raw.dispatch,fetch,Raw.fetch,acceptOp,
      Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,show ¬ n+1 > b.steps by omega,
      Raw.plan,Raw.invoke,slot,no]
    rfl
  have typed : (Mutex.generic grant).shape p f v.data = true :=
    ((Polling.retained base).valid (returnedOK live src a).toLocal v.ctrl).1
  have clear : vacant v.data = true := ((Polling.retained base).valid (returnedOK live src a).toLocal v.ctrl).2
  have stream : v.data.next = q.data.next ∧ v.data.stock = q.data.stock := ⟨rfl,rfl⟩
  simp only [runPathAt,here.1,here.2.1,here.2.2,did,typed,evt,clear,stream.1,stream.2,
    beq_self_eq_true,Bool.not_false,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some,Option.isNone_none]
  rfl


#print axioms returnedOK
#print axioms event
#print axioms host
end Count
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
