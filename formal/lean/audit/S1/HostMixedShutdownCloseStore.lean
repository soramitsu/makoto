import HostMixedShutdownCloseSource

/-! Both late destinations accept a signed status. The saved
    copy leaves every earlier value and every wait slot alone. -/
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

namespace Shutdown.Close
open Listener.Positive (readyClose answerAt closedSlots waitSites active same reply Issued)
open Worker.Joint.Listener (save)
variable {limit : Listener.Positive.Limit} {block : Raw.Block} {g : Func} {t₀ : Mutex.Start}

def closed (s : Store) (x : Int) := EchoReceive.put s 44 (number x .I64)

def saved (s : Store) (x : Int) := EchoReceive.put (closed s x) 45 (number x .I64)

theorem write (live : Local p f s fd cap) (lo : 44 ≤ i) (decl : field f i (.Int .I64) = true)
    (signed : Raw.Data.inRange .I64 status = true) :
    Local p f (EchoReceive.put s i (number status .I64)) fd cap := by
  refine ⟨⟨live.toClean.write _ (EchoReceive.numberFree ..),live.positive,live.signed,
    (putOther (by omega : i ≠ 3)).trans live.limit,
    (putOther (by omega : i ≠ 5)).trans live.listener,?_⟩,
    assigned live.shape decl signed,(putOther (by omega : i ≠ 12)).trans live.mutex,
    (putOther (by omega : i ≠ 17)).trans live.counter⟩
  unfold HostLive.available
  rw [putOther (by omega : i ≠ 26)]
  exact live.avail

theorem width (live : Local p f s fd cap) (src : Verified p f body block) :
    45 < s.locals.length := by
  have shape := live.shape
  simp only [typed,Bool.and_eq_true,beq_iff_eq] at shape
  have decl := src.copy
  simp only [field,Option.any_eq_true] at decl
  rw [shape.1]
  exact (List.getElem?_eq_some_iff.mp decl.choose_spec.1).choose

theorem copied (base : EchoParent.Caller p f v.data.host.calls) (live : Local p f s fd cap)
    (src : Verified p f body block) (x : Int) :
    let act := fun t => EchoParent.action v.data.host.calls t v.data.host.world v.data.host.tape
    Machine.perform p (act (closed s x)) save = .ok {data := act (saved s x)} := by
  intro act
  let t := closed s x
  have len := width live src
  have size : 45 < t.locals.length := by simpa [t,closed,EchoReceive.put] using len
  have free := live.toClean.write 44 (EchoReceive.numberFree x .I64)
  have here : t.locals[44]? = some (number x .I64) := by
    simp [t,closed,EchoReceive.put,show 44 < s.locals.length by omega]
  have eval : Raw.Full.compute t (.Use (.Copy 44)) = .ok (number x .I64,t) := by
    rw [Raw.Full.compute,EchoReceive.copy here (numberLive ..) (EchoReceive.numberFree ..)]
    rfl
  have writable : EchoCounter.writable t 45 :=
    ⟨_,List.getElem?_eq_getElem size,free.owners _ _ (List.getElem?_eq_getElem size)⟩
  have set : Raw.Full.assign t ⟨45,[]⟩ (number x .I64) = some (saved s x) :=
    (EchoCounter.installed writable (numberLive ..)).1
  have ran : Raw.Full.perform f t save = .ok {data := saved s x} := by
    rw [save,Raw.Full.perform,eval]
    change (do return {data := ← must (Raw.Full.assign t ⟨45,[]⟩ (number x .I64))} : X Raw.Full.Change) = _
    rw [set]
    rfl
  unfold save t at ran
  simp only [act,save,EchoParent.action,Machine.perform,Machine.marked,Bool.false_eq_true,
    if_false,Machine.put,Calls.perform,base.active,base.fn,must,Bind.bind,Except.bind,
    base.views,Calls.inside,ran]
  simp [require,Machine.ordinary,pure,Except.pure]

#print axioms write
#print axioms width
#print axioms copied
end Shutdown.Close
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
