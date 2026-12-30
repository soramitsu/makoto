import HostMixedPollingExit

/-! Read the close site from the function and retain the high
    destination across the three guard writes. Both the original
    listener and the reached count must agree at the call. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
variable {p : Schema.Program} {f : Schema.Func}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u v w : Mutex.Start} {t s₀ : Mutex.Table} {z : SetupSpans} {base : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop} {cap : Nat}
    {mark : Spans} {hi lo : Schema.Span}

namespace Polling
open EchoParent (onCode doneCode)
open EchoReceive (bitLive)
variable {s : Store} {total : Nat} {tail : Raw.Spine Raw.Window} {xs : List Nat}

open EchoReceive (putOther)

def closeSite (p : Schema.Program) (f : Func) (body : Raw.Block) : Bool :=
  Worker.Joint.Listener.accepts p f &&
    Machine.marked p Worker.Joint.Listener.close &&
    !HostReserve.marked p Worker.Joint.Listener.close &&
    !HostBox.marked p Worker.Joint.Listener.close &&
    match (body[22]? : Option Schema.Stmt) with
    | some (Schema.Stmt.mk (.Call (some 44) (.Fn 28) [.Value (.Copy 5)] []) 65 _) => true
    | _ => false

theorem found (ok : closeSite p f body = true) :
    Listener.Positive.found (stopping v body cap) = true := by
  have site := (Bool.and_eq_true_iff.mp ok).2
  unfold Listener.Positive.found
  simp only [stopping,Mutex.movedTo,cursor,Raw.machine,Raw.advance]
  split at site <;> simp_all

theorem high (s : Store) (cap i : Nat) (late : 25 < i) :
    (Count.done s cap).locals[i]? = s.locals[i]? :=
  (putOther (by omega : 24 ≠ i)).trans
    ((putOther (by omega : 25 ≠ i)).trans (putOther (by omega : 23 ≠ i)))

theorem Next.call (h : Next p f body l fd cap total v) (src : Script p f l mark)
    (ok : closeSite p f body = true) (room : HostLive.available (store v) 44 = true)
    (met : 0 < cap ∧ cap ≤ total) :
    let r := stopping v body cap
    Listener.Positive.readyClose p f r ⟨cap,total,fd⟩ = true ∧
      Count p f (store r) fd cap total ∧ Frame p f (fixedAt r) := by
  intro r
  obtain ⟨_,live,flag⟩ := Count.finished h.live src
  change Count p f (store r) fd cap total at live
  change (store r).locals[24]? = some (bit true) at flag
  have here : Listener.Positive.found r = true := found ok
  have vacantSlot : HostLive.available (store r) 44 = true := by
    change HostLive.available (Count.done (store v) cap) 44 = true
    unfold HostLive.available at room ⊢
    rw [high _ _ _ (by decide)]
    exact room
  have base : Frame p f (fixedAt r) :=
    ⟨⟨h.base.caller.fn,h.base.caller.active,h.base.caller.views⟩,h.base.saved,h.base.back,rfl⟩
  have now : Listener.Positive.active r = true := by
    have clear : vacant r.data = true := by
      change ((store r).locals[12]? == some Raw.Full.empty &&
        (store r).locals[17]? == some Raw.Full.empty) = true
      simp [live.mutex,live.counter]
    have calls : r.data.host.calls.live.fid = 10 := base.caller.active
    have saved : r.data.host.calls.saved = [] := base.saved
    have back : r.data.host.calls.live.back = [] := base.back
    have views : r.data.host.calls.live.views = [] := base.caller.views
    have ctrl : r.ctrl = cursor body 22 [] (v.ctrl.ticks+7) := rfl
    simp [Listener.Positive.active,ctrl,cursor,calls,saved,back,views,clear]
  simp only [closeSite,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨accepts,marked⟩,reserve⟩,heap⟩,_⟩ := ok
  refine ⟨?_,live,base⟩
  simp [Listener.Positive.readyClose,now,Listener.Positive.same,live.limit,live.count,live.listener,
    live.parent,waiter,Nat.ne_of_gt met.1,here,flag,vacantSlot,live.tickets,accepts,marked,
    reserve,heap]

#print axioms found
#print axioms high
#print axioms Next.call
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
