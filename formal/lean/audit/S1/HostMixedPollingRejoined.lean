import HostMixedPollingCursor

/-! Reconstruct the complete next listener frame at the loop
    header. Both branches retain count one. Only the refused
    branch overwrites the error slot and the atomic receipt. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept
open Listener.Configured (send sent frame time)
open Listener.Configured.Reply (Resumed)
open EchoParent (Spans SetupSpans)
open EchoReceive (putOther)
variable {p : Schema.Program} {f : Schema.Func} {body : Raw.Block} {l : Raw.Loop}
    {a q u c v t : Mutex.Start} {fd status x y : Int} {cap n : Nat}
    {b worker lim cost budget : Raw.Budget} {s : Store} {d : Again.Increment}
    {mark : Spans} {hi lo : Schema.Span} {z : SetupSpans} {j : Post.Task}
open Listener.Configured.Reply.Refusal (Requested Rejoined Prepared payment)
open Listener.Configured.Reply (pending resultAt)

theorem Arrived.granted {id : Tasks.TaskId} (arr : Arrived p f body l fd cap q status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo) (ok : returns p = true)
    (hit : send p b worker q = some (u,c)) (h : Resumed p lim u (some id) v) :
    Next p f body l fd cap 1 v := by
  obtain ⟨_,_,ctrl⟩ := arr.cursor layout loop ok hit h
  obtain ⟨base,live,_⟩ := arr.fields src ops
  have data := h.state.trans (sent hit).memory
  have aux := h.granted.2.trans ((sent hit).frame.trans base.held)
  refine ⟨by rw [ctrl];rfl,?_,?_,.inl aux⟩
  · refine ⟨⟨base.caller.fn,?_,?_⟩,?_,?_,rfl⟩
    all_goals simp only [data]
    · exact base.caller.active
    · exact base.caller.views
    · exact base.saved
    · exact base.back
  · unfold store
    rw [data]
    exact live

theorem Arrived.refused (arr : Arrived p f body l fd cap q status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (src : Script p f l mark) (ops : Tail f l hi lo) (ok : returns p = true)
    (hit : send p b worker q = some (u,c)) (h : Resumed p lim u none v)
    (input : Listener.Configured.Reply.Refusal.inspect p q = some (f,x))
    (dest : Listener.Configured.Reply.Refusal.slots f = true) (word : Raw.Data.inRange .U64 y = true)
    (r : Requested p cost v x d) (last : Rejoined p budget d y t) :
    Next p f body l fd cap 1 t := by
  obtain ⟨m,shape,ctrl⟩ := arr.cursor layout loop ok hit h
  obtain ⟨base,live,_⟩ := arr.fields src ops
  have data := h.state.trans (sent hit).memory
  have aux : v.aux = setSlot Mutex.Accept.fixed 38 (some (.record 3 [])) := by
    rw [h.slots,Listener.Configured.frame,(sent hit).frame,base.held]
    rfl
  have ready := Listener.Configured.Reply.Refusal.prepared hit input h
  have localAt : Count p f (store v) fd cap 1 := by
    unfold store
    rw [data]
    exact live
  obtain ⟨caller,held⟩ := frameAfter base hit h r last
  refine ⟨?_,caller,localAt.retained ready r last dest word,.inr held⟩
  have pos : v.ctrl = Listener.Configured.Reply.pending l.body l ⟨body,22⟩ m (u.ctrl.ticks+4) := ctrl
  have paid : v.ctrl.ticks+3 ≤ cost.steps := by
    rw [← r.spent]
    exact (Listener.Configured.charged r.check).2.2.2.2.2.1
  have check := Listener.Configured.Reply.Refusal.deny ready pos h.refused.2 paid
  have which := Option.some.inj (r.check.symm.trans check)
  have room : d.after.ticks+1 ≤ budget.steps := by
    rw [← last.ticks]
    exact (Listener.Configured.recorded last.check).2.2.2.2.2.2
  have first : v.aux 37 = none := by rw [aux];rfl
  have endAt := Listener.Configured.Reply.Refusal.resume ready r shape which first dest word room
  rw [Option.some.inj (last.check.symm.trans endAt)]
  rfl

#print axioms Arrived.granted
#print axioms Arrived.refused
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
