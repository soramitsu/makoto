import HostMixedPollingNext

/-! Neither NetClose nor its two saved receipt words changes the
    accepted-connection count, the waiter, the listener or its limit. -/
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

theorem Count.record (live : Count p f s fd cap n) (reply : Host.State) (y : Int)
    (typed : Raw.Full.typed p f
      (EchoReceive.put (EchoReceive.put
        (HostLive.write (HostLive.write s 40 none reply) 41 none reply) 42
          (EchoCounter.word y)) 43 (EchoCounter.word y)) = true) :
    Count p f
      (EchoReceive.put (EchoReceive.put
        (HostLive.write (HostLive.write s 40 none reply) 41 none reply) 42
          (EchoCounter.word y)) 43 (EchoCounter.word y)) fd cap n := by
  have clean := (((live.toClean.write 40 (EchoReceive.numberFree reply.status .I64)).write 41
    (EchoReceive.numberFree reply.status .I64)).write 42 (EchoCounter.wordFree y)).write 43
      (EchoCounter.wordFree y)
  refine ⟨⟨⟨?_,live.positive,live.signed,?_,?_,?_⟩,typed,?_,?_⟩,?_,?_⟩
  · simpa [HostLive.write,EchoReceive.put,live.tickets] using clean
  all_goals simp only [HostLive.write,EchoReceive.put,HostLive.available] <;>
    simp <;> first | exact live.limit | exact live.listener | exact live.mutex |
      exact live.counter | exact live.parent | exact live.count | exact live.avail

theorem Count.retained (live : Count p f (store v) fd cap n)
    (h : Prepared p f v x) (r : Requested p cost v x d) (last : Rejoined p budget d y t)
    (dest : Listener.Configured.Reply.Refusal.slots f = true) (ok : Raw.Data.inRange .U64 y = true) :
    Count p f (store t) fd cap n := by
  have typed := (Listener.Configured.Reply.Refusal.copy h r dest ok).2.1
  have idx : p.fns[d.here.data.host.calls.live.fid]? = some f := by
    rw [r.data]
    exact (Machine.checked h.call).1
  simp only [Calls.shape,Calls.State.acts,Listener.Configured.Reply.Refusal.receipt,Listener.Configured.Reply.Refusal.put,Machine.put,
    List.all_cons,idx,Bool.and_eq_true] at typed
  unfold store
  rw [last.data]
  have active := typed.1
  rw [r.data] at active ⊢
  exact live.record (Listener.Configured.Reply.Refusal.answer v.data x) y active

theorem frameAfter (base : Frame p f q) (hit : send p b worker q = some (u,c))
    (h : Resumed p lim u none v) (r : Requested p cost v x d) (last : Rejoined p budget d y t) :
    Frame p f {t with aux := Mutex.Accept.fixed} ∧
    t.aux = setSlot Mutex.Accept.fixed 38 (some (.record 3 [])) := by
  have data := h.state.trans (sent hit).memory
  constructor
  · refine ⟨⟨base.caller.fn,?_,?_⟩,?_,?_,rfl⟩
    all_goals simp only [last.data,r.data,data]
    · exact base.caller.active
    · exact base.caller.views
    · exact base.saved
    · exact base.back
  · rw [last.slots,r.path.closed.same,h.slots,Listener.Configured.frame,
      (sent hit).frame,base.held]
    rfl

#print axioms Count.record
#print axioms Count.retained
#print axioms frameAfter
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
