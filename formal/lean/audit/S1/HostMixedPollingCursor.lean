import HostMixedPollingKept

/-! Identify the exact loop and enclosing window in the returned
    control state. A PC number alone would not ensure that the next
    attempt reads the original program. -/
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

theorem Arrived.cursor (arr : Arrived p f body l fd cap q status)
    (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (ok : returns p = true) (hit : send p b worker q = some (u,c))
    (h : Resumed p lim u j v) :
    ∃ m, Listener.Configured.Reply.Tail l.body l ⟨body,22⟩ m ∧
      v.ctrl = Listener.Configured.Reply.destination l.body l ⟨body,22⟩ m j (u.ctrl.ticks+4) := by
  have read := arr.source layout loop ok
  have available := arr.free
  obtain ⟨a,s,n,_,_,_,_,rfl⟩ := arr
  let w := socketAt a body l n s fd cap
  have site : w.ctrl = Listener.Configured.Reply.cursor l.body l ⟨body,22⟩ 10 w.ctrl.ticks := rfl
  change send p b worker w = some (u,c) at hit
  change (Listener.Configured.Reply.decode l.body).isSome = true at read
  obtain ⟨m,decode⟩ := Option.isSome_iff_exists.mp read
  have launch := sent hit
  have checks := (Bool.and_eq_true_iff.mp ok).1
  have after := Listener.Configured.Reply.proceed launch.code (Bool.and_eq_true_iff.mp checks).2 site
  have cursor : u.ctrl = Listener.Configured.Reply.cursor l.body l ⟨body,22⟩ 15 u.ctrl.ticks := by
    rw [launch.elapsed]
    exact after
  have declared : l.site = 32 := by
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  have shape := Listener.Configured.Reply.decoded (outer := ⟨body,22⟩) decode declared rfl
  have free : EchoDetach.Free (Listener.Configured.frame u) := by
    unfold Listener.Configured.frame
    rw [launch.frame]
    exact available
  have paid : u.ctrl.ticks+4 ≤ lim.steps := by
    rw [← h.paid]
    exact h.reply.paid
  have ran := Listener.Configured.Reply.resultAt shape checks cursor free paid j
  have same := (Prod.mk.inj (Option.some.inj (h.result.symm.trans ran))).2
  refine ⟨m,shape,?_⟩
  rw [same]
  rfl

#print axioms Arrived.cursor
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
