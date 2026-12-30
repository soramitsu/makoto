import HostMixedPollingReturned
import HostTaskReplyComplete

/-! The first positive accept increments slot 22 before launch.
    A later loop entry needs the retained count and, after failure,
    the error slot. Only the two shared handles are needed to
    establish the ordinary caller layout. -/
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

structure Count (p : Schema.Program) (f : Func) (s : Store) (fd : Int) (cap n : Nat) :
    Prop extends Local p f s fd cap where
  parent : s.locals[21]? = some (number (waiter cap) .U64)
  count : s.locals[22]? = some (number n .U64)

structure Next (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap n : Nat) (t : Mutex.Start) : Prop where
  ctrl : t.ctrl = loopAt body l false t.ctrl.ticks
  base : Frame p f {t with aux := Mutex.Accept.fixed}
  live : Count p f (store t) fd cap n
  held : t.aux = Mutex.Accept.fixed ∨
    t.aux = setSlot Mutex.Accept.fixed 38 (some (.record 3 []))

theorem Next.free (h : Next p f body l fd cap n t) : EchoDetach.Free (Listener.Configured.frame t) := by
  unfold Listener.Configured.frame
  rcases h.held with fixed | denied
  · rw [fixed]
    exact ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  · rw [denied]
    exact ⟨rfl,rfl,rfl,rfl,.inr rfl⟩

theorem Next.eligible (h : Next p f body l fd cap n t) (site : l.site = 32) :
    Listener.Configured.eligible t = true := by
  have clear : vacant t.data = true := by
    change ((store t).locals[12]? == some Raw.Full.empty &&
      (store t).locals[17]? == some Raw.Full.empty) = true
    simp [h.live.mutex,h.live.counter]
  have active : t.data.host.calls.live.fid = 10 := h.base.caller.active
  have ctrl : t.ctrl.live = (loopAt body l false t.ctrl.ticks).live :=
    congrArg Raw.Config.live h.ctrl
  simp [Listener.Configured.eligible,Listener.Configured.loopTop,active,clear,ctrl,
    loopAt,state,Constructor.current,Raw.Full.place,site]

theorem Arrived.fields (arr : Arrived p f body l fd cap q status)
    (src : Script p f l mark) (ops : Tail f l hi lo) :
    Frame p f q ∧ Count p f (store q) fd cap 1 ∧
      q.ctrl = Listener.Configured.Reply.cursor l.body l ⟨body,22⟩ 10 q.ctrl.ticks := by
  obtain ⟨a,s,n,base,live,_,_,rfl⟩ := arr
  obtain ⟨_,after,_⟩ := slots (next live src).2.2.1 src a
  obtain ⟨_,_,valid,_,_,one⟩ := changes after ops
  have rest := retained base
  refine ⟨⟨⟨base.caller.fn,rest.caller.active,rest.caller.views⟩,rest.saved,rest.back,
    rest.held⟩,⟨valid,?_,one⟩,rfl⟩
  change (counted (signed (checked s cap) (answer a fd))).locals[21]? = _
  unfold counted bumped room
  rw [putOther (by decide : 22 ≠ 21),putOther (by decide : 30 ≠ 21),
    putOther (by decide : 29 ≠ 21),after.parent]

#print axioms Next.free
#print axioms Next.eligible
#print axioms Arrived.fields
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
