import HostTaskEchoLock

/-! Obtain control paths for the actual worker dispatcher, including
    the initial closure call and all subsequent successful counters
    and locks. All service replies remain quantified. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {a : Advice}
    {s z : Raw.Config Window} {i n : Nat} {q u w : Start} {m : Driver emptyObs}
    {o : Heap.Oracle} {ops : List Nat} {j : Mutex.Accept.Post.Task}

open Mutex.Accept.Continuous
open HostReserve.VC.Package.Echo.Parent (root)

theorem counterReplies {d : Counter} (up : Contains big b) (ok : counter p b n w = some d) :
    OnReplies p big m w (.atomic 2 3 (EchoCounter.op .service d.k)) := by
  obtain ⟨_,_,_,_,_,_,_,_,path,_,_,_,_,_,go,eq,_⟩ := located ok
  intro old
  change Passage p big w.ctrl d.after
  rw [eq]
  exact (Passage.prefix path.live (.one (by rw [go];rfl))).larger up

theorem roundReplies (up : Contains big b) :
    OnReplies p big m w (Rounds.action p b w) := by
  unfold Rounds.action
  split
  · unfold Mutex.Accept.Continuous.dispatch
    split
    next ok => exact lockReplies up ok
    trivial
  · split
    next ok => exact counterReplies up ok
    trivial
  · split <;> trivial
  trivial

theorem childCall (ok : Child.enter p b q = some w) : Passage p b q.ctrl w.ctrl := by
  unfold Child.enter at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨stmt,after⟩,fetch,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Prod.exists] at ok
  obtain ⟨_,_,snapshot,_,sent,left,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i c step
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,rfl⟩ := ok
  have ran : Passage p b q.ctrl (Raw.step Raw.machine p b {} q.ctrl).state :=
    .one (by rw [step];rfl)
  rw [step] at ran
  exact ran

theorem firstCall (up : Contains big root.budget)
    (ok : Relay.Entry.Socket.enter p q = some w) : Passage p big q.ctrl w.ctrl := by
  unfold Relay.Entry.Socket.enter at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,ran,_,_,rfl⟩ := ok
  exact (childCall ran).larger up

#print axioms counterReplies
#print axioms roundReplies
#print axioms childCall
#print axioms firstCall
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
