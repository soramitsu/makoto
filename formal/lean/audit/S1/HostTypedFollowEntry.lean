import HostTypedFollowCounter

/-! The worker-specific call splits its two shared handles from the
    scalar store. Its saved closure is the very activation at birth.
    Neither frame contains ordinary owners or retired identities. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex.Accept.WorkerTurn (Config Mem)
namespace Workers.Frames

variable {p : Schema.Program} {worker caller : Raw.Budget} {q v w : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}

def Pair (q : Mutex.Start) :=
  q.aux 1 = some (.shared (.mutex 1)) ∧ q.aux 2 = some (.shared (.atomic 2))

def Clean (p : Schema.Program) (q : Mutex.Start) :=
  Calls.shape p q.data.host.calls = true ∧ Clear q

structure Entered (p : Schema.Program) (q w : Mutex.Start) : Prop where
  initial : Clean p q
  worker : Clean p w
  handles : Pair w
  apart : ∀ k, k ≠ 1 → k ≠ 2 → w.aux k = none
  saved : w.data.host.calls.saved = [q.data.host.calls.live]
  stock : w.data.stock = q.data.stock
  cursor : w.data.next = q.data.next

theorem snapshot {source : Makoto.S1.Frame} (ok : Child.snapshot q = some source) :
    ∃ x y, store q = Child.scalars x y := by
  unfold Child.snapshot at ok
  split at ok <;> try contradiction
  rename_i x y hit
  exact ⟨x,y,hit⟩

theorem entered (pair : Pair q) (call : workerCall q = true)
    (ok : Child.enter p worker q = some w) : Entered p q w := by
  have handles := Clock.enteredHandles call pair.1 pair.2 ok
  unfold Child.enter at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i s input room data
  simp only [Option.bind_eq_some_iff,Calls.guarded,Prod.exists] at ok
  obtain ⟨_,_,_,read,_,_,_,ok⟩ := ok
  obtain ⟨x,y,old⟩ := snapshot read
  unfold store at old
  rw [data] at old
  change s = _ at old
  subst s
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,shape,rfl⟩ := ok
  refine ⟨⟨?_,?_⟩,⟨shape,?_⟩,handles,?_,rfl,rfl,rfl⟩
  · simp only [Calls.shape,Calls.State.acts,Child.called,List.all_cons,Bool.and_eq_true] at shape
    simp only [Calls.shape,Calls.State.acts,data,List.all_cons,Bool.and_eq_true]
    rw [data] at shape
    exact shape.2
  · simp only [Clear,eng,Engine.books,Machine.engine,Calls.engine,data,Calls.State.acts,
      List.flatMap_cons,List.flatMap_nil,Calls.Act.ids,Calls.seenAll]
    simp [Child.scalars,number,Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]
  · simp only [Clear,eng,Engine.books,Machine.engine,Calls.engine,Child.called,data,
      Calls.State.acts,List.flatMap_cons,List.flatMap_nil,Calls.Act.ids,Calls.seenAll]
    simp [Child.scalars,EchoStart.entry,number,Raw.Full.empty,Raw.Full.Value.owners,
      Raw.Full.Kind.owns]
  · intro k away other
    match k with
    | 0 | _+3 => rfl
    | 1 => exact (away rfl).elim
    | 2 => exact (other rfl).elim

theorem provisioned (pair : Pair q) (ok : Rounds.provision p worker q = some w) :
    Entered p q w := by
  obtain ⟨⟨_,first⟩,run⟩ := Rounds.provisioned ok
  simp only [Relay.Entry.Socket.enter,pair.1,pair.2] at first
  split at first <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at first
  obtain ⟨_,⟨⟨⟨⟨⟨⟨⟨shape,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := first
  have proof := entered (q := beginWorker worker q q.data.host.tape) pair shape run
  exact ⟨proof.initial,proof.worker,proof.handles,proof.apart,
    proof.saved,proof.stock,proof.cursor⟩

#print axioms snapshot
#print axioms entered
#print axioms provisioned
end Workers.Frames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
