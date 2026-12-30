import HostTaskEchoForward

/-! After denial close the accepted socket and locate the failed
    launch counter in the actual continuation. Read its old value
    only when the scheduler fires. The saved result is at slot 42. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

namespace Again

structure Increment where
  here : Start
  after : Post.Config

def Increment.resume (d : Increment) := WorkerTurn.save d.here d.after d.here.data.host

def increment (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Increment := do
  let u ← ordinary b p [61,62] q
  let some (.shared (.atomic 2)) := u.aux 17 | none
  guard (EchoCounter.accepts p && hole u 42)
  let .block w :: _ := u.ctrl.live.stack | none
  let (stmt,_) ← Raw.machine.fetch w
  let some .failed := EchoCounter.recognize stmt | none
  let e := Raw.step Raw.machine p b {} u.ctrl
  guard (e.status == .running && e.state.ticks == u.ctrl.ticks + 1)
  return ⟨u,e.state⟩

structure Due (p : Schema.Program) (b : Raw.Budget) (q : Start) (d : Increment) : Prop where
  closed : Moved b p [61,62] q d.here
  cell : d.here.aux 17 = some (.shared (.atomic 2))
  checked : EchoCounter.accepts p = true
  free : hole d.here 42 = true
  statement : ∃ w k stmt next, d.here.ctrl.live.stack = .block w :: k ∧
    Raw.machine.fetch w = some (stmt,next) ∧ EchoCounter.recognize stmt = some .failed
  running : (Raw.step Raw.machine p b {} d.here.ctrl).status = .running
  cursor : d.after = (Raw.step Raw.machine p b {} d.here.ctrl).state
  time : d.after.ticks = d.here.ctrl.ticks + 1

variable {d : Increment}

theorem due (ok : increment p b q = some d) : Due p b q d := by
  simp only [increment,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨u,ran,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i held
  simp only [Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,⟨checked,free⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i w k stack
  obtain ⟨⟨stmt,next⟩,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i counter
  simp only [Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨go,time⟩,rfl⟩ := ok
  exact ⟨moved ran,held,checked,free,⟨w,k,stmt,next,stack,hit,counter⟩,go,rfl,time⟩

theorem Due.progress (path : Due p b q d) :
    Passage p b q.ctrl d.after := by
  apply (path.closed.passage (by simp)).join
  rw [path.cursor]
  exact .one (by rw [path.running];rfl)

theorem incremented {r : Mutex.Table} {x : Int} {i t : Nat} {out : Choices.State}
    (wrap : m.wrap 3 = AtomicWords.add)
    (old : r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩) :
    Tasks.Fire m r i t (.atomic 2 3 (EchoCounter.op .failed d.resume)) out ↔
      out = .running (EchoCounter.after r i t 2 3 .failed d.resume x) :=
  EchoCounter.transition wrap old

theorem afterIncrement {r : Mutex.Table} {x : Int} {i t : Nat} :
    let updated := EchoCounter.after r i t 2 3 .failed d.resume x
    updated.tasks.read i = some (.live t (d.resume 42 (EchoCounter.word x))) ∧
    updated.cells.read 2 = some ⟨.atomic,3,EchoCounter.word (EchoCounter.update .failed x)⟩ ∧
    updated.cells.read 1 = r.cells.read 1 ∧ ∀ j, j ≠ i → updated.tasks.read j = r.tasks.read j :=
  ⟨EchoCounter.continued,EchoCounter.contents,EchoCounter.other (by decide),
    fun j ne => by simp [EchoCounter.after,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne]⟩

#print axioms due
#print axioms Due.progress
#print axioms incremented
#print axioms afterIncrement
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
