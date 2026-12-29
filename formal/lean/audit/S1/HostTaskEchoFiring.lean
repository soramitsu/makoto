import HostTaskEchoLarger

/-! Classify the actual scheduler firing for every selected
    continuation. The counter is read from the incoming table and
    the worker stays unchanged across all three parent operations. -/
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

variable {r t : Mutex.Table} {worker : Raw.Budget} {x : Int} {a : Mutex.Act}

structure AtCopy (p : Schema.Program) (b : Raw.Budget) (q w : Start) : Prop where
  moved : ∃ sites, sites ≠ [] ∧ Moved b p sites q w
  current : sharedCopy w = true

inductive Outcome (p : Schema.Program) (b : Raw.Budget) (q : Start) (r : Mutex.Table)
    (x : Int) : Mutex.Table → Prop where
  | grant {i : Tasks.TaskId} {u w : Start}
      (released : release p q = some (some i,u)) (atCopy : AtCopy p b u w) :
      Outcome p b q r x (r.resume 1 10 w)
  | deny {u : Start} {d : Increment}
      (released : release p q = some (none,u)) (done : Due p b u d) :
      Outcome p b q r x (EchoCounter.after r 1 10 2 3 .failed d.resume x)
  | added {w : Start} (counter : counted q = true) (atCopy : AtCopy p b q w) :
      Outcome p b q r x (r.resume 1 10 w)

theorem arrival (ok : nextCopy p b q = some w) : AtCopy p b q w := by
  obtain ⟨sites,ne,path⟩ := nextIff.mp ok
  exact ⟨⟨sites,ne,path.path ne⟩,path.arrived⟩

theorem Outcome.other (h : Outcome p b q r x t) :
    t.cells.read 1 = r.cells.read 1 ∧ ∀ i, i ≠ 1 → t.tasks.read i = r.tasks.read i := by
  cases h
  case deny =>
    exact ⟨EchoCounter.other (by decide),fun i ne => by
      simp [EchoCounter.after,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne]⟩
  all_goals exact ⟨rfl,fun i ne => by simp [Tasks.Pool.resume,Tasks.Table.put,ne]⟩

theorem fires (live : r.tasks.read 1 = some (.live 10 q))
    (old : r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩)
    (cut : Relay.Entry.Socket.action p o worker q = .fault .limit)
    (ok : attempt p b q = some a) :
    let m := system p o b worker
    ∃ t, Outcome p b q r x t ∧ Tasks.Step m (.running r) (.running t) ∧
      ∀ out, Tasks.Fire m r 1 10 (m.dispatch q) out ↔ out = .running t := by
  intro m
  have action : m.dispatch q = a := exactStep ok cut
  suffices ∃ t, Outcome p b q r x t ∧
      ∀ out, Tasks.Fire m r 1 10 a out ↔ out = .running t by
    obtain ⟨t,progress,iff⟩ := this
    rw [← action] at iff
    exact ⟨t,progress,.schedule live ((iff _).mpr rfl),iff⟩
  have fired (w : Start) (out : Choices.State) :
      Tasks.Fire m r 1 10 (.next w) out ↔ out = .running (r.resume 1 10 w) := by
    constructor
    · intro hit;cases hit;rfl
    rintro rfl
    exact .next
  simp only [attempt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,_,ok⟩ := ok
  split at ok
  · simp only [Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨j,u,ready,ok⟩ := ok
    cases j with
    | none =>
      obtain ⟨d,add,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact ⟨_,.deny ready (due add),fun _ => incremented rfl old⟩
    | some i =>
      obtain ⟨w,step,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact ⟨_,.grant ready (arrival step),fired w⟩
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,count,_,moved,rfl⟩ := ok
  exact ⟨_,.added count (arrival moved),fired _⟩

#print axioms arrival
#print axioms Outcome.other
#print axioms fires
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
