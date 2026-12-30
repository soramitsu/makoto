import HostMixedObservationSpawn

/-! Neither a counter grant nor a refusal can introduce an
    unprojected tape. The old atomic word can be arbitrary. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex (Start generic)
open Mutex.Accept
variable {q u w : Start} {worker : Raw.Budget} {ops : List Nat}
    {a : Mutex.Act} {m : Mutex.Machine} {r : HostBox.Request emptyObs}

open Again
variable {d : Increment} {task : Post.Task} {s : Cycle.Stamp}

theorem charge (h : Stable d.here) :
    Kept (.atomic 2 3 (EchoCounter.op .failed d.resume)) := by
  change Tasks.Action.atomic 2 3
    (.fetchAddWrap (EchoCounter.word 1) (node emptyObs ∘ d.resume 42)) =
    (Tasks.Action.atomic 2 3 (.fetchAddWrap (EchoCounter.word 1) (d.resume 42)) : Mutex.Act)
  have fixed : node emptyObs ∘ d.resume 42 = d.resume 42 := by
    funext value
    exact (h.same (w := d.resume 42 value) rfl).fixed
  rw [fixed]

theorem Stable.release (h : Stable q) (step : Again.release p q = some (task,u)) : Stable u := by
  simp only [Again.release,Post.extraPart,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,⟨_,_,_,_,_,_,_,_,_,_,rfl⟩,_,_,rfl,rfl⟩ := step
  exact h.data rfl

theorem Stable.launch (h : Stable q) (step : Cycle.launch p b q = some (s,u,w)) :
    Kept (.spawn 14 w (Mutex.Accept.back u)) := by
  have ran := Cycle.launched step
  obtain ⟨_,_,_,_,_,child⟩ := ran.copies
  have ready := h.data ran.unchanged.1
  exact ready.spawn (ready.relay child)

theorem Stable.again (h : Stable q) (ok : accepts p = true)
    (step : Again.attempt p b q = some a) : Kept a := by
  simp only [Again.attempt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at step
  obtain ⟨_,_,hit⟩ := step
  split at hit
  · simp only [Option.bind_eq_some_iff] at hit
    obtain ⟨⟨j,v⟩,done,rest⟩ := hit
    have ready := h.release done
    cases j <;> simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at rest
    · obtain ⟨_,count,rfl⟩ := rest
      exact charge (ready.moved ok (due count).closed)
    obtain ⟨_,ran,rfl⟩ := rest
    exact (ready.nextCopy ok ran).next
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,_,_,ran,rfl⟩ := hit
  exact (h.nextCopy ok ran).next

#print axioms charge
#print axioms Stable.release
#print axioms Stable.launch
#print axioms Stable.again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
