import HostMixedObservationCounter

/-! The parent extension either takes the checked cycle action
    or returns control to the original dispatcher. -/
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

theorem Stable.extension (h : Stable q) (ok : accepts p = true)
    (step : Cycle.extra p b q = some a) : Kept a := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp step
  dsimp only at hit
  split at hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,ran,rfl⟩ := hit
    exact h.launch ran
  split at hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,ran,rfl⟩ := hit
    exact (h.data (Cycle.consumed ran).same).next
  split at hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,_,ran,rfl⟩ := hit
    exact (h.nextCopy ok ran).next
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp hit
  split at last
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at last
    obtain ⟨_,ran,rfl⟩ := last
    exact (h.nextCopy ok ran).next
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at last
  obtain ⟨_,_,_,ran,rfl⟩ := last
  exact charge (h.moved ok (Cycle.charged ran).closed)

theorem Stable.convert (h : Stable q) (step : Relay.Entry.Socket.convert p q = some u) :
    Stable u := by
  simp only [Relay.Entry.Socket.convert,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,_,_,hit⟩ := step
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  all_goals
    simp only [Option.bind_some,Post.initialPart,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,_,_,rfl⟩ := hit
    exact h.data rfl

#print axioms Stable.extension
#print axioms Stable.convert
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
