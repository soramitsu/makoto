import HostMixedObservationRuntime

/-! Use one driver across all observation functions. Retaping drops
    only answers at deterministic sites, which a checked program
    cannot request. Repeating the operation has no additional effect. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Tasks.Transport (Agrees)

theorem collapse (q : Node obs) :
    node other (node target q) = node other q := by
  simp only [node,memory,host,compose]

theorem actions (a : Action obs) :
    Tasks.Transport.action (node other) (Tasks.Transport.action (node target) a) = Tasks.Transport.action (node other) a := by
  have same (α : Type) (f : α → Node obs) : node other ∘ node target ∘ f = node other ∘ f := by
    funext x
    exact collapse (f x)
  cases a <;> simp only [Tasks.Transport.action,same,collapse]
  rename_i op
  cases op <;> simp only [Tasks.Transport.atomic,same,collapse]

def lift (target : Machine.Obs) (m : Driver obs) : Driver target where
  dispatch q := Tasks.Transport.action (node target) (m.dispatch (node obs q))
  wrap := m.wrap

theorem agree (m : Driver obs) :
    Agrees (node other) (lift target m) (lift other m) := by
  refine ⟨fun q => ?_,rfl⟩
  simp only [lift,collapse,actions]

abbrev Reference := HostReserve.VC.Input → Driver emptyObs

def family (ms : Reference) : Drivers := fun obs a => lift obs (ms a)

theorem uniform (ms : Reference) : Same (family ms) :=
  fun a _ _ _ _ => agree (ms a)

theorem single {ms : Reference} (read : Raw.decodeAll bs = some p) (ok : accepts p = true) :
    Offset.AtZero bs p (family ms) ↔ Base bs p (family ms) :=
  reduce read ok (uniform ms)

#print axioms collapse
#print axioms actions
#print axioms agree
#print axioms uniform
#print axioms single
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
