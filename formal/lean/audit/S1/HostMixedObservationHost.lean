import HostMixedObservation

/-! Transport a host machine step, keeping status, bytes, effects
    and faults exactly. The successful call consumes one reply. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

def host (target : Machine.Obs) (s : Machine.Memory obs) : Machine.Memory target :=
  ⟨s.calls,s.world,tape target s.tape⟩

def reply (target : Machine.Obs) : X (Machine.Change obs) → X (Machine.Change target)
  | .error e => .error e
  | .ok d => .ok ⟨host target d.data,d.advice,d.result⟩

theorem plain (target : Machine.Obs) (s : Machine.Memory obs) (d : X Calls.Change) :
    Machine.ordinary (host target s) d = reply target (Machine.ordinary s d) := by
  cases d <;> rfl

theorem perform (target : Machine.Obs) (ok : accepts p = true) (s : Machine.Memory obs)
    (k : StmtKind) :
    Machine.perform p (host target s) k = reply target (Machine.perform p s k) := by
  have same : (host target s).calls = s.calls := rfl
  simp only [Machine.perform,same]
  split
  · cases hit : Machine.check p s.calls k with
    | none => rfl
    | some pair =>
      obtain ⟨g,a⟩ := pair
      have h := untouched ok hit
      have site := (Machine.checked hit).2.1
      have ready : Host.Admitted target a.call a.initial (s.tape 0 a).val :=
        transport h (s.tape 0 a).property
      simp only [host,HostLive.step,site,Option.bind_some,HostLive.finish,keep h,
        ready,(s.tape 0 a).property,ite_true]
      rfl
  exact plain target s _

#print axioms plain
#print axioms perform
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
