import HostMixedObservationHost

/-! Changing observation functions preserves allocation, reservation
    and the full step result. The oracle and its cursor stay fixed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

def memory (target : Machine.Obs) (s : HostBox.Memory obs) : HostBox.Memory target :=
  ⟨host target s.host,s.next,s.stock⟩

def changed (target : Machine.Obs) (d : HostBox.Change obs) : HostBox.Change target :=
  ⟨memory target d.data,d.advice,d.result⟩

def answer (target : Machine.Obs) : X (HostBox.Change obs) → X (HostBox.Change target)
  | .error e => .error e
  | .ok d => .ok (changed target d)

theorem plainAt (target : Machine.Obs) (s : HostBox.Memory obs) (d : X (Machine.Change obs)) :
    HostBox.ordinary (memory target s) (reply target d) = answer target (HostBox.ordinary s d) := by
  cases d <;> rfl

theorem performAt (target : Machine.Obs) (o : Heap.Oracle) (ok : accepts p = true)
    (s : HostBox.Memory obs) (stmt : StmtKind) :
    HostBox.perform o p (memory target s) stmt = answer target (HostBox.perform o p s stmt) := by
  have same : HostBox.allocate o p (memory target s) stmt = HostBox.allocate o p s stmt := rfl
  simp only [HostBox.perform,same]
  split
  · cases HostBox.allocate o p s stmt <;> rfl
  rw [show (memory target s).host = host target s.host from rfl,perform target ok]
  exact plainAt target s _

theorem reserveAt (target : Machine.Obs) (o : Heap.Oracle) (ok : accepts p = true)
    (s : HostBox.Memory obs) (stmt : StmtKind) :
    HostReserve.perform o p (memory target s) stmt = answer target (HostReserve.perform o p s stmt) := by
  unfold HostReserve.perform
  split
  · rw [show (memory target s).host.calls = s.host.calls from rfl,
        show (memory target s).stock = s.stock from rfl]
    cases HostReserve.prepare p s.host.calls stmt <;> cases s.stock <;> rfl
  exact performAt target o ok s stmt

theorem effects (target : Machine.Obs) (o : Heap.Oracle) (ok : accepts p = true) (f : Func)
    (s : HostBox.Memory obs) (stack : Raw.Spine Raw.Window) :
    effectAt Raw.machine (engine target o) p f (memory target s) stack =
      answer target (effectAt Raw.machine (engine obs o) p f s stack) := by
  cases stack with
  | nil => rfl
  | cons frame _ =>
    cases frame with
    | block u =>
      simp only [effectAt]
      split
      · exact reserveAt target o ok s _
      rfl
    | loop _ phase _ =>
      cases phase <;> try rfl
      change HostBox.ordinary (memory target s)
        (Machine.ordinary (host target s.host) _) = _
      rw [plain]
      exact plainAt target s _

#print axioms plainAt
#print axioms performAt
#print axioms reserveAt
#print axioms effects
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
