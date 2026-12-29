import HostMixedCursor

/-! Map the same change over the full effect reply. No translation is
    applied to an error, a branch decision or the result value. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}

def answer (k : Nat) : X (HostBox.Change obs) → X (HostBox.Change obs)
  | .error e => .error e
  | .ok d => .ok (changed k d)

theorem plainAt (k : Nat) (s : HostBox.Memory obs) (d : X (Machine.Change obs)) :
    HostBox.ordinary (memory k s) d = answer k (HostBox.ordinary s d) := by
  cases d <;> rfl

theorem performAt (k : Nat) (o : Heap.Oracle) (p : Schema.Program)
    (s : HostBox.Memory obs) (stmt : StmtKind) :
    HostBox.perform o p (memory k s) stmt =
      answer k (HostBox.perform (rebaseOracle k o) p s stmt) := by
  simp only [HostBox.perform,allocationAt]
  split
  · cases HostBox.allocate (rebaseOracle k o) p s stmt <;> rfl
  exact plainAt k s _

theorem reserveAt (k : Nat) (o : Heap.Oracle) (p : Schema.Program)
    (s : HostBox.Memory obs) (stmt : StmtKind) :
    HostReserve.perform o p (memory k s) stmt =
      answer k (HostReserve.perform (rebaseOracle k o) p s stmt) := by
  unfold HostReserve.perform
  split
  · rw [show (memory k s).host = s.host from rfl,show (memory k s).stock = s.stock from rfl]
    cases HostReserve.prepare p s.host.calls stmt <;> cases s.stock <;> try rfl
    simp only [reservedAt]
    rfl
  exact performAt k o p s stmt

theorem effects (k : Nat) (o : Heap.Oracle) (p : Schema.Program) (f : Func)
    (s : HostBox.Memory obs) (stack : Raw.Spine Raw.Window) :
    effectAt Raw.machine (engine obs o) p f (memory k s) stack =
      answer k (effectAt Raw.machine (engine obs (rebaseOracle k o)) p f s stack) := by
  cases stack with
  | nil => rfl
  | cons frame _ =>
    cases frame with
    | block u =>
      simp only [effectAt]
      split
      · exact reserveAt k o p s _
      rfl
    | loop _ phase _ =>
      cases phase <;> first | rfl | exact plainAt k s _


#print axioms plainAt
#print axioms performAt
#print axioms reserveAt
#print axioms effects
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
