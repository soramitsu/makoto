import HostMixedCursorEntry
import HostMixedZero

/-! Reduce every caller, observation function, tape and allocation
    stream to a zero-based check. At a handoff the constructor still
    sees the original oracle. The transport preserves the entire task
    relation in both directions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC (actual)
variable {base : Drivers} {x : HostReserve.VC.Input}

theorem atHandoff (p : Schema.Program) (a : HostBox.Request obs)
    (q : Node obs) (m : Driver obs) :
    Runtime p a (shift a.next m) (.handoff (add a.next q)) ↔
      Runtime p (origin a) m (.handoff q) := by
  have h := constructor p a.budget a.oracle (shifted a.next m)
  have init : Tasks.Transport.state (add a.next) (Tasks.initial a.fid q : PoolState obs) =
      Tasks.initial a.fid (add a.next q) := by
    simp only [Tasks.initial,Tasks.Transport.state,Tasks.Transport.pool,Tasks.Transport.extendJobs]
    rfl
  have eq := replay (x := Tasks.initial a.fid q) h
  rw [init] at eq
  exact eq

theorem runtimeAt (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (m : Driver obs) :
    Runtime p a (shift a.next m) (Dispatch.read bs a) ↔
      Runtime p (origin a) m (Dispatch.read bs (origin a)) := by
  rw [readAt bs a]
  cases Dispatch.read bs (origin a) with
  | ordinary out => cases out <;> exact Iff.rfl
  | handoff q => exact atHandoff p a q m

def AtZero (bs : List UInt8) (p : Schema.Program) (base : Drivers) : Prop :=
  ∀ x, Awake x → x.next = 0 → ∀ obs rs o,
    let req := actual x o rs
    Runtime p req (base obs x) (Dispatch.read bs req)

theorem everyCursor : All bs p (relative base) ↔ AtZero bs p base := by
  constructor
  · intro all x active zero obs rs o
    have h := (runtimeAt bs p (actual x o rs) (base obs {x with next := 0})).mp
      (all x active obs rs o)
    have same : origin (actual x o rs) = actual x o rs := by
      simp [origin,actual,zero]
    rw [same] at h
    have orig : {x with next := 0} = x := by rw [← zero]
    rw [orig] at h
    exact h
  intro atZero x active obs rs o
  apply (runtimeAt bs p (actual x o rs) (base obs {x with next := 0})).mpr
  exact atZero {x with next := 0} active rfl obs rs (rebaseOracle x.next o)

theorem absolute (ok : echo bs = some p) (ready : check p = true) (base : Drivers) :
    Certified bs p (relative base) ↔ AtZero bs p base :=
  (certificate ok ready base).trans (partition.symm.trans everyCursor)


#print axioms atHandoff
#print axioms runtimeAt
#print axioms everyCursor
#print axioms absolute
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
