import HostMixedObservationEntry

/-! A task driver may be transported between observation functions.
    The transport preserves and reflects the complete runtime
    judgment, including faults and progress of all reachable states. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

open Tasks.Transport (Agrees)
variable {m : Driver obs} {d : Driver target}

theorem atHandoff (p : Schema.Program) (a : HostBox.Request obs) (q : Node obs)
    (agree : Agrees (node target) m d) :
    Runtime p (retape target a) d (.handoff (node target q)) ↔ Runtime p a m (.handoff q) := by
  have h := constructor p a.budget a.oracle agree
  have init : Tasks.Transport.state (node target) (Tasks.initial a.fid q : PoolState obs) =
      Tasks.initial a.fid (node target q) := by
    simp only [Tasks.initial,Tasks.Transport.state,Tasks.Transport.pool,Tasks.Transport.extendJobs]
    rfl
  have eq := replay (x := Tasks.initial a.fid q) h
  rw [init] at eq
  exact eq

theorem runtimeAt (read : Raw.decodeAll bs = some p) (ok : accepts p = true)
    (a : HostBox.Request obs) (agree : Agrees (node target) m d) :
    Runtime p (retape target a) d (Dispatch.read bs (retape target a)) ↔
      Runtime p a m (Dispatch.read bs a) := by
  rw [readAt read ok]
  cases Dispatch.read bs a with
  | ordinary out => cases out <;> exact Iff.rfl
  | handoff q => exact atHandoff p a q agree

open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (emptyObs)

def Base (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) :=
  ∀ a, Awake a → a.next = 0 → ∀ rs o,
    let req := actual a o rs
    Runtime p req (drivers emptyObs a) (Dispatch.read bs req)

def Same (drivers : Drivers) :=
  ∀ a, Awake a → a.next = 0 → ∀ obs, obs ≠ emptyObs →
    Agrees (node emptyObs) (drivers obs a) (drivers emptyObs a)

theorem reduce {drivers : Drivers} (read : Raw.decodeAll bs = some p)
    (ok : accepts p = true) (agreement : Same drivers) :
    Offset.AtZero bs p drivers ↔ Base bs p drivers := by
  constructor
  · exact fun all a awake zero => all a awake zero emptyObs
  intro base a awake zero obs rs o
  by_cases same : obs = emptyObs
  · subst obs
    exact base a awake zero rs o
  exact (runtimeAt read ok (actual a o rs) (agreement a awake zero obs same)).mp
    (base a awake zero (tape emptyObs rs) o)

#print axioms atHandoff
#print axioms runtimeAt
#print axioms reduce
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
