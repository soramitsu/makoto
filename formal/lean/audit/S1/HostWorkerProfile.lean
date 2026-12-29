import HostWorkerInstalled
import HostMixedSoloConfigured

/-! Use the driver installed for the actual caller and retain the
    selection bounds when only the parent gains ordinary recovery
    transitions. No correspondence on auxiliary wrapper fields is needed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor Entry Dispatch.Rules.Levels Coverage Transcript.Startup
open Dispatch.Rules.Levels.Rounds (NoForkOrJoin)
variable {pick : Profiles.Policy} {minimum extra : Nat} {prior : Drivers}
    {a : HostReserve.VC.Input} {o : Heap.Oracle} {new : Mutex.Machine}

theorem profileRules (code : layout p = true) (entry : clearEntry p = true)
    (caller : Profiles.caller a) (i : Nat) (rs : Machine.Tape emptyObs) :
    ListenerRules p b (Constructor.machine p (HostReserve.VC.actual (Profiles.atStep a i) o rs).budget o
      (Offset.Alone.configured pick p minimum extra b prior emptyObs (Profiles.atStep a i))) := by
  rw [Offset.Alone.issuedAt caller i rs]
  exact waiterRules (a := HostReserve.VC.actual a (Profiles.selected pick a) rs) (depth := a.budget.depth)
    (minimum := minimum) (slice := extra+1) (k := i) (o := o) code entry

theorem ordinaryIssue {act : Mutex.Act} (allowed : NoForkOrJoin act) :
    Issues p q act := by
  cases act <;> first | contradiction | exact ⟨trivial,trivial⟩

theorem ListenerRules.replace (law : ListenerRules p b m)
    (worker : ∀ w, w.ctrl.live.fid ≠ 10 → new.dispatch w = m.dispatch w)
    (main : ∀ w, w.ctrl.live.fid = 10 →
      new.dispatch w = m.dispatch w ∨ NoForkOrJoin (new.dispatch w)) :
    ListenerRules p b new := by
  refine ⟨law.code,law.entry,?_,?_,?_⟩
  · intro w fresh
    rw [worker w (by rw [(fresh.initial law.entry).1];decide)]
    exact law.first w fresh
  · intro w run
    rw [worker w (by rw [run.actor];decide)]
    exact law.later w run
  intro w
  by_cases parent : w.ctrl.live.fid = 10
  · rcases main w parent with same|localOp
    · rw [same]
      exact law.birth w
    exact ordinaryIssue localOp
  rw [worker w parent]
  exact law.birth w

#print axioms profileRules
#print axioms ordinaryIssue
#print axioms ListenerRules.replace

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
