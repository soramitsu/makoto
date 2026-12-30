import HostMixedObservationTail
import HostTaskClockRenew

/-! Only an option branch may introduce a successor through the
    clock classifier. The longer diagnostic run contributes no
    successor. The remaining branches keep the original action or
    report a fault. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex (Start)
open Mutex (generic)
open Mutex.Accept (runPathAt)
variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat}
    {q w : Start} {o : Heap.Oracle} {worker : Raw.Budget} {a : HostBox.Request emptyObs}
    {m : Mutex.Machine} {act : Mutex.Act} {kind : Tasks.Kind}
variable {minimum slice : Nat}

theorem Kept.bound (h : Kept act) (b : Raw.Budget) (q : Start) (n : Nat) :
    Kept (Clock.bound b q n act).action := by
  unfold Clock.bound
  split
  · rfl
  split
  · rfl
  exact h

theorem Kept.ordinary (h : Kept act) (b : Raw.Budget) (q : Start) :
    Kept (Clock.ordinary b q act).action := by
  unfold Clock.ordinary
  split
  · rfl
  · exact h.bound _ _ _
  · exact h.bound _ _ _
  split
  · rfl
  exact h

theorem diagnostic (p : Schema.Program) (b : Raw.Budget) (q : Start) (kind : Tasks.Kind) :
    Kept (Clock.diagnose p b q kind).action := by
  simp only [Clock.diagnose]
  split
  · split
    · exact Kept.bound (act := .fault .invalid) rfl _ _ _
    · rfl
  rfl

theorem Stable.option (h : Stable q) (p : Schema.Program) (b : Raw.Budget) (kind : Tasks.Kind) :
    Kept (Clock.option p b q kind).action := by
  unfold Clock.option
  split
  · rename_i z hit
    apply Kept.bound
    rcases z with ⟨w,_ | v⟩
    · exact (h.unwrapped hit).next
    · rfl
  exact diagnostic _ _ _ _

theorem Stable.classify (h : Stable q) (keep : Kept act) (p : Schema.Program) (b : Raw.Budget) :
    Kept (Clock.classify p b q act).action := by
  unfold Clock.classify
  split
  · exact keep
  split
  · rfl
  split
  · exact h.option _ _ _
  split
  · exact h.option _ _ _
  exact keep.ordinary _ _

theorem Closed.checkedTail (h : Closed (Rounds.workerTail p a worker)) :
    Closed (Clock.checkedTail p a worker) :=
  closed.mpr fun q start => start.classify (closed.mp h q start) p a.budget

theorem Closed.checkedMachine (h : Closed (Cycle.driver p a.oracle a.budget worker)) :
    Closed (Clock.checkedMachine p a worker) :=
  (Closed.workerTail (a := a) h).checkedTail.machine p a.budget a.oracle

theorem renewClosed (base : ∀ j, Closed (Cycle.driver p a.oracle (recap a j).budget worker)) :
    Closed (Clock.renew p a minimum slice worker) := by
  apply closed.mpr
  intro q start
  let k := Clock.allowedUntil minimum slice q
  exact closed.mp (Closed.checkedMachine (a := recap a k) (base k)) q start

#print axioms Kept.bound
#print axioms Kept.ordinary
#print axioms diagnostic
#print axioms Stable.option
#print axioms Stable.classify
#print axioms Closed.checkedTail
#print axioms Closed.checkedMachine
#print axioms renewClosed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
