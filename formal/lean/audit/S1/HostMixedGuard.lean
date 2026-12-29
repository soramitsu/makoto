import HostMixedSelected
import HostTaskClockBound

/-! A checked parent action can stop early, return, or resume with
    the same mutex slot. Every other action agrees with the underlying
    worker scheduler. A changed allocation oracle affects publication only. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8192


namespace Startup.Guard
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Rounds
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}
    {m base : Mutex.Machine} {r t : Mutex.Table} {b worker : Raw.Budget}
    {a : HostBox.Request emptyObs} {o : Heap.Oracle} {q : Mutex.Start} {act : Mutex.Act}

inductive Effect (q : Mutex.Start) (old : Mutex.Act) : Mutex.Act → Prop where
  | same : Effect q old old
  | fault (why) : Effect q old (.fault why)
  | ret (v) : Effect q old (.ret v)
  | next (w : Mutex.Start) (keep : w.aux 1 = q.aux 1) : Effect q old (.next w)

theorem cut {n : Nat} {other : Mutex.Act} (h : Effect q act other) :
    Effect q act (Clock.bound b q n other).action := by
  unfold Clock.bound
  split
  · exact .fault _
  split
  · exact .fault _
  exact h

theorem branch {k : Tasks.Kind} :
    Effect q act (Clock.option p b q k).action := by
  unfold Clock.option
  split
  · rename_i pair ok
    apply cut
    obtain ⟨w,val⟩ := pair
    cases val with
    | none => exact .next w (sameSlot ok)
    | some v => exact .ret v
  · obtain ⟨why,eq⟩ := Clock.diagnostic p b q k
    rw [eq]
    exact .fault _

theorem ordinary : Effect q act (Clock.ordinary b q act).action := by
  cases act with
  | next w => exact cut .same
  | spawn _ _ _ => exact cut .same
  | fault why => exact .same
  | _ =>
    simp only [Clock.ordinary]
    split
    · exact .fault _
    · exact .same

theorem classify : Effect q act (Clock.classify p b q act).action := by
  unfold Clock.classify
  split
  · exact .same
  split
  · exact .fault _
  split
  · exact branch
  split
  · exact branch
  exact ordinary

def guardedRun (p : Schema.Program) (a : HostBox.Request emptyObs)
    (worker : Raw.Budget) (o : Heap.Oracle) :=
  machine p a.budget o (Clock.checkedTail p a worker)

theorem actions (p : Schema.Program) (a : HostBox.Request emptyObs) (worker : Raw.Budget)
    (o : Heap.Oracle) (q : Mutex.Start) :
    Effect q ((machine p a.budget o (workerTail p a worker)).dispatch q)
      ((guardedRun p a worker o).dispatch q) := by
  simp only [guardedRun,machine,driver,Constructor.fallback,Clock.checkedTail]
  split
  · exact .same
  split
  · exact .same
  exact classify

#print axioms cut
#print axioms branch
#print axioms ordinary
#print axioms classify
#print axioms actions
end Startup.Guard
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
