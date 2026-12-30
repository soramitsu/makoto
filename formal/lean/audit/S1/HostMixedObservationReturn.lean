import HostMixedObservationRenew
import HostMixedObservationCounter
import HostCellOptionDispatch

/-! Restoring the parent after a launch may move, charge a
    counter, or return to the loop. Follow the realized effects
    on each arm. Rechecking a worker entry retains its tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex (Start)
open Mutex (generic)
open Mutex.Accept (runPathAt)
open Listener
open Mutex.Accept.Continuous
variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat}
    {q w : Start} {o : Heap.Oracle} {worker : Raw.Budget} {a : HostBox.Request emptyObs}
    {m : Mutex.Machine} {act : Mutex.Act} {u : Start} {level minimum slice : Nat}

theorem liveSuffix {s t : HostBox.Memory emptyObs} {c y : Raw.Config Raw.Window}
    (path : Live Raw.machine (generic o) p f b n c s y t) :
    ∃ k ≤ n, t.host.tape = fun j => s.host.tape (k+j) := by
  induction path with
  | here => exact ⟨0,Nat.le_refl _,by simp⟩
  | more go _ ih =>
    obtain ⟨k,le,eq⟩ := ih
    rcases genericTape go.1 with kept | consumed
    · exact ⟨k,by omega,by rw [eq,kept]⟩
    refine ⟨k+1,by omega,?_⟩
    rw [eq,consumed]
    funext j
    simp only [Machine.tail]
    rw [show k+j+1 = k+1+j by omega]

theorem Stable.travel {ops : List Nat} (h : Stable q)
    (step : Again.Moved b p ops q u) : Stable u := by
  obtain ⟨_,_,path⟩ := step.actual
  obtain ⟨_,_,suffix⟩ := liveSuffix (path (fun _ => false))
  exact h.suffix suffix

theorem Stable.restore (h : Stable q)
    (step : Configured.restore p b q = some act) : Kept act := by
  cases Configured.restored step with
  | answer ran => exact (h.data ran.kept).next
  | failure _ paid => exact charge (h.travel paid.closed)
  | loop _ path => exact (h.travel path).next

theorem Closed.enable (h : Closed m) (p : Schema.Program) (b : Raw.Budget) :
    Closed (Duration.enable p b m) := by
  apply closed.mpr
  intro v start
  rcases Duration.possible v p b m with old | ⟨_,w,step,activated⟩
  · rw [old]
    exact closed.mp h _ start
  rw [step]
  exact (start.same (workerChild activated.replay)).next

theorem Closed.repeatAt (h : Closed m) (p : Schema.Program) (level minimum slice : Nat) :
    Closed (Configured.repeatAt p level minimum slice m) := by
  apply closed.mpr
  intro v start
  simp only [Configured.repeatAt]
  cases hit : Configured.restore p (Configured.time level minimum slice v) v with
  | none => exact closed.mp h _ start
  | some step => exact start.restore hit

#print axioms liveSuffix
#print axioms Stable.travel
#print axioms Stable.restore
#print axioms Closed.enable
#print axioms Closed.repeatAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
