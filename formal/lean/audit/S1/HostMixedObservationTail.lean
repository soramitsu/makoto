import HostMixedObservationAdmission
import HostTaskRoundProvision
import HostMixedOrigin

/-! Thread the closure property through the new worker budget,
    admission, option branches, cell publication and registration.
    Each fresh id receives the same projected host tape. -/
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

theorem Stable.provision (h : Stable q) (ok : Rounds.provision p worker q = some w) : Stable w := by
  have same := workerChild (Rounds.provisioned ok).2
  exact h.same same

theorem Closed.service (h : Closed (Cycle.driver p a.oracle a.budget worker)) :
    Closed (Rounds.service p a worker) := by
  apply closed.mpr
  intro v start
  simp only [Rounds.service]
  split
  · split
    next ok => exact (start.provision ok).next
    rfl
  exact closed.mp h _ start

theorem Stable.unwrapped (h : Stable q) (ok : unwrap p b q kind = some (w,none)) : Stable w :=
  h.same (by rw [Offset.unchanged ok])

theorem Stable.choose (h : Stable q) (p : Schema.Program) (kind : Tasks.Kind) :
    Kept (Mutex.choose p q kind) := by
  unfold Mutex.choose
  split
  next ok => exact (h.unwrapped ok).next
  all_goals rfl

theorem Closed.choices (h : Closed m) (p : Schema.Program) : Closed (Echo.choices p m) := by
  apply closed.mpr
  intro v start
  simp only [Echo.choices]
  split
  · exact start.choose p _
  split
  · exact start.choose p _
  exact closed.mp h _ start

theorem Closed.workerTail (h : Closed (Cycle.driver p a.oracle a.budget worker)) :
    Closed (Rounds.workerTail p a worker) :=
  ((Closed.service (a := a) h).connected p).choices p

theorem Stable.register (h : Stable q) (p : Schema.Program) (b : Raw.Budget) (d : Request) :
    Kept (.newCell d.cell (registered p b q d)) := by
  have fixed : node emptyObs ∘ registered p b q d = registered p b q d := by
    funext i
    exact (show Stable (registered p b q d i) from h.same rfl).fixed
  rw [Kept,Tasks.Transport.action,fixed]

theorem Closed.machine (h : Closed m) (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle) :
    Closed (Constructor.machine p b o m) := by
  apply closed.mpr
  intro v start
  simp only [Constructor.machine,Constructor.driver,Constructor.fallback]
  split
  · exact start.register p b _
  split
  · rename_i x _
    exact (show Stable (result p b v x o) from start.same rfl).next
  exact closed.mp h _ start

#print axioms Stable.provision
#print axioms Closed.service
#print axioms Stable.unwrapped
#print axioms Stable.choose
#print axioms Closed.choices
#print axioms Closed.workerTail
#print axioms Stable.register
#print axioms Closed.machine
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
