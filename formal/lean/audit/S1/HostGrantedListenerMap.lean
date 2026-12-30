import HostGrantedSeedRelease

/-! Retape the original listener without changing its control,
    allocation cursor or auxiliary frame. Transfer every observed
    running cut and the initial table to the same service model. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript.Startup
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Shutdown.Joint

variable {p : Schema.Program} {service : HostBox.Request emptyObs} {worker caller : Raw.Budget}
    {minimum slice level : Nat} {pick : Profiles.Policy}


open Passage.Frontier

theorem agreesRaw (ok : Observation.accepts p = true) :
    Tasks.Transport.Agrees (Observation.node emptyObs) (system p pick minimum slice o)
      (raw p pick minimum slice o) := by
  have related := Observation.constructor p root.budget o (Observation.fixed (target := emptyObs)
    (closure (pick := pick) (minimum := minimum) (slice := slice)
      (worker := Raw.EchoBudget.worker) ok root))
  change Tasks.Transport.Agrees _ (Constructor.machine p root.budget o
    (Offset.shift 0 (Observation.lift emptyObs
      (reference p pick minimum slice Raw.EchoBudget.worker root)))) _
  rw [zero]
  simp only [reference,Interrupt.serviceAt,Interrupt.through] at related
  exact related

theorem mappedHandoff (ok : Observation.accepts p = true)
    (path : Tasks.Reachable (system p pick minimum slice o) (Tasks.initial 10 q) (.running r)) :
    Tasks.Reachable (raw p pick minimum slice o) (Tasks.initial 10 (Observation.node emptyObs q))
      (.running (Tasks.Transport.pool (Observation.node emptyObs) r)) := by
  have init : Tasks.Transport.state (Observation.node emptyObs)
      (Tasks.initial 10 q : PoolState emptyObs) = Tasks.initial 10 (Observation.node emptyObs q) := by
    simp only [Tasks.initial,Tasks.Transport.state,Tasks.Transport.pool,Tasks.Transport.extendJobs]
    rfl
  rw [← init]
  exact (Tasks.Transport.reached (agreesRaw ok)).mpr ⟨_,path,rfl⟩

#print axioms agreesRaw
#print axioms mappedHandoff
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
