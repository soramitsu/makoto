import HostMixedInventory

/-! Choose the worker service once for the reviewed parent input.
    Every live task can step, including at short budgets. Any remaining
    scheduler fault must be an explicit failure of a live dispatch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 8192


namespace Startup
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Mutex.Accept.Choices (Forced)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}

open Rounds
variable {worker : Raw.Budget} {o : Heap.Oracle} {chain : Mutex.Chain} {t : Mutex.Table}

theorem everyJob (seen : Entry.inspect bs = some (p,chain))
    (mu : o 0 = true) (atom : o 1 = true)
    (path : Tasks.Reachable (selectedRun p worker o) (.running (chain.finished o)) (.running t)) :
    Joint t ∧ Rounds.Suffix p (selectedRun p worker o) (chain.finished o) t ∧
      (∀ i tag w, t.tasks.read i = some (.live tag w) →
        ∃ out, Tasks.Fire (selectedRun p worker o) t i tag
          ((selectedRun p worker o).dispatch w) out) ∧
      ∀ log, Log (selectedRun p worker o) (chain.finished o) log t → Counter t (tally log) := by
  have steps := (rules p worker o).1
  obtain ⟨final,trail,count⟩ := (inventory seen mu atom).tracked steps path
  have place := aligned seen mu atom worker _ path
  refine ⟨final,trail,fun _ _ _ live => final.enabled steps place live,?_⟩
  intro log proof
  simpa only [Nat.zero_add] using count log proof 0 (cells seen o).2

def NoReport (p : Schema.Program) (chain : Mutex.Chain) (worker : Raw.Budget) : Prop :=
  ∀ o : Heap.Oracle, o 0 = true → o 1 = true → ∀ why,
    ¬ Reported (selectedRun p worker o) (chain.finished o) why

theorem reports (seen : Entry.inspect bs = some (p,chain)) :
    PendingJobs p chain (continuation p worker) ↔ NoReport p chain worker := by
  constructor
  · intro safe o mu atom why report
    have eq := (inventory seen mu atom).reports (why := why) (rules p worker o).1
      (aligned seen mu atom worker)
    exact (safe o mu atom _ (eq.mpr report)).1 why rfl
  · intro clear o mu atom
    dsimp only
    intro z path
    change Tasks.Reachable (selectedRun p worker o) _ z at path
    refine ⟨?_,?_⟩
    · rintro why rfl
      have eq := (inventory seen mu atom).reports (why := why) (rules p worker o).1
        (aligned seen mu atom worker)
      exact clear o mu atom why (eq.mp path)
    · rintro r rfl
      obtain ⟨live,_,fire,_⟩ := everyJob seen mu atom path
      obtain ⟨q,parent⟩ := live.jobs.parent
      obtain ⟨z,step⟩ := fire _ _ _ parent
      exact ⟨z,.schedule parent step⟩

theorem workerService (ok : echo bs = some p) (ready : check p = true)
    (seen : Entry.inspect bs = some (p,chain))
    (same : drivers emptyObs root = workerTail p rootRequest worker) :
    Certified bs p drivers ↔ NoReport p chain worker ∧ Jobs bs p drivers ∧
      Unrecorded bs p drivers := by
  rw [operational (rest := continuation p worker) ok ready seen same,reports seen]

#print axioms everyJob
#print axioms reports
#print axioms workerService
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
