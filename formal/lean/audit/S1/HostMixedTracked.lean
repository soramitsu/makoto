import HostMixedOperations

/-! Every selected live task can advance, and every fault is
    reported by a dispatch. The proof includes timeouts as faults. -/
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

variable {xs : List (Nat × Mutex.Act)} {n : Nat} {why : Raw.Full.Fault}

theorem inheritPool (ops : Operations p worker m) (path : Log m r xs t)
    (before : Carrying r) : Carrying t := by
  induction path with
  | start => exact before
  | record _ live fire ih => exact carried ops ih live fire

theorem tallyCount (ops : Operations p worker m) (path : Log m r xs t)
    (start : Counter r n) : Counter t (n + tally xs) := by
  induction path with
  | start => exact start
  | record _ live fire ih =>
    rw [tally_append,← Nat.add_assoc]
    simp only [tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact counterFire (ops.cells _).2 ops.wrap fire ih

theorem preserve (ops : Operations p worker m) (start : Joint r) (slots : SlotMap r.tasks)
    (path : Tasks.Reachable m (.running r) (.running t)) :
    Joint t ∧ Located m t ∧ Rounds.Suffix p m r t ∧
      ∀ log, Log m r log t → ∀ n, Counter r n → Counter t (n + tally log) := by
  obtain ⟨xs,seen⟩ := logExists path
  obtain ⟨x,y,inv⟩ := start.state
  obtain ⟨n,cell⟩ := start.count
  obtain ⟨u,v,stats,_⟩ := seen.statistics ops.cells inv
  exact ⟨⟨inheritPool ops seen start.jobs,⟨u,v,stats⟩,
    ⟨_,tallyCount ops seen cell⟩⟩,(seen.slots ops.slots slots).located ops.cells,
    seen.suffixOf ops.birth start.jobs.toRoster,fun _ log _ old => tallyCount ops log old⟩

theorem enabled (ops : Operations p worker m) (start : Joint r) (slots : SlotMap r.tasks)
    (path : Tasks.Reachable m (.running r) (.running t))
    {i tag : Nat} (live : t.tasks.read i = some (.live tag q)) :
    ∃ out, Tasks.Fire m t i tag (m.dispatch q) out := by
  obtain ⟨joint,location,_⟩ := preserve ops start slots path
  exact enabledAction (ops.cells _).1 (ops.birth _) (ops.cells _).2 (location _ _ _ live) joint

theorem reachedFault (ops : Operations p worker m) (start : Joint r) (slots : SlotMap r.tasks) :
    Tasks.Reachable m (.running r) (.fault why) ↔ Reported m r why := by
  constructor
  · intro path
    cases path with
    | step prior move =>
      cases move with
      | schedule live fire =>
        obtain ⟨joint,location,_⟩ := preserve ops start slots prior
        exact ⟨_,_,_,_,prior,live,explicitFault (ops.cells _).1 (location _ _ _ live) joint fire⟩
  · rintro ⟨t,i,tag,q,path,live,bad⟩
    exact path.step (.schedule live (by rw [bad];exact .fault))

theorem noReports (ops : Operations p worker m) (start : Joint r) (slots : SlotMap r.tasks) :
    After m (.running r) (JobSafe m) ↔ ∀ why, ¬ Reported m r why := by
  constructor
  · intro safe why report
    exact (safe _ ((reachedFault ops start slots).mpr report)).1 why rfl
  · intro clear z path
    refine ⟨?_,?_⟩
    · rintro why rfl
      exact clear why ((reachedFault ops start slots).mp path)
    · rintro table rfl
      obtain ⟨node,live⟩ := (preserve ops start slots path).1.jobs.parent
      obtain ⟨out,fire⟩ := enabled ops start slots path live
      exact ⟨_,.schedule live fire⟩

#print axioms inheritPool
#print axioms tallyCount
#print axioms preserve
#print axioms enabled
#print axioms reachedFault
#print axioms noReports
end Startup.Guard
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
