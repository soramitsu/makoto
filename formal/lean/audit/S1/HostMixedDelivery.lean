import HostMixedAnchor

/-! From the first shared copy onward, every selected live task
    has a transition. This includes a transition to a reported fault.
    No worker budget, fairness or termination premise is needed. -/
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

variable {s : Clock.Setup} {n : Nat}

abbrev launch (s : Clock.Setup) := s.table.resume 1 10 s.launch

theorem atLaunch (h : Clock.Ready bs p a s) (ready : Package.Echo.Entrants.check p = true) :
    Joint (launch s) ∧ SlotMap (launch s).tasks := by
  obtain ⟨joint,slots⟩ := initial h ready
  have ops : Operations p root.budget (Clock.checkedMachine p (recap a 57) root.budget) :=
    operations p (recap a 57) root.budget a.oracle
  have enough : s.launch.ctrl.ticks ≤ (recap a 57).budget.steps := Nat.le_of_eq h.cost
  have go := ((h.admission (n := 57) (by decide)).accepted enough root.budget).1
  have next : Tasks.Reachable (Clock.checkedMachine p (recap a 57) root.budget)
      (.running s.table) (.running (launch s)) := by
    apply Tasks.Reachable.step Tasks.Reachable.refl
    apply Tasks.Step.schedule s.live
    rw [go]
    exact .next
  obtain ⟨_,trace⟩ := logExists next
  exact ⟨(preserve ops joint slots next).1,trace.slots ops.slots slots⟩

theorem everySelection (h : Clock.Ready bs p a s) (ready : Package.Echo.Entrants.check p = true)
    (paid : 57 ≤ n)
    (path : Tasks.Reachable (Clock.checkedMachine p (recap a n) worker)
      (.running (launch s)) (.running t)) :
    let m := Clock.checkedMachine p (recap a n) worker
    Tasks.Reachable m (Tasks.initial a.fid s.initial) (.running t) ∧
    Joint t ∧ Located m t ∧ Rounds.Suffix p m (launch s) t ∧
      (∀ i tag w, t.tasks.read i = some (.live tag w) →
        ∃ z, Tasks.Fire m t i tag (m.dispatch w) z) ∧
      ∀ log, Log m (launch s) log t → ∀ k, Counter (launch s) k → Counter t (k + tally log) := by
  obtain ⟨joint,slots⟩ := atLaunch h ready
  have ops : Operations p worker (Clock.checkedMachine p (recap a n) worker) :=
    operations p (recap a n) worker a.oracle
  obtain ⟨final,place,trail,tally⟩ := preserve ops joint slots path
  exact ⟨Growth.append (h.launched paid worker).1 path,final,place,trail,
    fun _ _ _ live => enabled ops joint slots path live,tally⟩

theorem reported (h : Clock.Ready bs p a s) (ready : Package.Echo.Entrants.check p = true)
    (n : Nat) (worker : Raw.Budget) :
    let m := Clock.checkedMachine p (recap a n) worker
    After m (.running (launch s)) (JobSafe m) ↔ ∀ why, ¬ Reported m (launch s) why := by
  obtain ⟨joint,slots⟩ := atLaunch h ready
  exact noReports (operations p (recap a n) worker a.oracle) joint slots

#print axioms atLaunch
#print axioms everySelection
#print axioms reported
end Startup.Guard
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
