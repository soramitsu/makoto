import HostMixedPostLaunch

/-! Local task obligations after the first shared copy. The caller
    supplies a task invariant at the launch frame and two cells.
    No premise quantifies over reachable schedules or oracle changes. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Entry.Transcript (listen agrees turns)
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

namespace Local
abbrev Contract := Tasks.Spec Mutex.Start Raw.Full.Value

variable {p : Schema.Program} {bs : List UInt8} {a : HostBox.Request emptyObs}
    {m : Mutex.Machine} {s : Clock.Setup} {spec : Contract} {worker : Raw.Budget}
    {pick : Profiles.Policy} {minimum slice extra : Nat}

structure Goals (m : Mutex.Machine) (s : Clock.Setup) (spec : Contract) : Prop where
  parent : spec.frame 10 s.launch
  mutex : spec.cell 2 s.mu
  atomic : spec.cell 3 s.count
  rules : Tasks.AllGoals m spec
  closed : ∀ tag q, spec.frame tag q → ∀ w, ¬ Source q w

theorem start (h : Goals m s spec) :
    Tasks.Pool.Valid spec 10 (Guard.launch s) := by
  constructor
  · have eq : (Guard.launch s).tasks =
        Tasks.Table.empty.push (.live 10 s.launch) := by
      simp [Guard.launch,Clock.Setup.table,Clock.installed,Clock.pool,Tasks.Pool.resume,
        Tasks.Table.put,Tasks.Table.push,Tasks.Table.empty]
      funext j
      by_cases here : j = 1 <;> simp [here]
    rw [eq]
    exact (Tasks.Table.valid_empty _).push ⟨fun _ => rfl,h.parent⟩
  · exact ((Tasks.Table.valid_empty _).push h.mutex).push h.atomic

theorem preserve (h : Goals m s spec) {z : PoolState emptyObs}
    (path : Tasks.Reachable m (.running (Guard.launch s)) z) :
    Tasks.State.valid spec 10 z := by
  induction path with
  | refl => exact start h
  | step _ move ih => exact move.preserves h.rules ih

theorem silence (h : Goals m s spec) (scope : inspect p = true) (b : Raw.Budget) :
    Silent p m s b := by
  apply silentFromSlots scope
  intro r path j t v live
  have valid : Tasks.Pool.Valid spec 10 r := preserve h path
  exact h.closed t v (valid.tasks.2 _ _ live).2.2

theorem safe (seen : Clock.setup bs a = some (p,s))
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (h : Goals (Clock.renew p a minimum slice worker) s spec) :
    let machine := Clock.renew p a minimum slice worker
    After machine (.running (Guard.launch s)) (JobSafe machine) := by
  have ops := Clock.renewRules p a minimum slice worker
  obtain ⟨joint,slots⟩ := Guard.atLaunch (Clock.ready seen) valid
  apply (Guard.noReports ops joint slots).mpr
  intro why report
  exact preserve h ((Guard.reachedFault ops joint slots).mpr report)

def TasksAt (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  ∀ fd rep, listen bs fd = some (p,rep) → ∀ tape, agrees tape rep.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ x, Clock.setup bs (packet pick n tape) = some (p,x) →
      ∃ law, Goals (Clock.renew p (packet pick n tape) minimum slice worker) x law

theorem launch (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (scope : inspect p = true) (paid : 57 ≤ max minimum (38+(extra+1)))
    (localGoals : TasksAt pick bs p minimum (extra+1) worker) :
    Launched pick bs p minimum (extra+1) worker := by
  intro fd rep read tape same pos n fuel x seen
  obtain ⟨law,h⟩ := localGoals fd rep read tape same pos n fuel x seen
  refine ⟨paid,?_⟩
  intro i _
  exact (quiet (Clock.ready seen) (Nat.zero_lt_succ extra) (silence h scope _)).mpr
    (safe seen valid h)

theorem remaining (ok : echo bs = some p) (ready : check p = true)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (scope : inspect p = true) (room : 38 ≤ minimum)
    (paid : 57 ≤ max minimum (38+(extra+1)))
    (localGoals : TasksAt pick bs p minimum (extra+1) worker) (prior : Drivers) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔ Unprepared pick bs p base ∧ OutsideAtZero bs p base := by
  have done := launch valid scope paid localGoals
  exact (launchCertificate ok ready room extra prior).trans
    (and_congr (and_iff_right done) Iff.rfl)

#print axioms start
#print axioms preserve
#print axioms silence
#print axioms safe
#print axioms launch
#print axioms remaining
end Local
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
