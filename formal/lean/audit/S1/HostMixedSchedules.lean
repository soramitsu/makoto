import HostMixedRefusal
import HostMixedCeilings
import HostTaskClockTwoTurns

/-! Combine the allocation and task cuts. A missing observation
    keeps its earlier obligation. No branch disappears on an
    unsupported worker dispatch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Entry.Transcript (listen agrees turns)
variable {worker : Raw.Budget} {minimum slice extra : Nat} {pick : Profiles.Policy}
    {a : HostBox.Request emptyObs} {r : Clock.Setup}

def schedules (p : Schema.Program) (a : HostBox.Request emptyObs)
    (r : Clock.Setup) (worker : Raw.Budget) (minimum slice : Nat) : Prop :=
  let m := Clock.renew p a minimum slice worker
  match Clock.prepareDelivery p a r worker with
  | none => Clock.Clear p a r minimum slice worker
  | some x =>
    match Clock.deny p a r x with
    | none => Clock.duties p a r worker x minimum slice
    | some y =>
      firstClock p x minimum slice ∧
        match Clock.admitted p x, Clock.increment m x with
        | some v, some cont => Clock.plans m r x y v cont
        | _, _ => Clock.restarts m r x y

theorem refineNext (seen : Clock.setup bs a = some (p,r)) (size : 5 ≤ slice) :
    nextDuties p a r worker minimum slice ↔ schedules p a r worker minimum slice := by
  unfold nextDuties schedules
  cases prepared : Clock.prepareDelivery p a r worker with
  | none => exact Iff.rfl
  | some x =>
    dsimp only
    cases no : Clock.deny p a r x with
    | none => exact Iff.rfl
    | some y =>
      have made : Clock.delivery bs a worker = some (p,r,x) := by
        simp [Clock.delivery,seen,prepared]
      have declined := (Clock.preparedDelivery made).denied no
      dsimp only
      unfold firstClock
      cases yes : Clock.admitted p x with
      | none => exact Iff.rfl
      | some u =>
        cases act : Clock.increment (Clock.renew p a minimum slice worker) x with
        | none => exact Iff.rfl
        | some cont =>
          exact (declined.both yes size minimum).symm.trans
            (declined.allTurns yes size act)

def Runs (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  ∀ fd report, listen bs fd = some (p,report) → ∀ rs, agrees rs report.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ r, Clock.setup bs (packet pick n rs) = some (p,r) →
      schedules p (packet pick n rs) r worker minimum slice

theorem runsIff (size : 5 ≤ slice) :
    Renewed pick bs p minimum slice worker ↔ Runs pick bs p minimum slice worker := by
  rw [repeatIff size]
  constructor
  · intro safe fd report read rs same good n fuel r seen
    exact (refineNext seen size).mp (safe fd report read rs same good n fuel r seen)
  intro safe fd report read rs same good n fuel r seen
  exact (refineNext seen size).mpr (safe fd report read rs same good n fuel r seen)

theorem scheduled (ok : echo bs = some p) (ready : check p = true)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true) (scope : Answers.inspect p = true)
    (room : 57 ≤ minimum) (size : 5 ≤ extra+1) (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      ((Runs pick bs p minimum (extra+1) worker ∧ Answers.Missing pick bs p base steps) ∧
        Answers.ClockRanges pick bs p minimum (extra+1) worker steps) ∧ OutsideAtZero bs p base :=
  (Answers.uniformCertificate ok ready valid scope room size prior steps).trans
    (and_congr (and_congr (and_congr (runsIff size) Iff.rfl) Iff.rfl) Iff.rfl)

#print axioms refineNext
#print axioms runsIff
#print axioms scheduled
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
