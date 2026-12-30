import HostMixedUnresolved
import HostTaskClockAdmittedBudget

/-! A scheduler can decline the first spawn regardless of the
    allocation oracle. Do not quantify over the deterministic stop,
    close and counter steps after this answer. Keep the later copy
    and both continuations of a successful spawn. -/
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

def firstClock (p : Schema.Program) (z : Clock.Delivery) (minimum slice : Nat) :=
  match Clock.admitted p z with
  | none => 83 ≤ minimum ∨ 14 ≤ slice
  | some _ => 83 ≤ minimum ∨ (79 ≤ minimum ∧ 14 ≤ slice) ∨ 15 ≤ slice

def nextDuties (p : Schema.Program) (a : HostBox.Request emptyObs)
    (r : Clock.Setup) (worker : Raw.Budget) (minimum slice : Nat) : Prop :=
  match Clock.prepareDelivery p a r worker with
  | none => Clock.Clear p a r minimum slice worker
  | some x =>
    match Clock.deny p a r x with
    | none => Clock.duties p a r worker x minimum slice
    | some y =>
      firstClock p x minimum slice ∧ Clock.restarts (Clock.renew p a minimum slice worker) r x y

theorem refusal (seen : Clock.setup bs a = some (p,r)) (size : 5 ≤ slice) :
    Profiles.suffix p a r worker minimum slice ↔ nextDuties p a r worker minimum slice := by
  unfold Profiles.suffix nextDuties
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
      | none => exact declined.newDuties size minimum
      | some u => exact declined.both yes size minimum

def Repeat (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  ∀ fd report, listen bs fd = some (p,report) → ∀ rs, agrees rs report.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ r, Clock.setup bs (packet pick n rs) = some (p,r) →
      nextDuties p (packet pick n rs) r worker minimum slice

theorem repeatIff (size : 5 ≤ slice) :
    Renewed pick bs p minimum slice worker ↔ Repeat pick bs p minimum slice worker := by
  constructor
  · intro safe fd report read rs same good n fuel r seen
    exact (refusal seen size).mp (safe fd report read rs same good n fuel r seen)
  · intro safe fd report read rs same good n fuel r seen
    exact (refusal seen size).mpr (safe fd report read rs same good n fuel r seen)

theorem service (ok : echo bs = some p) (ready : check p = true)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (size : 5 ≤ extra+1) (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      ((Repeat pick bs p minimum (extra+1) worker ∧ Answers.Missing pick bs p base steps) ∧
        Answers.Outstanding pick bs p base steps) ∧ OutsideAtZero bs p base :=
  (Answers.remainder ok ready valid room size prior steps).trans
    (and_congr (and_congr (and_congr (repeatIff size) Iff.rfl) Iff.rfl) Iff.rfl)


#print axioms refusal
#print axioms repeatIff
#print axioms service
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
