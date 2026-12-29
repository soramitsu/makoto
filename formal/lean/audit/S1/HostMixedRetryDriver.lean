import HostMixedPairCertificate
import HostTaskRetryPayment

/-! Install the checked retry operation only on listener requests.
    The first two allocations, service policy and caller clock stay
    unchanged. No fallback obligation is discharged by a missing read. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Prefix
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {pick : Profiles.Policy} {prior : Drivers} {minimum extra : Nat} {worker : Raw.Budget}

noncomputable def adapted (p : Schema.Program) (minimum slice : Nat)
    (base : Drivers) : Drivers := by
  classical
  exact fun obs a =>
    if h : obs = emptyObs then
      if Profiles.caller a ∧ a.budget.depth = 3 then
        h.symm ▸ Listener.listener p 3 minimum slice (base emptyObs a)
      else base obs a
    else base obs a

noncomputable def serviceAt (pick : Profiles.Policy) (p : Schema.Program)
    (minimum extra : Nat) (worker : Raw.Budget) (prior : Drivers) :=
  adapted p minimum (extra+1) (Profiles.install pick p minimum worker (.renewable extra) prior)

theorem present (pick : Profiles.Policy) (p : Schema.Program)
    (minimum extra : Nat) (worker : Raw.Budget) (prior : Drivers)
    (n i : Nat) (rs : Machine.Tape emptyObs) :
    serviceAt pick p minimum extra worker prior emptyObs (input 0 n i) =
      Listener.listener p 3 minimum (extra+1)
        (Clock.renew p (packet pick n rs) minimum (extra+1) worker) := by
  have caller : Profiles.caller (input 0 n i) := ⟨rfl,rfl⟩
  have depth : (input 0 n i).budget.depth = 3 := rfl
  simp only [serviceAt,adapted,if_pos (And.intro caller depth)]
  rw [issued (Profiles.installed prior) n i rs]
  rfl

theorem installed (prior : Drivers) :
    Starts pick bs p (serviceAt pick p minimum extra worker prior) minimum (extra+1) worker := by
  intro fd report read rs same yes n fuel x checked i wide
  rw [present pick p minimum extra worker prior n i rs]
  exact fun _ early => Listener.unchanged early

theorem qualified (ok : echo bs = some p) (ready : check p = true) (room : 38 ≤ minimum)
    (pick : Profiles.Policy) (extra : Nat) (worker : Raw.Budget) (prior : Drivers) :
    let base := serviceAt pick p minimum extra worker prior
    Certified bs p (relative base) ↔
      (SocketCases pick bs p base ∧ Fallback pick bs p base) ∧ OutsideAtZero bs p base :=
  replacement ok ready (installed prior) room (Nat.zero_lt_succ extra)


#print axioms present
#print axioms installed
#print axioms qualified
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Prefix
