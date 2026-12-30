import HostTaskClockAdmitted

/-! Account for the schedule that lets the parent keep running after
    conversion. A single service covering both replies has to meet
    the stronger of their two bounds. The admitted worker may also
    run first and neither branch loses any suffix duties. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Transcript.Startup (After JobSafe)
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {z : Delivery} {v : Mutex.Start} {minimum slice : Nat} {y : Denial}

theorem Prepared.admitCost (h : Prepared bs p a s worker z) (ok : admitted p z = some v)
    (all : After (renew p a minimum slice worker) (.running ((z.fork s).resume 1 10 z.parent))
      (JobSafe (renew p a minimum slice worker))) : 79 ≤ minimum ∨ 15 ≤ slice := by
  apply Classical.byContradiction
  intro short
  have run := h.newAdmit ok minimum slice
  rw [if_neg short] at run
  have fail : Tasks.Step (renew p a minimum slice worker)
      (.running ((z.fork s).resume 1 10 z.parent)) (.fault .limit) := by
    apply Tasks.Step.schedule ((z.pair s).left z.parent).parent
    rw [run]
    exact .fault
  exact (all _ (.step .refl fail)).1 .limit rfl

theorem Denied.both (h : Denied bs p a s worker z y) (ok : admitted p z = some v)
    (size : 5 ≤ slice) (minimum : Nat) :
    duties p a s worker z minimum slice ↔
      (83 ≤ minimum ∨ (79 ≤ minimum ∧ 14 ≤ slice) ∨ 15 ≤ slice) ∧
        restarts (renew p a minimum slice worker) s z y := by
  rw [h.newDuties size]
  constructor
  · rintro ⟨denied,jobs⟩
    have paid := h.prepared.admitCost ok jobs.2.1
    exact ⟨by omega,jobs⟩
  · exact fun jobs => ⟨by have fits := jobs.1;omega,jobs.2⟩


#print axioms Prepared.admitCost
#print axioms Denied.both
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
