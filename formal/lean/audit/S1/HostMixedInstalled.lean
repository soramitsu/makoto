import HostMixedFamilies

/-! Install one driver family for the chosen caller slice. The proof
    compares arbitrary observation functions classically. The service
    itself is executable and does not inspect the host tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192


namespace Startup.Profiles
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {pick : Policy} {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}
    {mode : Service} {worker : Raw.Budget} {minimum n : Nat} {a : HostReserve.VC.Input}
    {tape : Machine.Tape emptyObs} {s : Clock.Setup} {M : Meaning}

noncomputable def install (pick : Policy) (p : Schema.Program) (minimum : Nat)
    (worker : Raw.Budget) (mode : Service) (prior : Drivers) : Drivers := by
  classical
  exact fun obs a =>
    if h : obs = emptyObs then
      if caller a ∧ a.budget.depth = 3 then h.symm ▸ service pick p a minimum worker mode
      else prior obs a
    else prior obs a

theorem installed (prior : Drivers) :
    Uses pick p (install pick p minimum worker mode prior) minimum worker mode := by
  intro a entry depth
  simp [install,entry,depth]

theorem unchanged (use : Uses pick p drivers minimum worker mode) :
    install pick p minimum worker mode drivers = drivers := by
  funext obs a
  by_cases eq : obs = emptyObs
  · subst obs
    by_cases ok : caller a ∧ a.budget.depth = 3
    · simp [install,ok,use a ok.1 ok.2]
    · simp [install,ok]
  · simp [install,eq]

theorem deployed (ok : echo bs = some p) (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (prior : Drivers) :
    let d := install pick p minimum worker mode prior
    Certified bs p d ↔ ReportsClear pick bs p minimum worker mode ∧ Other pick bs p d :=
  certificate ok ready valid room (installed prior)

#print axioms installed
#print axioms unchanged
#print axioms deployed
end Startup.Profiles
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
