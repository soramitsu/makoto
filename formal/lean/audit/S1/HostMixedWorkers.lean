import HostMixedSchedules
import HostTaskClockWorkerReport

/-! An accepted zero-offset listener needs a working service budget.
    Test the actual tape and chosen allocation oracle without asking
    the caller to reconstruct a matching transcript. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {worker : Raw.Budget} {minimum extra : Nat} {pick : Profiles.Policy}
    {r : Clock.Setup} {rs : Machine.Tape emptyObs} {base : Drivers} {z : Clock.Delivery}

theorem zeroService (ok : echo bs = some p) (ready : check p = true)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (use : Profiles.Uses pick p base minimum worker (.renewable extra)) (fuel : 32 ≤ n)
    (seen : Clock.setup bs (packet pick n rs) = some (p,r))
    (cert : Certified bs p (relative base)) :
    Clock.Clear p (packet pick n rs) r minimum (extra+1) worker := by
  have atZero := everyCursor.mp (partition.mpr ((certificate ok ready base).mp cert))
  obtain ⟨m,_⟩ := cert.2.1
  letI : Meaning := m
  have setup := Clock.ready seen
  obtain ⟨f,_,_,slot,_⟩ := setup.selected
  obtain ⟨_,_,_,out,_⟩ := shape (Transcript.checked ok).2.2 slot
  apply (normalized ready valid slot out room use fuel seen).mp
  intro i paid
  have awake : Awake (input 0 n i) :=
    ⟨rfl,rfl,show 1 < (3 : Nat) by decide,show 1 < i by omega,show 1 < n by omega⟩
  exact atZero _ awake rfl emptyObs rs (chosen pick n)

theorem requiresWorker (ok : echo bs = some p) (ready : check p = true)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (fuel : 32 ≤ n) (seen : Clock.delivery bs (packet pick n rs) worker = some (p,r,z))
    (prior : Drivers) (extra : Nat)
    (cert : Certified bs p (relative (Profiles.install pick p minimum worker (.renewable extra) prior))) :
    Clock.failedWorker p worker z = false := by
  have made := Clock.preparedDelivery seen
  have checked : Clock.setup bs (packet pick n rs) = some (p,r) := by
    simp only [Clock.delivery,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at seen
    obtain ⟨⟨_,_⟩,start,_,_,rfl,rfl,rfl⟩ := seen
    exact start
  exact made.workerRequired (zeroService ok ready valid room (Profiles.installed prior)
    fuel checked cert)

#print axioms zeroService
#print axioms requiresWorker
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset
