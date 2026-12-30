import HostMixedInstalled
import HostTaskClockRenewFork

/-! For every captured setup, split off both choices of the first
    launch and both enabled first moves on admission. If preparation
    failed, preserve the full fault check from the original launch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Startup.Profiles
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {pick : Policy} {p : Schema.Program} {bs : List UInt8}
    {worker : Raw.Budget} {minimum extra : Nat} {a : HostBox.Request emptyObs} {s : Clock.Setup}

def suffix (p : Schema.Program) (a : HostBox.Request emptyObs)
    (s : Clock.Setup) (worker : Raw.Budget) (minimum slice : Nat) : Prop :=
  match Clock.prepareDelivery p a s worker with
  | none => Clock.Clear p a s minimum slice worker
  | some x => Clock.duties p a s worker x minimum slice

theorem delivered (seen : Clock.setup bs a = some (p,s))
    (valid : Package.Echo.Entrants.check p = true) (size : 5 ≤ extra+1) :
    (Service.renewable extra).clear p a s minimum worker ↔
      suffix p a s worker minimum (extra+1) := by
  unfold suffix
  cases made : Clock.prepareDelivery p a s worker with
  | none => exact Iff.rfl
  | some x =>
    have both : Clock.delivery bs a worker = some (p,s,x) := by
      simp [Clock.delivery,seen,made]
    exact (Clock.preparedDelivery both).dutiesIff valid size

def Suffixes (pick : Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  ∀ a, caller a → ∀ tape s, Clock.setup bs (actual a (selected pick a) tape) = some (p,s) →
    suffix p (actual a (selected pick a) tape) s worker minimum slice

theorem renewedCertificate (ok : echo bs = some p) (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true) (room : 57 ≤ minimum)
    (size : 5 ≤ extra+1) (prior : Drivers) :
    let d := install pick p minimum worker (.renewable extra) prior
    Certified bs p d ↔ Suffixes pick bs p minimum (extra+1) worker ∧ Other pick bs p d := by
  refine (deployed ok ready valid room prior).trans (and_congr ?_ Iff.rfl)
  constructor
  · intro clean a entry tape s seen
    exact (delivered seen valid size).mp (clean a entry tape s seen)
  · intro clean a entry tape s seen
    exact (delivered seen valid size).mpr (clean a entry tape s seen)

#print axioms delivered
#print axioms renewedCertificate
end Startup.Profiles
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
