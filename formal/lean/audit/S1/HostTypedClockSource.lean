import HostTypedClockTable
import HostFlowDynamicAutomatic

/-! The generator discharges every ordinary row, including total
    correctness. Only leftover tasks require a service argument.
    This implication consumes regenerated goals, no release packet
    or trusted list of obligations. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Package
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat}
    {obs : Machine.Obs} {f : Func} {code : Raw.Block} {a : HostBox.Request obs}
    {d : Driver obs} {drivers : Coverage.Drivers} {fid : Nat}


open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan

variable {t : Packet} {depth budget : Nat}

theorem source (ok : Generated.Automatic.check bs depth budget = some (p,t,ids))
    (jobs : Partial p ids) (rest : HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Pending p ids drivers) :
    Generated.AllGoals p t → Correct bs p ids drivers := by
  intro goals
  have dec := (Generated.Automatic.accepted.mp ok).1
  have contract := (((Generated.Automatic.source ok).2.2.2.2 goals drivers).mp rest).2
  exact table (Mixed.generated realizes ok goals) jobs (Mixed.certified realizes dec contract)

theorem ordinary (ok : Generated.Automatic.check bs depth budget = some (p,t,[]))
    (goals : Generated.AllGoals p t) (drivers : Coverage.Drivers) : Correct bs p [] drivers := by
  exact source ok (by intro i f _ mem; contradiction) (HostLive.StaticFlow.Dynamic.Declared.Split.Plan.empty p drivers) goals

#print axioms source
#print axioms ordinary
end Makoto.S1.Cooperative.Network.Typed.Clock.Package
