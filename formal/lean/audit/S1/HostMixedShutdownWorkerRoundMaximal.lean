import HostMixedShutdownWorkerRoundTrace
import HostMixedShutdownWorkerRoundAdaptive

/-! On the paired Echo service the terminal selector runs over
    the actual handoff. No supplied trace may end in a fault,
    even if it tries to report a failed lock body. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
variable {p : Schema.Program} {bs : List UInt8} {slice : Nat} {drivers : Drivers}

namespace Passage.Frontier.ListenerSteps.Balance
open Mutex.Accept Duration.SharedEntry
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi

namespace WindowsPair
open HostReserve.VC (actual)
variable {xf yf : Bytes} {xs ys : List Bytes} {depth budget : Nat}
    {t : Packet} {left right : Ofuda.Header}

def Maximal (bs : Bytes) (p : Schema.Program) (drivers : Drivers) :=
  ∀ (a : HostReserve.VC.Input), a.fid = 10 → a.args = [] → ∀ obs o (rs : Machine.Tape obs) q,
    Dispatch.read bs (actual a o rs) = .handoff q →
    Schedule.TotalTrace (machine p a.budget o (drivers obs a)) (Schedule.pool a.fid q)

theorem maximal : Maximal bs p drivers ↔ Schedule.Sessions bs p drivers := by
  unfold Maximal Schedule.Sessions
  simp only [Schedule.totalTrace]

theorem selectedMaximal (ok : qualify bs xf xs yf ys depth budget slice = some (p,t,[10],left,right))
    (served : Serves p drivers) : Maximal bs p drivers :=
  maximal.mpr ((selections ok (fun _ => served)).2 rfl)

theorem referenceMaximal (ok : qualify bs xf xs yf ys depth budget slice = some (p,t,[10],left,right))
    (policy : Profiles.Policy) (floor : Nat) : Maximal bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,cert⟩ := qualified ok
  have same := (Generated.Automatic.source (inspected.mp (fromPair ok).1).1).1
  have allowed := (inspected.mp (fromPair ok).1).2.1
  simp only [passes,List.isEmpty_cons,Bool.false_or,Bool.and_eq_true,Option.isSome_iff_exists] at allowed
  obtain ⟨_,other,run⟩ := allowed
  have src := (sameCore run).1
  have eq := (same other).mp ((Raw.uniqueAt (Coverage.Transcript.checked src).1 other).mpr rfl)
  exact maximal.mpr (Schedule.sessions (eq ▸ src) (cert policy floor))

#print axioms maximal
#print axioms selectedMaximal
#print axioms referenceMaximal
end WindowsPair
#print axioms adaptive
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
