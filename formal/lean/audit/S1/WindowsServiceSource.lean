import WindowsServiceScheduled
import WindowsLaunchCheck

/-! The same startup theorem follows from a public source proof, an
    executable source decision or both checked archive witnesses. -/
namespace Makoto.S1.WindowsSource.EchoLaunch
open Schema Raw.Full Raw.Full.Goal HostLive HostLive.StaticFlow.CellStep
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance
open WindowsPair WindowsMeaning Carriers Carriers.Live
open NativeProof EvidenceReplay
open HostReserve.VC (actual)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table}

open Generated CoreVC.Native
open ValidatorBridge.Flow.Joins.Standalone (Audit)
variable {xf yf prelude : Bytes} {xs ys : List Bytes} {x y : Ofuda.Files.Ledger} {audit : Audit}

theorem fromGoals (read : WindowsSource.translate bs = some (p,t,ids,fid,r))
    (goals : WindowsSource.AllGoals p t) : Safe bs p ids fid := by
  obtain ⟨judge,partition⟩ := WindowsSource.obligations read goals
  exact safe judge.1 partition

theorem generated (read : WindowsSource.translate bs = some (p,t,ids,fid,r))
    (goals : Generated.AllGoals p t) : Safe bs p ids fid :=
  fromGoals read ((sameGoals (translation.mp read).1).mp goals)

theorem checked (ok : Launch.check bs = some (p,t,ids,fid,r,audit)) : Safe bs p ids fid := by
  obtain ⟨read,goals⟩ := discharges (Launch.checked.mp ok).1
  exact fromGoals read goals

theorem paired (ok : WindowsSource.qualify bs xf xs yf ys prelude =
    some (p,t,ids,x,y,fid,r)) : Safe bs p ids fid := by
  obtain ⟨_,_,_,_,read,goals,_⟩ := pairedCorrect ok
  exact generated read goals

#print axioms fromGoals
#print axioms generated
#print axioms checked
#print axioms paired
end Makoto.S1.WindowsSource.EchoLaunch
