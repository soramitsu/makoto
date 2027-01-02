import WindowsLaunchClockVerified
import WindowsLaunchReplay

/-! Keep the original public statement and every witness position.
    Timing applies to all successful typed reservation calls, including
    calls in programs outside the timer scan. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Raw.Full.Goal WindowsSource WindowsSource.Launch
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance
open WindowsPair WindowsMeaning Carriers Carriers.Live
open NativeProof EvidenceReplay
open Erased.Interleaved.Table.Compound.Recursive
open HostReserve.Projected
open Generated CoreVC.Native Execution
open ValidatorBridge.Flow.Joins.Standalone (scan Audit)

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table} {a : Audit}
    {xf yf prelude : Bytes} {xs ys : List Bytes} {x y : Ofuda.Files.Ledger}


def Covered (bs : Bytes) (p : Schema.Program) (t : Packet) (ids : List Nat) (fid : Nat)
    (r : WindowsMeaning.Table) :=
  Scheduled bs p t ids fid r ∧
    ∀ (obs : HostBox.Obs) (req : HostBox.Request obs) out,
      HostReserve.entry bs req = .success out → Replayed p req out

theorem clocks (ok : Scheduled bs p t ids fid r) : Covered bs p t ids fid r := by
  have dec := ok.1.1.1.1
  refine ⟨ok,?_⟩
  intro obs req out ran
  apply replayed
  simpa only [HostReserve.entry,dec] using ran

theorem sourceSound (read : validate bs = some (p,t,ids,fid,r,a))
    (readyNow : WindowsSource.Launch.ready p ids fid = true)
    (partialOK : Retry.covers bs p ids fid = true)
    (goals : Generated.AllGoals p t) : Covered bs p t ids fid r :=
  clocks (LaunchTape.sourceSound read readyNow partialOK goals)

theorem qualification (archive : WindowsSource.qualify bs xf xs yf ys prelude =
    some (p,t,ids,x,y,fid,r))
    (pass : scan bs 256 64 ids fid = some a)
    (readyNow : WindowsSource.Launch.ready p ids fid = true)
    (partialOK : Retry.covers bs p ids fid = true) :
    Covered bs p t ids fid r ∧ ∀ i, (i < xs.length ∨ i < ys.length) ↔
      ∃ g, (published t)[i]? = some g ∧ WindowsSource.Joint p x y xs ys i g := by
  obtain ⟨done,rows⟩ := LaunchTape.qualification archive pass readyNow partialOK
  exact ⟨clocks done,rows⟩

#print axioms clocks
#print axioms sourceSound
#print axioms qualification
end Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
