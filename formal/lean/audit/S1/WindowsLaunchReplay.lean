import WindowsLaunchThreshold
import WindowsLaunchTapeRetry
import WindowsAllLaunches

/-! Link the public packet and its scheduled executions on the
    same decoded Core. Preserve Echo's service contract, the total
    launch budgets and Gate's conditional termination. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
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

def Scheduled (bs : Bytes) (p : Schema.Program) (t : Packet) (ids : List Nat) (fid : Nat)
    (r : WindowsMeaning.Table) :=
  Program.Result bs p t ids fid r ∧
    Total bs p ids fid ∧ (noTimers p = true → Retries bs p ids fid) ∧
    ∀ (obs : HostBox.Obs) (req : HostBox.Request obs) depth c q out,
      LaunchTape.check bs depth c req = some (q,out) →
      q = p ∧ HostReserve.enter p req = .success out ∧
        ∀ seed alloc n, ∃ w, Runs Raw.machine p req c out seed alloc n w ∧
          Runs Raw.source p req c out seed alloc n (Draws.sourceLeaf Raw.machine w)

theorem schedule (done : Program.Result bs p t ids fid r) : Scheduled bs p t ids fid r := by
  have read := done.1.1.1
  refine ⟨done,total read done.2.2.1,fun clear => retry read clear done.2.2.2.1,?_⟩
  intro obs req depth c q out ok
  obtain ⟨unique,_,_,run,_⟩ := accepted ok
  have same := (unique p).mp ((Raw.uniqueAt read p).mpr rfl)
  subst q
  refine ⟨rfl,run,?_⟩
  intro seed alloc n
  obtain ⟨w,one,two,_⟩ := bothThresholds ok seed alloc n
  exact ⟨w,one,two⟩

theorem sourceSound (read : validate bs = some (p,t,ids,fid,r,a))
    (readyNow : WindowsSource.Launch.ready p ids fid = true) (partialOK : Retry.covers bs p ids fid = true)
    (goals : Generated.AllGoals p t) : Scheduled bs p t ids fid r :=
  schedule (Program.sound read readyNow partialOK goals)

theorem qualification (archive : WindowsSource.qualify bs xf xs yf ys prelude =
    some (p,t,ids,x,y,fid,r))
    (pass : scan bs 256 64 ids fid = some a)
    (readyNow : WindowsSource.Launch.ready p ids fid = true) (partialOK : Retry.covers bs p ids fid = true) :
    Scheduled bs p t ids fid r ∧ ∀ i, (i < xs.length ∨ i < ys.length) ↔
      ∃ g, (published t)[i]? = some g ∧ WindowsSource.Joint p x y xs ys i g := by
  obtain ⟨done,rows⟩ := Program.paired archive pass readyNow partialOK
  exact ⟨schedule done,rows⟩

#print axioms schedule
#print axioms sourceSound
#print axioms qualification
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
