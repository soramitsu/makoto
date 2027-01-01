import HostGrantedCoreAll

/-! There may be no scheduled entry. Otherwise the checked source must
    identify that entry and account for every successful handoff. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex.Accept.Continuous
open Mutex.Accept
open Passage.Frontier.ListenerSteps
open Publication (reader readSetup)
variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat} {fid : Nat}

namespace Passage.Frontier.ListenerSteps.Balance.Handles
namespace Metered
open Projected.Grant Tasks.Transport
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText Generated
open NativeProof EvidenceReplay Ukehi
variable {packet : Packet} {r : WindowsMeaning.Table}

def Scheduler (bs : List UInt8) (p : Schema.Program) (ids : List Nat) (fid : Nat) :=
  ∀ i ∈ ids, i = fid ∧
    ∀ (obs : Machine.Obs) (a : HostBox.Request obs) (w : Node obs),
      a.fid = i → a.args = [] → Dispatch.read bs a = .handoff w →
      ∀ (pick : Profiles.Policy) (minimum slice : Nat), 19 ≤ slice →
        let driver := current p pick minimum slice Raw.EchoBudget.worker a
        (∀ z, Tasks.Reachable driver (Tasks.initial i w) z → JobSafe driver z) ∧
        ∀ u, Tasks.Reachable driver (Tasks.initial i w) (.running u) →
          (∃ out, Tasks.Reachable driver (.running u) (.exit out)) ∨
          ∃ states choose, Tasks.Fair.Schedule driver u states choose ∧
            Tasks.Fair.WeaklyFair driver states choose

theorem scheduled (ok : Carriers.Live.Established bs p packet ids fid r)
    (partition : ids = [] ∨ (ids = [10] ∧ fid = 10)) : Scheduler bs p ids fid := by
  intro i mem
  rcases partition with rfl | ⟨rfl,rfl⟩
  · contradiction
  obtain rfl : i = 10 := List.mem_singleton.mp mem
  refine ⟨rfl,?_⟩
  intro obs a w index args hit pick minimum slice wide
  exact ⟨CoreOnly.everyAnswer ok wide index args hit,
    fun _ reached => CoreOnly.everyTurn ok wide index args hit reached⟩

#print axioms scheduled
end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
