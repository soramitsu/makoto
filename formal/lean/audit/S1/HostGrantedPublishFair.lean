import HostGrantedPublishRelease
import HostGrantedStreamAll

/-! From any running cut, the original driver has a fair continuation
    with both concrete and projected accounts at every later cut. -/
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
variable {p : Schema.Program} {level minimum slice : Nat} {worker : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service req : HostBox.Request emptyObs}
    {y : Trial emptyObs} {job : Constructor.Request} {bs : List UInt8}

namespace Passage.Frontier.ListenerSteps.Balance.Handles

namespace Metered

open Projected.Grant Tasks.Transport
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {obs : Machine.Obs} {a : HostBox.Request obs} {w : Node obs}
    {pick : Profiles.Policy}

variable {target : Machine.Obs}

local notation "startQ" => initialOf a w
local notation "simple" => plain p pick minimum slice worker a
local notation "concrete" => current p pick minimum slice worker a

open ServiceRows ServiceRows.Discharged.Binding QuestionText
open Generated
open NativeProof EvidenceReplay Ukehi
variable {xf yf prelude : Bytes} {xs ys : List Bytes} {packet : Packet}
    {xL yL : Ofuda.Files.Ledger} {depth budget n : Nat}

local notation "charges" => answers (relativeRequest a) (renew pick a) startQ
local notation "accepts" => admitted p (relativeRequest a) (renew pick a) startQ
local notation "refDriver" => current p pick minimum slice Raw.EchoBudget.worker a
local notation "baseDriver" => plain p pick minimum slice Raw.EchoBudget.worker a
local notation "issued" => WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
    some (p,packet,[10],xL,yL,10)


namespace Automatic

theorem schedules (ok : issued) (hit : Dispatch.read bs a = .handoff w)
    (test : grantReady p pick a w = true)
    {u : Pool obs} (path : Tasks.Reachable refDriver (Tasks.initial 10 w) (.running u)) :
    ∃ states choose, Tasks.Fair.Schedule refDriver u states choose ∧
      Tasks.Fair.WeaklyFair refDriver states choose ∧
      ∀ k, Direct.At refDriver w (initialOf a) charges (states k) ∧
        Family.BalanceAt baseDriver charges startQ (Tasks.Transport.pool (initialOf a) (states k)) := by
  obtain ⟨_,run⟩ := trace (minimum := minimum) ok hit test
  obtain ⟨states,choose,schedule,fair⟩ := (Family.liveAt ok hit run).schedule path
  have covered := (all (minimum := minimum) ok hit test).2.2
  exact ⟨_,_,schedule,fair,fun k => covered _ (schedule.reached path k)⟩

#print axioms schedules
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
