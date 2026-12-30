import HostGrantedCoreAccounting

/-! For each reachable running cut, exhibit a weakly fair continuation
    with the original and projected heap accounts throughout. -/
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
variable {packet : Packet} {depth budget n : Nat} {r : WindowsMeaning.Table}

local notation "charges" => answers (relativeRequest a) (renew pick a) startQ
local notation "accepts" => admitted p (relativeRequest a) (renew pick a) startQ
local notation "refDriver" => current p pick minimum slice Raw.EchoBudget.worker a
local notation "baseDriver" => plain p pick minimum slice Raw.EchoBudget.worker a

namespace CoreOnly
open Raw.Full.Goal.Carriers.Live
local notation "selected" => Carriers.Live.windows bs = some (p,packet,[10],10,r)
local notation "inspectedCore" => WindowsPair.inspect bs 2 108 slice = some (p,packet,[10])

theorem funded (ok : selected) (wide : 19 ≤ slice)
    (hit : Dispatch.read bs a = .handoff w) (fund : enough a pick w = true) :
    Tasks.Fair.Continues refDriver (Tasks.initial 10 w) := by
  obtain ⟨⟨_,run⟩,_⟩ := opened (minimum := minimum) ok wide hit fund
  obtain ⟨⟨id,args,room,_⟩,_⟩ := inspected.mp run
  have safe := safeAt (pick := pick) (minimum := minimum) ok wide id args (by omega) hit
  have never := (covers (minimum := minimum) ok wide hit fund).1
  refine ⟨fun _ path => (safe _ path).2 _ rfl,?_⟩
  intro z path
  cases z with
  | running => exact ⟨_,rfl⟩
  | exit => exact False.elim (never _ path)
  | fault => exact False.elim ((safe _ path).1 _ rfl)

theorem fair (ok : selected) (wide : 19 ≤ slice)
    (hit : Dispatch.read bs a = .handoff w) (fund : enough a pick w = true)
    {u : Pool obs} (path : Tasks.Reachable refDriver (Tasks.initial 10 w) (.running u)) :
    ∃ states choose, Tasks.Fair.Schedule refDriver u states choose ∧
      Tasks.Fair.WeaklyFair refDriver states choose ∧
      ∀ k, Direct.At refDriver w (initialOf a) charges (states k) ∧
        Family.BalanceAt baseDriver charges startQ (Tasks.Transport.pool (initialOf a) (states k)) := by
  obtain ⟨states,choose,schedule,honors⟩ := (funded ok wide hit fund).schedule path
  have covered := (covers (minimum := minimum) ok wide hit fund).2.2
  exact ⟨_,_,schedule,honors,fun k => covered _ (schedule.reached path k)⟩

#print axioms funded
#print axioms fair
end CoreOnly
end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
