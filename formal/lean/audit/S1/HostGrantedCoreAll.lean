import HostGrantedCoreFair

/-! A handoff supplies positive entry depth. Without any grant hypothesis,
    every running cut can reach an exit or have a weakly fair continuation. -/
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

theorem positive (ok : selected) (hit : Dispatch.read bs a = .handoff w) :
    0 < a.budget.depth := by
  have decoded := (Coverage.Transcript.checked (support ok (slice := 19) (Nat.le_refl _)).1).1
  by_cases deep : 0 < a.budget.depth
  · exact deep
  have zero : a.budget.depth = 0 := by omega
  simp only [Dispatch.read,EchoLock.decodeExact,decoded,Dispatch.start,zero,ite_true] at hit
  contradiction

theorem everyAnswer (ok : selected) (wide : 19 ≤ slice)
    (id : a.fid = 10) (args : a.args = []) (hit : Dispatch.read bs a = .handoff w) :
    ∀ z, Tasks.Reachable refDriver (Tasks.initial 10 w) z → JobSafe refDriver z :=
  safeAt ok wide id args (positive ok hit) hit

theorem everyTurn (ok : selected) (wide : 19 ≤ slice)
    (id : a.fid = 10) (args : a.args = []) (hit : Dispatch.read bs a = .handoff w)
    {u : Pool obs} (path : Tasks.Reachable refDriver (Tasks.initial 10 w) (.running u)) :
    (∃ out, Tasks.Reachable refDriver (.running u) (.exit out)) ∨
      ∃ states choose, Tasks.Fair.Schedule refDriver u states choose ∧
        Tasks.Fair.WeaklyFair refDriver states choose := by
  by_cases stops : ∃ out, Tasks.Reachable refDriver (.running u) (.exit out)
  · exact .inl stops
  have extend : ∀ z, Tasks.Reachable refDriver (.running u) z →
      Tasks.Reachable refDriver (Tasks.initial 10 w) z := by
    intro z reached
    induction reached with
    | refl => exact path
    | step _ step prev => exact .step prev step
  have safe := everyAnswer (pick := pick) (minimum := minimum) ok wide id args hit
  have more : Tasks.Fair.Continues refDriver (.running u) := by
    refine ⟨fun _ later => (safe _ (extend _ later)).2 _ rfl,?_⟩
    intro z later
    cases z with
    | running => exact ⟨_,rfl⟩
    | exit => exact False.elim (stops ⟨_,later⟩)
    | fault => exact False.elim ((safe _ (extend _ later)).1 _ rfl)
  exact .inr (more.schedule .refl)

#print axioms positive
#print axioms everyAnswer
#print axioms everyTurn
end CoreOnly
end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
