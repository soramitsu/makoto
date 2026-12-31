import HostGrantedCoreOpened

/-! Use the very same reachable configuration for both heap accounts.
    The real pool retains the allocation and deletion history. -/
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

theorem covers (ok : selected) (wide : 19 ≤ slice)
    (hit : Dispatch.read bs a = .handoff w) (fund : enough a pick w = true) :
    (∀ z, ¬ Tasks.Reachable refDriver (Tasks.initial 10 w) (.exit z)) ∧
    CoverageAt baseDriver charges startQ ∧
    ∀ t, Tasks.Reachable refDriver (Tasks.initial 10 w) (.running t) →
      Direct.At refDriver w (initialOf a) charges t ∧
        Family.BalanceAt baseDriver charges startQ (Tasks.Transport.pool (initialOf a) t) := by
  obtain ⟨⟨s,run⟩,tape,same,pair,path⟩ := opened (minimum := minimum) ok wide hit fund
  obtain ⟨⟨_,_,_,words,gate⟩,trace⟩ := inspected.mp run
  have account := Open.account (req := relativeRequest a) (service := renew pick a)
    words pair gate trace path
  have transfer := project (a := a) (pick := pick) (minimum := minimum) (slice := slice)
    (worker := Raw.EchoBudget.worker) (w := w) tape same
  refine ⟨fun z done => account.1 z ((transfer _).mpr ⟨_,done,rfl⟩),account,?_⟩
  intro t reached
  refine ⟨?_,account.2.1 _ ((transfer _).mpr ⟨_,reached,rfl⟩)⟩
  obtain ⟨job,body,chain,start⟩ := path
  have bridge : Direct.Follows refDriver w baseDriver (initialOf a) := Direct.follows tape same
  have stable := active (req := relativeRequest a) (service := renew pick a)
    words pair chain start
  have both := paid gate
  obtain ⟨_,series⟩ := Family.PublicationCheck.checked trace both
  have launch := meet Joint.installed series chain
  subst s
  exact Direct.all bridge trace both stable reached

#print axioms covers
end CoreOnly
end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
