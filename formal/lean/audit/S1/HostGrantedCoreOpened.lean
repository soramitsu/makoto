import HostGrantedCoreSupport

/-! Safety holds at every handoff with positive entry depth. The two grant
    answers and an absent cap suffice for the stronger live account. -/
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

theorem safeAt (ok : selected) (wide : 19 ≤ slice)
    (id : a.fid = 10) (args : a.args = []) (room : 0 < a.budget.depth)
    (hit : Dispatch.read bs a = .handoff w) :
    ∀ z, Tasks.Reachable refDriver (Tasks.initial 10 w) z → JobSafe refDriver z := by
  obtain ⟨read,_,goals⟩ := resized ok wide
  have valid := (WindowsPair.correct read).2.2.2 goals pick minimum
  have progress := Family.handoffProgress (a := inputOf a) (o := a.oracle)
    (tape := a.tape) (v := w) (support ok wide).1 valid ⟨id,args,room⟩ hit
  change ∀ z, Tasks.Reachable refDriver (Tasks.initial a.fid w) z → JobSafe refDriver z at progress
  rw [id] at progress
  exact progress

def enough (a : HostBox.Request obs) (pick : Profiles.Policy) (w : Node obs) :=
  a.fid == 10 && a.args.isEmpty && decide (1 < a.budget.depth) &&
    Publication.granted (relativeRequest a) (renew pick a) (initialOf a w) &&
    Automatic.noLimit (initialOf a w)

theorem opened (ok : selected) (wide : 19 ≤ slice)
    (hit : Dispatch.read bs a = .handoff w) (fund : enough a pick w = true) :
    (∃ s, inspect p pick minimum slice a w = some s) ∧
    Observation.accepts p = true ∧ Offset.add a.next (Offset.drop a.next w) = w ∧
    Wrappers.Exact baseDriver startQ ∧
    Open p (relativeRequest a) (renew pick a) minimum slice Raw.EchoBudget.worker startQ := by
  obtain ⟨source,tape,policy⟩ := support ok wide
  obtain ⟨same,base⟩ := rebase source tape hit
  simp only [enough,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,decide_eq_true_eq,and_assoc] at fund
  obtain ⟨id,args,room,both,cap⟩ := fund
  have gate : accepts = true := by
    rw [Automatic.capOnly (req := relativeRequest a) (service := renew pick a)
      source policy id args room rfl base]
    exact Bool.and_eq_true_iff.mpr ⟨both,cap⟩
  obtain ⟨s,run⟩ := Automatic.published (req := relativeRequest a) (service := renew pick a)
    (minimum := minimum) source policy wide id args rfl room rfl base both
  exact ⟨⟨s,inspected.mpr ⟨⟨id,args,room,(resized ok wide).2.1,gate⟩,run⟩⟩,
    tape,same,pairs tape same (actualPairs ok wide id args hit),
    handoff source policy wide id args rfl room rfl base gate⟩

#print axioms safeAt
#print axioms opened
end CoreOnly
end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
