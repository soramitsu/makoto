import HostGrantedPublishCap

/-! After checking the decoded handoff, grant admission reads only the
    budget, policy, cap and frame types. It implies the six-step result
    for every renewal minimum and the actual accounting at every cut. -/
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

def grantReady (p : Schema.Program) (pick : Profiles.Policy)
    (a : HostBox.Request obs) (w : Node obs) :=
  a.fid == 10 && a.args.isEmpty && decide (1 < a.budget.depth) &&
    ListenerFrames.check p &&
    Publication.granted (relativeRequest a) (renew pick a) (initialOf a w) &&
    noLimit (initialOf a w)

theorem admission (ok : issued) (hit : Dispatch.read bs a = .handoff w) : grantReady p pick a w = true ↔
    a.fid = 10 ∧ a.args = [] ∧ 1 < a.budget.depth ∧
      ListenerFrames.check p = true ∧ accepts = true := by
  obtain ⟨source,_,tape,policy⟩ := Family.supportedListener ok
  obtain ⟨_,base⟩ := rebase source tape hit
  simp only [grantReady,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨id,args,room,words,both,cap⟩
    refine ⟨id,args,room,words,?_⟩
    rw [capOnly (req := relativeRequest a) (service := renew pick a)
      source policy id args room rfl base]
    exact Bool.and_eq_true_iff.mpr ⟨both,cap⟩
  · rintro ⟨id,args,room,words,gate⟩
    rw [capOnly (req := relativeRequest a) (service := renew pick a)
      source policy id args room rfl base] at gate
    exact ⟨id,args,room,words,Bool.and_eq_true_iff.mp gate⟩

theorem trace (ok : issued) (hit : Dispatch.read bs a = .handoff w)
    (test : grantReady p pick a w = true) :
    ∃ s, inspect p pick minimum slice a w = some s := by
  obtain ⟨source,wide,tape,policy⟩ := Family.supportedListener ok
  obtain ⟨_,base⟩ := rebase source tape hit
  have info := (admission ok hit).mp test
  obtain ⟨id,args,room,words,gate⟩ := info
  have both := (Bool.and_eq_true_iff.mp gate).1
  obtain ⟨s,run⟩ := published (req := relativeRequest a) (service := renew pick a)
    (minimum := minimum) source policy wide id args rfl room rfl base both
  exact ⟨s,inspected.mpr ⟨⟨id,args,room,words,gate⟩,run⟩⟩

theorem equivalent (ok : issued) (hit : Dispatch.read bs a = .handoff w) :
    (inspect p pick minimum slice a w).isSome = grantReady p pick a w := by
  apply Bool.eq_iff_iff.mpr
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨_,run⟩ => (admission ok hit).mpr (inspected.mp run).1,trace ok hit⟩

theorem all (ok : issued) (hit : Dispatch.read bs a = .handoff w)
    (test : grantReady p pick a w = true) :
    (∀ state turns, ¬ Tasks.Bound.finishes refDriver state turns (Tasks.initial 10 w)) ∧
    CoverageAt baseDriver charges startQ ∧
    ∀ t, Tasks.Reachable refDriver (Tasks.initial 10 w) (.running t) →
      Direct.At refDriver w (initialOf a) charges t ∧
      Family.BalanceAt baseDriver charges startQ (Tasks.Transport.pool (initialOf a) t) := by
  obtain ⟨s,run⟩ := trace (minimum := minimum) ok hit test
  obtain ⟨never,fully,every⟩ := allCuts ok hit run
  exact ⟨never,fully,fun t path => ⟨Direct.release ok hit run t path,every t path⟩⟩

#print axioms admission
#print axioms trace
#print axioms equivalent
#print axioms all
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
