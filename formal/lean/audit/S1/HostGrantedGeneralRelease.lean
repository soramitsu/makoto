import HostGrantedGeneralInputs

/-! The uncapped case for an arbitrary released request. The full
    projection includes every cut of the first six transitions when
    its allocation and bind sequence is checked separately. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 660000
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
    {r : Sample emptyObs} {x : Second emptyObs} {q : Decision.Plan} {addr : Int}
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


def inspect (p : Schema.Program) (pick : Profiles.Policy)
    (minimum slice : Nat) (a : HostBox.Request obs) (w : Node obs) := do
  guard (a.fid == 10 && a.args.isEmpty && decide (1 < a.budget.depth) &&
    ListenerFrames.check p &&
    admitted p (relativeRequest a) (renew pick a) (initialOf a w))
  Family.PublicationCheck.check (plain p pick minimum slice Raw.EchoBudget.worker a)
    (initialOf a w)

theorem inspected {s : Mutex.Table} :
    inspect p pick minimum slice a w = some s ↔
      (a.fid = 10 ∧ a.args = [] ∧ 1 < a.budget.depth ∧
        ListenerFrames.check p = true ∧ accepts = true) ∧
      Family.PublicationCheck.check baseDriver startQ = some s := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,decide_eq_true_eq,and_assoc]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨(),h⟩⟩

theorem released (ok : issued)
    (id : a.fid = 10) (args : a.args = [])
    (room : 1 < a.budget.depth)
    (hit : Dispatch.read bs a = .handoff w)
    (words : ListenerFrames.check p = true)
    (gate : accepts = true) :
    (∀ z, ¬ Tasks.Reachable refDriver (Tasks.initial 10 w) (.exit z)) ∧
    Controlled baseDriver charges startQ ∧
    ∀ t, Tasks.Reachable baseDriver (Tasks.initial 10 startQ) t ↔
      ∃ s, Tasks.Reachable refDriver (Tasks.initial 10 w) s ∧
        Tasks.Transport.state (initialOf a) s = t := by
  obtain ⟨tape,same,pair,path⟩ := releaseBasis (a := a) (pick := pick) (minimum := minimum) (w := w) ok id args room hit gate
  have law := Open.control (req := relativeRequest a) (service := renew pick a) words pair gate path
  refine ⟨?_,law,project (a := a) (pick := pick) (minimum := minimum) (slice := slice) (worker := Raw.EchoBudget.worker) (w := w) tape same⟩
  intro z run
  exact law.1 z ((project (a := a) (pick := pick) (minimum := minimum) (slice := slice) (worker := Raw.EchoBudget.worker) (w := w) tape same _).mpr ⟨_,run,rfl⟩)

theorem allCuts {s : Mutex.Table} (ok : issued)
    (hit : Dispatch.read bs a = .handoff w)
    (ready : inspect p pick minimum slice a w = some s) :
    (∀ test n, ¬ Tasks.Bound.finishes refDriver test n (Tasks.initial 10 w)) ∧
    CoverageAt baseDriver charges startQ ∧
    ∀ t, Tasks.Reachable refDriver (Tasks.initial 10 w) (.running t) →
      Family.BalanceAt baseDriver charges startQ (Tasks.Transport.pool (initialOf a) t) := by
  obtain ⟨⟨id,args,room,words,gate⟩,trace⟩ := inspected.mp ready
  obtain ⟨tape,same,pair,path⟩ := releaseBasis (a := a) (pick := pick) (minimum := minimum) (w := w) ok id args room hit gate
  have paid := Open.account (req := relativeRequest a) (service := renew pick a) words pair gate trace path
  refine ⟨?_,paid,?_⟩
  · intro test n finish
    obtain ⟨z,done,_⟩ := Tasks.Bound.reaches finish
    exact paid.1 z ((project (a := a) (pick := pick) (minimum := minimum) (slice := slice) (worker := Raw.EchoBudget.worker) (w := w) tape same _).mpr ⟨_,done,rfl⟩)
  intro t run
  exact paid.2.1 _ ((project (a := a) (pick := pick) (minimum := minimum) (slice := slice) (worker := Raw.EchoBudget.worker) (w := w) tape same _).mpr ⟨_,run,rfl⟩)

#print axioms inspected
#print axioms released
#print axioms allCuts

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
