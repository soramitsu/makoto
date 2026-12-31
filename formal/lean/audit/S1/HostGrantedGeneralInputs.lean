import HostGrantedGeneralProjection

/-! Derive both the source-to-listener chain and the arbitrary
    worker wrapper theorem from one paired release. -/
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


theorem callerPairs (ok : issued)
    (id : a.fid = 10) (args : a.args = [])
    (hit : Dispatch.read bs a = .handoff w) :
    Wrappers.Exact refDriver w := by
  rcases WindowsPair.releasePairs ok with ⟨wrong,_⟩ | ⟨_,_,_,all⟩
  · contradiction
  have workers := (all pick minimum).2
  have same : HostReserve.VC.actual
      ⟨10,[],a.budget,a.fuel,a.next,a.world,a.input⟩ a.oracle a.tape = a := by
    rw [← id,← args]
    rfl
  have path := workers a.next a.input a.budget obs a.world a.fuel a.oracle a.tape w
  rw [same] at path
  have bound := (path hit).2
  unfold current inputOf
  rw [id,args]
  exact bound

theorem releaseBasis (ok : issued)
    (id : a.fid = 10) (args : a.args = [])
    (room : 1 < a.budget.depth)
    (hit : Dispatch.read bs a = .handoff w)
    (gate : accepts = true) :
    Observation.accepts p = true ∧ Offset.add a.next (Offset.drop a.next w) = w ∧
    Wrappers.Exact baseDriver startQ ∧
    Open p (relativeRequest a) (renew pick a) minimum slice Raw.EchoBudget.worker startQ := by
  obtain ⟨source,wide,tape,policy⟩ := Family.supportedListener ok
  obtain ⟨same,base⟩ := rebase source tape hit
  exact ⟨tape,same,pairs tape same (callerPairs ok id args hit),
    handoff source policy wide id args rfl room rfl base gate⟩

#print axioms callerPairs
#print axioms releaseBasis

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
