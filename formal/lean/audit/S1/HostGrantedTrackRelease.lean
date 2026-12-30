import HostGrantedTrackApply

/-! A checked publication covers the original concrete driver,
    with tracking performed over its own steps, cells and tasks. -/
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


namespace Direct

theorem release {s : Mutex.Table} (ok : issued)
    (hit : Dispatch.read bs a = .handoff w)
    (ready : inspect p pick minimum slice a w = some s)
    (t : Pool obs) (path : Tasks.Reachable refDriver (Tasks.initial 10 w) (.running t)) :
    At refDriver w (initialOf a) charges t := by
  obtain ⟨⟨id,args,room,words,gate⟩,trace⟩ := inspected.mp ready
  obtain ⟨tape,same,pair,proof⟩ :=
    releaseBasis (a := a) (pick := pick) (minimum := minimum) (w := w) ok id args room hit gate
  obtain ⟨job,body,chain,start⟩ := proof
  have bridge : Follows refDriver w baseDriver (initialOf a) := follows tape same
  have stable := active (req := relativeRequest a) (service := renew pick a)
    words pair chain start
  have paidBoth := paid gate
  obtain ⟨_,series⟩ := Family.PublicationCheck.checked trace paidBoth
  have launch := meet Joint.installed series chain
  subst s
  exact all bridge trace paidBoth stable path

#print axioms release
end Direct

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
