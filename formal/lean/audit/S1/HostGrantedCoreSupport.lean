import HostGrantedPublishFair
import DataCarrierWindows

/-! Recover the publication check and the issued pairs from the input program.
    Every supported slice uses the same decoded service and the actual caller. -/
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

theorem resized (ok : selected) (wide : 19 ≤ slice) :
    inspectedCore ∧ ListenerFrames.check p = true ∧ Generated.AllGoals p packet := by
  obtain ⟨read,_⟩ := Carriers.Live.decided.mp ok
  obtain ⟨entry,checks⟩ := WindowsPair.framedIff.mp (WindowsPair.programIff.mp read).1
  have sized := (WindowsPair.executableIff.mp entry).1
  exact ⟨WindowsPair.exactSlice.mpr ⟨sized,.inr wide⟩,
    (WindowsPair.frameInputs checks).2 rfl,(Carriers.Live.coreRows ok).2⟩

theorem support (ok : selected) (wide : 19 ≤ slice) :
    Coverage.Transcript.echo bs = some p ∧ Observation.accepts p = true ∧
    Publication.checked p Raw.EchoBudget.worker slice = true := by
  obtain ⟨input,gate,_⟩ := WindowsPair.inspected.mp (resized ok wide).1
  simp only [WindowsPair.passes,List.isEmpty_cons,Bool.false_or,
    Bool.and_eq_true,Option.isSome_iff_exists] at gate
  obtain ⟨_,q,active⟩ := gate
  have same := (Generated.Automatic.source input).1
  have core := (Coverage.Transcript.checked (sameCore active).1).1
  cases (same q).mp ((Raw.uniqueAt core q).mpr rfl)
  obtain ⟨read,_,valid⟩ := sameCore active
  simp only [supports,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at valid
  obtain ⟨_,tape,_,_,_,_,_,_,checked,_⟩ := valid
  exact ⟨read,tape,checked⟩

theorem actualPairs (ok : selected) (wide : 19 ≤ slice)
    (id : a.fid = 10) (args : a.args = []) (hit : Dispatch.read bs a = .handoff w) :
    Wrappers.Exact refDriver w := by
  obtain ⟨safe,code,entry⟩ := WindowsPair.serviceFacts (resized ok wide).1 rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,frames,_⟩ := Carriers.Live.package ok
  rcases frames with ⟨wrong,_⟩ | ⟨_,_,_,all⟩
  · contradiction
  have workers := Wrappers.mixed code entry safe (all slice wide pick minimum).1.1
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

#print axioms resized
#print axioms support
#print axioms actualPairs
end CoreOnly
end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
