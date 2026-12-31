import HostMixedShutdownWorkerRoundRule
import HostMixedShutdownSenderCharges
import HostMixedShutdownWorkerService

/-! Recover every worker continuation from checks on the same
    decoded body, including the identity of the send primitive. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

variable {x : Second emptyObs} {q : Decision.Plan}
local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {pick : Profiles.Policy}

open Duration.SharedEntry (statusTypes)

open Duration.SharedEntry.Walk.Scan.Decision (locals acceptsRecord)

open Duration.SharedEntry

def frameChecks (bs : List UInt8) (p : Schema.Program) :=
  EchoWriteback.verify p && EchoShiftInput.verified bs && Walk.Send.writeTypes p &&
  Walk.Send.Slide.check p && Raw.EchoBudget.Guards.ShiftLoop.valid p &&
  Raw.EchoBudget.Guards.SendLoop.network p

theorem readyFrames (run : serviceAt bs slice = some p) (extra : frameChecks bs p = true) :
    Workers.FrameRule p Raw.EchoBudget.worker := by
  obtain ⟨source,_,valid⟩ := sameCore run
  simp only [supports,Bool.and_eq_true,and_assoc] at valid
  obtain ⟨_,_,_,_,frame,localOK,check,result,_,_,loop,slots,record,
    verified,flow,sender,_,_⟩ := valid
  simp only [frameChecks,Bool.and_eq_true,and_assoc] at extra
  obtain ⟨write,shiftProof,sendTypes,shiftCheck,shiftFlow,net⟩ := extra
  refine Workers.frameRule (Raw.uniqueAt (Coverage.Transcript.checked source).1)
    frame localOK result loop write check slots record shiftProof verified flow sender
    sendTypes shiftCheck shiftFlow ?_
  intro f _ h x xs u k acc s w z sent record receipt charged
  exact Raw.EchoBudget.Guards.SendLoop.charges net flow receipt charged

theorem referenceService (run : serviceAt bs slice = some p) (extra : frameChecks bs p = true) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice Raw.EchoBudget.worker))) := by
  obtain ⟨source,program,valid⟩ := sameCore run
  simp only [supports,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at valid
  obtain ⟨wide,safe,tested,types,_,_,check,_,ok,paid,_,_,_,_,_,_,layout,locks⟩ := valid
  exact scanned source safe program tested types ok (by decide) wide
    (Workers.uniformScans layout tested types locks check paid (readyFrames run extra))

#print axioms readyFrames
#print axioms referenceService
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
