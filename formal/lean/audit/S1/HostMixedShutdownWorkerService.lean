import HostMixedShutdownWorkerDecisionRound

/-! Run all source checks on the same program. The scheduler
    still has two semantic duties, on the next receive and on
    the reached writeback after a send. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

def supports (bs : List UInt8) (p : Schema.Program) (slice : Nat) :=
  decide (19 ≤ slice) && Observation.accepts p && statusTypes p &&
  Duration.SharedEntry.Walk.extentTypes p && EchoFrameInput.verified bs && Parser.check p &&
  Duration.SharedEntry.Walk.Scan.types p && Duration.SharedEntry.Walk.Scan.resultType p &&
  Publication.checked p Raw.EchoBudget.worker slice && Raw.EchoBudget.checked p &&
  Raw.EchoBudget.Guards.FrameLoop.valid p && locals p && acceptsRecord p &&
  EchoSend.verify bs && Raw.EchoBudget.Guards.SendLoop.valid p &&
  Duration.SharedEntry.Walk.Send.check p && Duration.layout p &&
  Duration.SharedEntry.Walk.Exit.checked p

def serviceAt (bs : List UInt8) (slice : Nat) : Option Schema.Program := do
  let p ← echo bs
  guard ((Duration.SharedEntry.inspect bs).isSome && supports bs p slice)
  return p

theorem sameCore (run : serviceAt bs slice = some p) :
    echo bs = some p ∧ Duration.SharedEntry.inspect bs = some p ∧ supports bs p slice = true := by
  simp only [serviceAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,Option.isSome_iff_exists] at run
  obtain ⟨_,input,_,⟨⟨other,read⟩,ok⟩,rfl⟩ := run
  have unique := Raw.uniqueAt (Coverage.Transcript.checked input).1
  have eq := (unique other).mp ((Duration.SharedEntry.inspected read).1 other |>.mpr rfl)
  exact ⟨input,eq ▸ read,ok⟩

theorem sourceService (run : serviceAt bs slice = some p)
    (rounds : Raw.EchoBudget.Guards.MoreRounds p Raw.EchoBudget.worker)
    (writes : Raw.EchoBudget.Guards.Writebacks p Raw.EchoBudget.worker) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice Raw.EchoBudget.worker))) := by
  obtain ⟨source,program,valid⟩ := sameCore run
  simp only [supports,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at valid
  obtain ⟨wide,safe,tested,types,frame,localOK,check,result,ok,paid,loop,slots,record,
    verified,flow,sender,layout,locks⟩ := valid
  exact afterSend source safe program tested types frame localOK check result ok wide paid loop
    slots record verified flow sender layout locks rounds writes

#print axioms sameCore
#print axioms sourceService
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
