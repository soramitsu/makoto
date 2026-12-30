import HostMixedShutdownFrameSamples
import HostMixedShutdownWorkerScannerCertified

/-! The checked worker allowance covers the parser on every admitted
    first read. Only the reached return-site route remains. -/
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

theorem parserFunded (paid : Raw.EchoBudget.checked p = true)
    (valid : Raw.EchoBudget.Guards.FrameLoop.valid p = true) :
    Workers.ParserRooms p Raw.EchoBudget.worker :=
  Raw.EchoBudget.Guards.parserRooms paid (Raw.EchoBudget.Guards.FrameLoop.all valid)

theorem afterParser (source : echo bs = some p) (safe : Observation.accepts p = true)
    (program : Duration.SharedEntry.inspect bs = some p)
    (tested : statusTypes p = true) (types : Duration.SharedEntry.Walk.extentTypes p = true)
    (verified : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (check : Duration.SharedEntry.Walk.Scan.types p = true)
    (result : Duration.SharedEntry.Walk.Scan.resultType p = true)
    (ok : Publication.checked p Raw.EchoBudget.worker slice = true) (wide : 19 ≤ slice)
    (paid : Raw.EchoBudget.checked p = true)
    (valid : Raw.EchoBudget.Guards.FrameLoop.valid p = true)
    (paths : Workers.Returns p Raw.EchoBudget.worker) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice Raw.EchoBudget.worker))) :=
  parsed source safe program tested types verified localOK check result ok (by decide) wide
    (by decide) (parserFunded paid valid) paths

#print axioms parserFunded
#print axioms afterParser
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
