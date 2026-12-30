import HostMixedShutdownWorkerDecisionCredit
import HostMixedShutdownFrameCertified

/-! Each actual grant pays for the first decision. The remaining
    duty starts at the lock or sender selected by the parser. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Continuous.Duration.SharedEntry (frameState used)
open Continuous.Duration.SharedEntry.Walk.Scan (Restart resumed)

open Continuous.Duration.SharedEntry (parsedSize)
open Continuous.Duration.SharedEntry.Walk.Scan.Decision (output store payload locals acceptsRecord)

def AfterDecision (p : Schema.Program) (b : Budget) :=
  Workers.AtParser p b (fun g r w x y body inner a =>
    ∀ j, Restart p g b r w x body inner a j →
      Ready p b (draining (used w x)) (resumed w x body inner a j) →
      EchoFrameCall.Decision a (store w x a) (Continuous.Duration.SharedEntry.Walk.Scan.Decision.payload w x) (used w x) (parsedSize w x) →
      typed p g (store w x a) = true →
      Workers.evaluate p b y (output w x body inner a j) = true)

theorem decisions (ok : checked p = true) (progress : ParserSamples p worker)
    (slots : locals p = true) (record : acceptsRecord p = true)
    (rest : AfterDecision p worker) :
    Workers.Returns p worker := by
  intro meaning f g decl body x y z q w ran frame sender sp sites inner point loc ops bundle
    accepted pos waiter depth room yes a received read typedAt code fn
  dsimp only
  intro parked j back
  have data : Samples p g worker (frameState w x body inner frame code a) (parser (used w x)) :=
    progress ran point bundle accepted pos waiter depth room yes a received read typedAt code fn parked
  have ready := resumedReady (parserReady ok ran point fn read) data back
  have layout := Continuous.Duration.SharedEntry.Walk.layout ran.transferred point.worker
    bundle (by omega) (by omega)
  obtain ⟨path,out,live⟩ := Continuous.Duration.SharedEntry.Walk.Scan.Decision.exit
    slots record layout point read back.typedAt ready
  have finished := rest ran point bundle accepted pos waiter depth room yes
    a received read typedAt code fn parked j back ready out live
  obtain ⟨n,done⟩ := Workers.evaluated.mp finished
  exact Workers.evaluated.mpr ⟨n,Workers.rewind path done⟩

#print axioms decisions
end Makoto.S1.Raw.EchoBudget.Guards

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

theorem afterDecision (source : echo bs = some p) (safe : Observation.accepts p = true)
    (program : Duration.SharedEntry.inspect bs = some p)
    (tested : statusTypes p = true) (types : Duration.SharedEntry.Walk.extentTypes p = true)
    (verified : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (check : Duration.SharedEntry.Walk.Scan.types p = true)
    (result : Duration.SharedEntry.Walk.Scan.resultType p = true)
    (ok : Publication.checked p Raw.EchoBudget.worker slice = true) (wide : 19 ≤ slice)
    (paid : Raw.EchoBudget.checked p = true)
    (valid : Raw.EchoBudget.Guards.FrameLoop.valid p = true)
    (slots : locals p = true) (record : acceptsRecord p = true)
    (paths : Raw.EchoBudget.Guards.AfterDecision p Raw.EchoBudget.worker) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice Raw.EchoBudget.worker))) :=
  afterParser source safe program tested types verified localOK check result ok wide paid valid
    (Raw.EchoBudget.Guards.decisions paid (Raw.EchoBudget.Guards.FrameLoop.all valid) slots record paths)

#print axioms afterDecision
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
