import HostMixedShutdownWorkerDecisionCertified
import HostMixedShutdownWorkerRoundRepeat

/-! Separate repeated receives from post-send writeback. An
    incomplete prefix needs only the ordinary next-round rule,
    with the buffer and socket read from the reached store. -/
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

def MoreRounds (p : Schema.Program) (b : Budget) :=
  Workers.AtParser p b (fun g _ w x y body _ _ => Workers.More p g b w body x y)

def Writebacks (p : Schema.Program) (b : Budget) :=
  Workers.AtParser p b (fun g r w x y body inner a =>
    ∀ j, Restart p g b r w x body inner a j →
      Ready p b (draining (used w x)) (resumed w x body inner a j) →
      EchoFrameCall.Decision a (store w x a) (Continuous.Duration.SharedEntry.Walk.Scan.Decision.payload w x) (used w x) (parsedSize w x) →
      typed p g (store w x a) = true →
      Workers.Writes p b w x y body inner a j)

variable {bs : List UInt8}

theorem combine (tested : Continuous.Duration.SharedEntry.statusTypes p = true)
    (types : Continuous.Duration.SharedEntry.Walk.extentTypes p = true)
    (locks : Continuous.Duration.SharedEntry.Walk.Exit.checked p = true)
    (rounds : MoreRounds p worker) (writes : Writebacks p worker) :
    AfterDispatch p worker := by
  intro meaning f g decl body x y z q w ran frame sender sp sites inner point loc ops bundle
    accepted pos waiter depth room yes a received read typedAt code fn
  dsimp only
  intro parked j back ready out live
  refine ⟨?_,writes ran point bundle accepted pos waiter depth room yes
    a received read typedAt code fn parked j back ready out live⟩
  intro zero paid
  have h := Continuous.Duration.SharedEntry.Walk.layout ran.transferred point.worker
    bundle (by omega) (by omega)
  have reserved := Continuous.Duration.SharedEntry.Walk.Finish.received ran.transferred
    point h tested types pos waiter (by omega) yes received
  have reuse := Continuous.Duration.SharedEntry.Walk.Rounds.received ran.transferred
    point h tested types pos waiter (by omega) yes received
  have more : Workers.More p g worker w body x y := rounds ran point bundle accepted pos waiter depth room yes
    a received read typedAt code fn parked
  exact Workers.repeatDecision ran.transferred h locks reserved reuse read out live zero (by decide) paid more

#print axioms combine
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

theorem afterSend (source : echo bs = some p) (safe : Observation.accepts p = true)
    (program : Duration.SharedEntry.inspect bs = some p)
    (tested : statusTypes p = true) (types : Duration.SharedEntry.Walk.extentTypes p = true)
    (verified : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (check : Duration.SharedEntry.Walk.Scan.types p = true)
    (result : Duration.SharedEntry.Walk.Scan.resultType p = true)
    (ok : Publication.checked p Raw.EchoBudget.worker slice = true) (wide : 19 ≤ slice)
    (paid : Raw.EchoBudget.checked p = true)
    (valid : Raw.EchoBudget.Guards.FrameLoop.valid p = true)
    (slots : locals p = true) (record : acceptsRecord p = true)
    (writes : EchoSend.verify bs = true)
    (flow : Raw.EchoBudget.Guards.SendLoop.valid p = true)
    (sender : Duration.SharedEntry.Walk.Send.check p = true)
    (layout : Duration.layout p = true)
    (locks : Duration.SharedEntry.Walk.Exit.checked p = true)
    (rounds : Raw.EchoBudget.Guards.MoreRounds p Raw.EchoBudget.worker)
    (paths : Raw.EchoBudget.Guards.Writebacks p Raw.EchoBudget.worker) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice Raw.EchoBudget.worker))) :=
  afterDispatch source safe program tested types verified localOK check result ok wide paid valid
    slots record writes flow sender layout locks
    (Raw.EchoBudget.Guards.combine tested types locks rounds paths)

#print axioms afterSend
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
