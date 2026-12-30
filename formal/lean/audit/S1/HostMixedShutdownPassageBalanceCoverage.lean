import HostMixedShutdownPassageBalanceReceive
import HostMixedShutdownPassageGrantCoverage

/-! The full observation policy requires only the remaining
    positive receive worker cases, restricted to real grants
    from the already-normalized input. -/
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
local notation "configured" => model p req service req.budget.depth minimum slice worker

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {pick : Profiles.Policy}

def Payloads (p : Schema.Program) (pick : Profiles.Policy)
    (minimum slice : Nat) (worker : Raw.Budget) :=
  ∀ a, Awake a → a.next = 0 → ∀ rs : Machine.Tape emptyObs,
    Observation.tape emptyObs rs = rs → ∀ o v, Dispatch.start p (actual a o rs) = .handoff v →
    Remaining p (actual a o rs) (Both.fromPolicy pick a) minimum slice worker v

theorem admitted (source : echo bs = some p)
    (program : Duration.SharedEntry.inspect bs = some p)
    (tested : Duration.SharedEntry.statusTypes p = true)
    (ok : Publication.checked p worker slice = true)
    (room : 28 ≤ worker.steps) (wide : 19 ≤ slice)
    (payloads : Payloads p pick minimum slice worker) :
    Admitted p pick minimum slice worker := by
  intro a awake zero rs stable o v hit
  dsimp only
  intro yes z slots
  have start := opened (req := actual a o rs) (service := Both.fromPolicy pick a)
    (minimum := minimum) source ok awake.1 awake.2.1 awake.2.2.1 rfl hit
  have need : Needed p (actual a o rs) (Both.fromPolicy pick a) minimum slice worker v := by
    intro grant setup decoded
    have step := payloads a awake zero rs stable o v hit grant setup decoded
    exact ⟨fun _ => by omega,step.successful source program tested ok room⟩
  exact (need.checks ok start yes z slots).2

theorem certified (source : echo bs = some p) (safe : Observation.accepts p = true)
    (program : Duration.SharedEntry.inspect bs = some p)
    (tested : Duration.SharedEntry.statusTypes p = true)
    (ok : Publication.checked p worker slice = true)
    (room : 28 ≤ worker.steps) (wide : 19 ≤ slice)
    (payloads : Payloads p pick minimum slice worker) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice worker))) :=
  ListenerSteps.certified source safe ok wide
    (admitted source program tested ok room wide payloads)

#print axioms admitted
#print axioms certified
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
