import HostMixedShutdownPassageFrontierSource
import HostMixedObservationSource

/-! Reduce every observation to the listener at the reference
    observation. The single-step closure condition only concerns
    continuation tapes, not safety of any other execution. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
open Interrupt.Restart (First Front Reached)
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

variable {s t : Mutex.Table}
open Publication (reader model idle readSetup)

variable {bs : List UInt8}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {observer bytes : List UInt8} {doc : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

def reference (p : Schema.Program) (pick : Profiles.Policy)
    (minimum slice : Nat) (worker : Raw.Budget) : Observation.Reference :=
  fun a => Interrupt.serviceAt p (Both.fromPolicy pick a) a.budget.depth minimum slice worker

def Granted (p : Schema.Program) (pick : Profiles.Policy)
    (minimum slice : Nat) (worker : Raw.Budget) :=
  ∀ a, Awake a → a.next = 0 → ∀ rs : Machine.Tape emptyObs,
    Observation.tape emptyObs rs = rs → ∀ o v, Dispatch.start p (actual a o rs) = .handoff v →
      Test p (actual a o rs) (Both.fromPolicy pick a) minimum slice worker v

theorem projected (source : echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (grants : Granted p pick minimum slice worker) :
    Observation.Projected bs p (reference p pick minimum slice worker) := by
  intro a awake zero rs same o
  exact runtime (req := actual a o rs) (service := Both.fromPolicy pick a)
    source ok awake.1 awake.2.1 awake.2.2.1 rfl (grants a awake zero rs same o)

theorem observations (source : echo bs = some p) (safe : Observation.accepts p = true)
    (ok : Publication.checked p worker slice = true)
    (closed : ∀ a, Awake a → a.next = 0 →
      Observation.Closed (reference p pick minimum slice worker a))
    (grants : Granted p pick minimum slice worker) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice worker))) := by
  have read := (Transcript.checked source).1
  have shallow := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have test := (Bool.and_eq_true_iff.mp (Decision.required (Shallow.facts shallow).1).2.2).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp test).1).1).1
  have start := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).2
  apply (Offset.absolute source start _).mpr
  apply (Observation.single read safe).mpr
  exact (Observation.unlift read safe closed).mpr (projected source ok grants)

#print axioms projected
#print axioms observations
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
