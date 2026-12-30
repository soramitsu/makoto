import HostMixedShutdownPassageFrontierScan

/-! The receipt theorem needs only post-publication readiness
    and the first uncapped budget for empty observations.
    The previous driver still covers other observations. -/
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

def Duties (bs : List UInt8) (p : Schema.Program) (pick : Profiles.Policy)
    (minimum extra : Nat) (worker : Raw.Budget) (prior : Drivers) :=
  (∀ a, Awake a → a.next = 0 → ∀ tape o v, Dispatch.start p (actual a o tape) = .handoff v →
    Test p (actual a o tape) (Both.fromPolicy pick a) minimum (extra+1) worker v) ∧
  (∀ a, Awake a → a.next = 0 → ∀ obs, obs ≠ emptyObs → ∀ tape o,
    let req := actual a o tape
    Runtime p req (prior obs a) (Dispatch.read bs req))

theorem allCallers (source : echo bs = some p)
    (ok : Publication.checked p worker (extra+1) = true)
    (duties : Duties bs p pick minimum extra worker prior) :
    AtZero bs p (Interrupt.policy pick p minimum extra worker prior) := by
  intro a awake zero obs tape o
  by_cases same : obs = emptyObs
  · subst obs
    rw [Interrupt.atCaller awake]
    exact runtime (req := actual a o tape) (service := Both.fromPolicy pick a)
      source ok awake.1 awake.2.1 awake.2.2.1 rfl (duties.1 a awake zero tape o)
  simp only [Interrupt.policy,dif_neg same]
  exact duties.2 a awake zero obs same tape o

theorem certified (receipt : Receipts.Listener.verify bs observer profile bytes rows =
      some (doc,p,packet,ls))
    (ok : Publication.checked p worker (extra+1) = true)
    (duties : Duties bs p pick minimum extra worker prior) :
    Certified bs p (relative (Interrupt.policy pick p minimum extra worker prior)) := by
  obtain ⟨_,_,source,_⟩ := Receipts.Listener.checked receipt
  have shallow := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have test := (Bool.and_eq_true_iff.mp (Decision.required (Shallow.facts shallow).1).2.2).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp test).1).1).1
  have start := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).2
  exact (Offset.absolute source start _).mpr (allCallers source ok duties)

#print axioms allCallers
#print axioms certified
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
