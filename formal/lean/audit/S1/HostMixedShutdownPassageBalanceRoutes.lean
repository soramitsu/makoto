import HostMixedShutdownPassageBalanceRouted
import HostMixedShutdownPassageBalanceCoverage

/-! A finite lock path at each positive grant is sufficient for
    the lifted service. The bound may differ at every grant. -/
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

def Paths (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) : Prop :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
    ∀ now k t, step p level minimum slice worker m u now k = some t →
    ∀ cap total v body l f fd status, Offer p worker slice cap total v body l f fd status →
      u.pool.tasks.read 1 = some (.live 10 v) → ∀ child,
      m.dispatch v = .spawn 14 child (Mutex.Accept.back (offeredAt v body l)) →
      t.pool.tasks.read u.pool.tasks.next = some (.live 14 child) →
      0 < (v.data.host.tape 0 (Duration.SharedEntry.request status)).val.status →
      Routed p worker m cap child

theorem Paths.positive (source : echo bs = some p)
    (program : Duration.SharedEntry.inspect bs = some p)
    (ok : Publication.checked p worker slice = true) (room : 28 ≤ worker.steps)
    (paths : Paths p level minimum slice worker system j) :
    Positive p level minimum slice worker system j := by
  intro ks u added replayed now k t hit cap total v body l f fd status offer live child start born yes
  obtain ⟨_,seen,_⟩ := Transcript.checked source
  obtain ⟨_,_,_,⟨model,_⟩,_⟩ := HostReserve.VC.Package.Echo.inspected seen
  letI : Meaning := model
  simp only [Publication.checked,checked,Bool.and_eq_true] at ok
  exact activate program ok.2.1.2 ok.2.2 room offer start
    (paths ks u added replayed now k t hit _ _ _ _ _ _ _ _ offer live _ start born yes)

def Routes (p : Schema.Program) (pick : Profiles.Policy)
    (minimum slice : Nat) (worker : Raw.Budget) :=
  ∀ a, Awake a → a.next = 0 → ∀ rs : Machine.Tape emptyObs,
    Observation.tape emptyObs rs = rs → ∀ o v, Dispatch.start p (actual a o rs) = .handoff v →
    let req := actual a o rs
    let service := Both.fromPolicy pick a
    Publication.granted req service v = true →
    ∀ z, readSetup p req v = some z →
      Paths p req.budget.depth minimum slice worker
        (model p req service req.budget.depth minimum slice worker)
        (idle (Counter.launch v z.job z.body))

theorem Routes.certified (source : echo bs = some p) (safe : Observation.accepts p = true)
    (program : Duration.SharedEntry.inspect bs = some p)
    (tested : Duration.SharedEntry.statusTypes p = true)
    (ok : Publication.checked p worker slice = true)
    (room : 28 ≤ worker.steps) (wide : 19 ≤ slice)
    (paths : Routes p pick minimum slice worker) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice worker))) := by
  apply Balance.certified source safe program tested ok room wide
  intro a awake zero rs stable o v hit yes z slot
  exact (paths a awake zero rs stable o v hit yes z slot).positive source program ok room

#print axioms Paths.positive
#print axioms Routes.certified
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
