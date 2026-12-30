import HostMixedShutdownWorkerLatestExit

/-! A single successful computation per activated positive worker
    supplies both the listener and child proofs, including arbitrary
    old counter values and arbitrary intervening clock choices. -/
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

def CheckedPaths (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) : Prop :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
    ∀ now k t, step p level minimum slice worker m u now k = some t →
    ∀ cap total v body l f fd status, Offer p worker slice cap total v body l f fd status →
      u.pool.tasks.read 1 = some (.live 10 v) → ∀ child,
      m.dispatch v = .spawn 14 child (Mutex.Accept.back (offeredAt v body l)) →
      t.pool.tasks.read u.pool.tasks.next = some (.live 14 child) →
      0 < (v.data.host.tape 0 (Duration.SharedEntry.request status)).val.status →
      ∀ w, Duration.activate p worker child = some w →
        ∃ n, Workers.accepts p worker n (waiter cap) w = true

theorem CheckedPaths.paths (law : Duration.ListenerRules p worker m)
    (runs : CheckedPaths p level minimum slice worker m j) :
    Paths p level minimum slice worker m j := by
  intro ks u added replayed now k t hit cap total v body l f fd status offer live child start born yes
  intro w active
  obtain ⟨n,ok⟩ := runs ks u added replayed now k t hit _ _ _ _ _ _ _ _ offer live _ start born yes w active
  exact ⟨n,Workers.accepts.routes law ok⟩

def CheckedGrants (p : Schema.Program) (pick : Profiles.Policy)
    (minimum slice : Nat) (worker : Raw.Budget) :=
  ∀ a, Awake a → a.next = 0 → ∀ rs : Machine.Tape emptyObs,
    Observation.tape emptyObs rs = rs → ∀ o v, Dispatch.start p (actual a o rs) = .handoff v →
    let req := actual a o rs
    let service := Both.fromPolicy pick a
    Publication.granted req service v = true →
    ∀ z, readSetup p req v = some z →
      CheckedPaths p req.budget.depth minimum slice worker
        (model p req service req.budget.depth minimum slice worker)
        (idle (Counter.launch v z.job z.body))

theorem CheckedGrants.certified (source : echo bs = some p) (safe : Observation.accepts p = true)
    (program : Duration.SharedEntry.inspect bs = some p)
    (tested : Duration.SharedEntry.statusTypes p = true)
    (ok : Publication.checked p worker slice = true)
    (room : 28 ≤ worker.steps) (wide : 19 ≤ slice)
    (paths : CheckedGrants p pick minimum slice worker) :
    Certified bs p (relative (Observation.family (reference p pick minimum slice worker))) := by
  apply Routes.certified source safe program tested ok room wide
  intro a awake zero rs stable o v hit
  dsimp only
  intro yes z slot
  simp only [Publication.checked,checked,Bool.and_eq_true] at ok
  exact (paths a awake zero rs stable o v hit yes z slot).paths (rules ok.2.1.2 ok.2.2)

#print axioms CheckedPaths.paths
#print axioms CheckedGrants.certified
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
