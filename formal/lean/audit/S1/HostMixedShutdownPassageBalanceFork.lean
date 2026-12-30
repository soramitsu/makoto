import HostMixedShutdownPassageBalanceEntry
import HostMixedShutdownWorkerFork

/-! At an actual grant the worker must answer its own turns.
    A positive cap additionally requires exactly one increment
    and a signal. For a nonpositive receive both properties
    follow from the checked Echo worker path. -/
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

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

variable {status : Int}

def Reports (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (cap : Nat) (child : Mutex.Start) :=
  Workers.Duty p worker m child ∧ (0 < cap → Job m child true)

def Forks (p : Schema.Program) (worker : Raw.Budget) (slice : Nat)
    (m : Mutex.Machine) (j u : Signal.Joint) :=
  ∀ cap total v body l f fd status, Offer p worker slice cap total v body l f fd status →
    j.pool.tasks.read 1 = some (.live 10 v) → ∀ child,
    m.dispatch v = .spawn 14 child (Mutex.Accept.back (offeredAt v body l)) →
    u.pool.tasks.read j.pool.tasks.next = some (.live 14 child) →
    Reports p worker m cap child

def Successful (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
    ∀ now k t, step p level minimum slice worker m u now k = some t →
      Forks p worker slice m u t

theorem reads (read : Workers.Reads p worker m child (waiter cap))
    (law : Duration.ListenerRules p worker m) : Reports p worker m cap child := by
  have value : waiter cap = 0 ∨ waiter cap = 1 := by unfold waiter; split <;> simp
  refine ⟨read.duty law value,?_⟩
  intro pos
  rw [show waiter cap = 1 by simp [waiter,Nat.ne_of_gt pos]] at read
  obtain ⟨_,_,go,add,retire⟩ := read
  exact .next go (.add add (fun x ok => .signal (((retire x ok) m law).2 rfl).1))

theorem nonpositive [Meaning] (program : Duration.SharedEntry.inspect bs = some p)
    (tested : Duration.SharedEntry.statusTypes p = true) (code : Duration.layout p = true)
    (clear : Duration.clearEntry p = true) (room : 28 ≤ worker.steps)
    (offer : Offer p worker slice cap total v body l f fd status)
    (start : (system).dispatch v = .spawn 14 child (Mutex.Accept.back (offeredAt v body l)))
    (no : (v.data.host.tape 0 (Duration.SharedEntry.request status)).val.status ≤ 0) :
    Reports p worker system cap child := by
  have width : 27 + (decide (waiter cap ≠ 0)).toNat ≤ worker.steps := by
    cases decide (waiter cap ≠ 0) <;> simp <;> omega
  obtain ⟨_,go,read,_⟩ := Workers.fork (level := level) (minimum := minimum)
    (service := service) (caller := caller) (o := o) program tested code clear
    offer.src offer.fork offer.spare offer.late width no
  cases start.symm.trans go
  exact reads read (rules code clear)

#print axioms reads
#print axioms nonpositive
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
