import HostMixedShutdownPassageGrantSource

/-! A capped Echo worker contributes one increment, then
    notifies before retiring. The flag is true exactly while
    the worker still owes its increment. Ordinary local turns
    may occur on either side of the atomic action. -/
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

inductive Job (m : Mutex.Machine) : Mutex.Start → Bool → Prop where
  | next {v w : Mutex.Start} {flag : Bool} (go : m.dispatch v = .next w)
      (later : Job m w flag) : Job m v flag
  | lock {v : Mutex.Start} {flag : Bool} {d : Tasks.Lock Mutex.Start EchoLock.V Raw.Full.Fault}
      (go : m.dispatch v = .withLock 1 2 d)
      (later : ∀ old oracle write x, d.body old oracle (.ok (write,x)) →
        Job m (d.resume x) flag) : Job m v flag
  | add {v : Mutex.Start} {f : EchoCounter.K Mutex.Start}
      (go : m.dispatch v = .atomic 2 3 (EchoCounter.op .service f))
      (later : ∀ x, Raw.Data.inRange .U64 x = true →
        Job m (f 35 (EchoCounter.word x)) false) : Job m v true
  | signal {v : Mutex.Start} (post : m.dispatch v = .fault .invalid) : Job m v false

theorem Job.notRet (h : Job m v flag) (value : Raw.Full.Value) : m.dispatch v ≠ .ret value := by
  cases h with
  | next go _ | lock go _ | add go _ | signal go => rw [go];simp

theorem Job.paid (h : Job m v flag) (post : m.dispatch v = .fault .invalid) :
    flag = false := by
  cases h with
  | next go _ | lock go _ | add go _ => rw [go] at post; contradiction
  | signal => rfl

structure Pending (m : Mutex.Machine) (s : Mutex.Table) (due : List Nat) : Prop where
  unique : due.Nodup
  owns : ∀ i, i ∈ due → 2 ≤ i ∧ ∃ w, s.tasks.read i = some (.live 14 w)
  active : ∀ i, 2 ≤ i → ∀ w, s.tasks.read i = some (.live 14 w) →
    Job m w (decide (i ∈ due))

def Account (m : Mutex.Machine) (s : Mutex.Table) (total : Nat) : Prop :=
  ∃ due count, Pending m s due ∧ Rounds.Counter s count ∧ count + due.length = total

theorem Account.start (p : Schema.Program) (worker : Raw.Budget) (v : Mutex.Start) (job : Constructor.Request) (body : Raw.Block) :
    Account m (Counter.launch v job body) 0 := by
  refine ⟨[],0,⟨List.nodup_nil,by simp,?_⟩,PoolCounter.initial _ _ _,rfl⟩
  intro i low w live
  have high := ((Passage.paid (p := p) (worker := worker) v job body).rows.active live).2.1
  change i < 2 at high
  omega

#print axioms Job.notRet
#print axioms Job.paid
#print axioms Account.start
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
