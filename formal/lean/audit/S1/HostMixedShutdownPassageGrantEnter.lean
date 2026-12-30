import HostMixedShutdownPassageGrantWake

/-! Open just the first constructor of a pre-shutdown prefix.
    This identifies the transition to a fresh poll and prevents
    an arbitrary partially completed drain from seeding credit. -/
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

namespace ListenerSteps
open Listener.Positive (codes)
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

local notation "budget" => clock level minimum slice j
local notation "answered" => Signal.Tree.answered p worker budget m j 1
local notation "mainOK" => Signal.Tree.answered p worker budget system j 1

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

inductive Head (p : Schema.Program) (m : Mutex.Machine) (v : Mutex.Start) (n : Nat) : Prop where
  | done {f : Func} {body : Raw.Block} {z : Shutdown.Spans} {fd : Int} {cap total : Nat}
      (src : Shutdown.Layout p f body z) (ready : Shutdown.Ready p f body z v fd cap total)
      (late : 38 ≤ v.ctrl.ticks)
  | localStep {w : Mutex.Start} (next : m.dispatch v = .next w) (later : Prefix p m w n)
  | launch {child : Mutex.Start} {back : Post.Task → Mutex.Start}
      (start : m.dispatch v = .spawn 14 child back) (resume : ∀ id, Prefix p m (back id) n)
  | add {d : Again.Increment} (charge : m.dispatch v = .atomic 2 3 (EchoCounter.op .failed d.resume))
      (resume : ∀ x, Raw.Data.inRange .U64 x = true →
        Prefix p m (d.resume 42 (EchoCounter.word x)) n)

theorem head (h : Prefix p m v (n+1)) : Head p m v n := by
  cases h with
  | route path =>
    cases path with
    | done src ready late => exact .done src ready late
    | localStep _ next later => exact .localStep next (.route later)
    | launch _ start resume => exact .launch start (fun id => .route (resume id))
    | add _ charge resume => exact .add charge (fun x range => .route (resume x range))
  | localStep _ next later => exact .localStep next later
  | launch _ start resume => exact .launch start resume
  | add _ charge resume => exact .add charge resume

theorem enter (h : Prefix p m v (n+1))
    (live : j.pool.tasks.read 1 = some (.live 10 v)) (low : 1 < j.pool.tasks.next)
    (valid : PoolCounter.Valid j.pool) (law : PoolCounter.Law m)
    (ev : Signal.Event p worker b m j k u) (main : Signal.slot k = 1) :
    Watching p j ∨ ∃ w, u.pool.tasks.read 1 = some (.live 10 w) ∧ Prefix p m w n := by
  have fire := parentTurn live ev main h.away
  cases head h with
  | done src ready late => exact .inl ⟨_,_,_,_,_,_,_,src,live,late,.poll ready⟩
  | localStep next later =>
    rw [next] at fire
    obtain ⟨pool,state⟩ := u
    cases fire
    exact .inr ⟨_,rfl,later⟩
  | launch start resume =>
    rw [start] at fire
    obtain ⟨pool,state⟩ := u
    cases fire with
    | spawnNo => exact .inr ⟨_,rfl,resume none⟩
    | spawnYes =>
      refine .inr ⟨_,?_,resume (some j.pool.tasks.next)⟩
      simp [Tasks.Table.push,Tasks.Pool.resume,Tasks.Table.put,Nat.ne_of_lt low]
  | add charge resume =>
    rw [charge] at fire
    obtain ⟨x,cell,range⟩ := valid.cell
    have eq := Tasks.State.running.inj ((EchoCounter.transition law.add cell).mp fire)
    refine .inr ⟨_,?_,resume x range⟩
    rw [eq]
    rfl

#print axioms head
#print axioms enter
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
