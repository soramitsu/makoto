import HostMixedShutdownPassageGrantPrefix

/-! For a parked listener a live worker is necessary for
    progress. Any answered worker provides a continuing step.
    Queued wakes and immediate permits require no worker. -/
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

def WorkerAnswers (p : Schema.Program) (worker b : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) : Prop :=
  ∀ i tag w, 2 ≤ i → j.pool.tasks.read i = some (.live tag w) →
    Signal.Tree.answered p worker b m j i w = true

def HasWorker (j : Signal.Joint) : Prop :=
  ∃ i, 2 ≤ i ∧ ∃ tag w, j.pool.tasks.read i = some (.live tag w)

def CanWake (j : Signal.Joint) : Prop := j.main.wait = .park none → HasWorker j

theorem move (ok : Signal.Tree.answered p worker b m j i w = true)
    (free : j.main.wait = .park none → i ≠ 1) :
    Signal.zero p b m j = true ∨ ∃ k u, Signal.step p worker b m j k = some u := by
  simp only [Signal.Tree.answered,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Option.isSome_iff_exists,List.all_eq_true] at ok
  rcases ok with ((off|⟨_,(stop|⟨_,sleep⟩)|⟨_,wake⟩⟩)|⟨_,post⟩)|all
  · simp only [Signal.Tree.suspended,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at off
    exact (free off.1.1.2 off.1.1.1).elim
  · exact .inl stop
  · exact .inr ⟨.park 0,_,sleep⟩
  · exact .inr ⟨.wake,_,wake⟩
  · exact .inr ⟨.signal i,_,post⟩
  have mem : false ∈ Listener.Segments.grants (m.dispatch w) := by
    cases m.dispatch w <;> simp [Listener.Segments.grants]
  obtain ⟨_,hit⟩ := all false mem
  exact .inr ⟨.select i false,_,hit⟩

theorem necessary (paid : Signal.Paid p worker j.pool xs)
    (ready : Signal.Tree.Ready p worker b m j) : CanWake j := by
  intro wait
  have off {i tag : Nat} {v : Mutex.Start}
      (live : j.pool.tasks.read i = some (.live tag v)) (other : i ≠ 1) : HasWorker j := by
    have pos := (paid.rows.active live).1
    exact ⟨_,by omega,_,_,live⟩
  rcases ready.2 with zero|⟨k,u,hit⟩
  · have active := (Signal.returns zero).1.1
    rw [active] at wait
    contradiction
  cases k with
  | select i yes =>
    by_cases eq : i = 1
    · subst i
      rw [Signal.step,(Signal.blocked (now := 0) («budget» := b) wait).1] at hit
      contradiction
    simp only [Signal.step,Signal.turn] at hit
    split at hit <;> try contradiction
    rename_i tag q live
    exact off live eq
  | signal i =>
    have sent := Signal.signalled hit
    obtain ⟨_,_,_,_,live,_⟩ := sent.issued
    exact off live sent.worker
  | park now =>
    rw [Signal.step,(Signal.blocked (base := m) (b := worker) (yes := false) wait).2.2] at hit
    contradiction
  | wake =>
    rw [Signal.step,(Signal.blocked (base := m) (b := worker) (now := 0) (yes := false) wait).2.1] at hit
    contradiction

#print axioms move
#print axioms necessary
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
