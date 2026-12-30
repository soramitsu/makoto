import HostMixedShutdownPassageGrantRuntime

/-! Once a short count has been read, the listener needs
    a live worker, a stored permit or a delivered wake. Either
    type of notice survives the interval before site 72. -/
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

def Credit (j : Signal.Joint) : Prop :=
  HasWorker j ∨ j.main.permit = true ∨ j.main.wake.isSome = true

theorem Credit.resumed (credit : Credit j) :
    Credit ⟨j.pool.resume 1 10 w,j.main⟩ := by
  rcases credit with ⟨i,lo,tag,worker,live⟩|note
  · refine .inl ⟨i,lo,tag,worker,?_⟩
    simp [Tasks.Pool.resume,Tasks.Table.put,live,show i ≠ 1 by omega]
  exact .inr note

theorem Credit.blocked (credit : Credit j) (h : Mode j) (wait : j.main.wait = .park none) :
    HasWorker j := by
  rcases h.2.2 with ready|⟨_,_,_,⟨_,none,off⟩|⟨ready,_⟩⟩
  · rw [ready.1] at wait; contradiction
  · simpa [Credit,off,none] using credit
  rw [ready] at wait; contradiction

theorem Credit.notice (h : Mode j) (notice : Signal.Signalled p worker m j i u) : Credit u := by
  right
  rw [notice.wake]
  simp only [Cooperative.unpark,h.2.1,Option.isSome_none,Bool.false_eq_true,if_false]
  split
  · exact .inr rfl
  exact .inl rfl

theorem remains (live : s.tasks.read i = some (.live tag w)) (prior : i < s.tasks.next)
    (notRet : ∀ value, act ≠ .ret value)
    (run : Tasks.Fire m s i tag act (.running t)) :
    ∃ q, t.tasks.read i = some (.live tag q) := by
  cases run with
  | finish => exact (notRet _ rfl).elim
  | spawnYes =>
    simp [Tasks.Table.push,Tasks.Table.put,Tasks.Pool.resume,Nat.ne_of_lt prior]
  | @join j _ _ _ done =>
    have diff : i ≠ j := by intro eq; subst j; rw [live] at done; cases done
    simp [Tasks.Table.put,Tasks.Pool.resume,diff]
  | _ => simp [Tasks.Pool.resume,Tasks.Table.put,Tasks.Pool.replaceCell]

def Sends (m : Mutex.Machine) (j : Signal.Joint) :=
  ∀ v, j.pool.tasks.read 1 = some (.live 10 v) → (Again.atPC v = 69 ∨ Again.atPC v = 72) →
    ∀ i, 2 ≤ i → ∀ tag w, j.pool.tasks.read i = some (.live tag w) →
      ∀ value, m.dispatch w ≠ .ret value

theorem backgroundCredit (h : Mode j) (paid : Signal.Paid p worker j.pool xs)
    (send : Sends m j) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (pc : Again.atPC v = 69 ∨ Again.atPC v = 72)
    (ev : Signal.Event p worker b m j k u) (off : Signal.slot k ≠ 1) : Credit u := by
  cases ev with
  | @select u i tag w grant same slot free run =>
    obtain ⟨pos,prior,_⟩ := paid.rows.active slot
    change i ≠ 1 at off
    have lo : 2 ≤ i := by omega
    exact .inl ⟨i,lo,tag,remains slot prior (send _ live pc i lo _ _ slot) run⟩
  | signal notice => exact Credit.notice h notice
  | park | wake => exact (off rfl).elim

#print axioms Credit.resumed
#print axioms Credit.blocked
#print axioms Credit.notice
#print axioms remains
#print axioms backgroundCredit
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
