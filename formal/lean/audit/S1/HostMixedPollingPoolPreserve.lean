import HostMixedPollingPoolCounter

/-! The cell account is a natural total modulo 2^64. An atomic
    load preserves the exact prior total. A fetch-add contributes
    one, including at the wrap boundary. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
namespace Polling

variable {p : Schema.Program} {f : Func} {m : Mutex.Machine}
    {t r s : Mutex.Table} {v u w child a : Mutex.Start} {st : PoolState emptyObs}
    {i tag : Nat} {act : Mutex.Act}

variable {fd : Int} {cap total : Nat} {body : Raw.Block} {l : Raw.Loop}
    {d : Again.Increment} {k : Option Tasks.TaskId → Mutex.Start}

variable {n minimum slice level : Nat} {worker b : Raw.Budget}
    {o : Heap.Oracle} {service : HostBox.Request emptyObs}

namespace PoolCounter
open Listener.Configured
open Mutex.Accept.Continuous.Duration

def delta : Mutex.Act → Nat
  | .atomic _ _ (.fetchAddWrap ..) => 1
  | _ => 0

theorem advance (ok : Allowed act) (add : m.wrap 3 = AtomicWords.add)
    (fire : Tasks.Fire m t i tag act (.running s)) (start : Rounds.Counter t n) :
    Rounds.Counter s (n + delta act) := by
  rcases ok with permitted | ⟨k,rfl⟩
  · have same : delta act = Rounds.addCount act := by
      cases act with
      | atomic =>
        obtain ⟨_,_,_,rfl⟩ := permitted
        rfl
      | _ => rfl
    rw [same]
    exact Rounds.counterFire permitted add fire start
  cases fire with
  | atomic found =>
    rw [start.value] at found
    cases found
    refine ⟨start.fresh,?_⟩
    simp [Tasks.Pool.replaceCell,Tasks.Table.put,Tasks.Atomic.commit,delta]

structure Law (m : Mutex.Machine) : Prop where
  add : m.wrap 3 = AtomicWords.add
  allowed : ∀ v, Allowed (m.dispatch v)

theorem resuming :
    Law (installed p service level minimum slice worker b o) :=
  ⟨rfl,classified⟩

def Valid (s : Mutex.Table) := ∃ n, Rounds.Counter s n

theorem Valid.cell (h : Valid s) : ∃ y, CounterAt s y := by
  obtain ⟨n,count⟩ := h
  refine ⟨(n : Int) % (2:Int)^64,count.value,?_⟩
  rw [Raw.Full.rangeEq]
  change 0 ≤ (n : Int) % (2:Int)^64 ∧ (n : Int) % (2:Int)^64 < (2:Int)^64
  exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩

theorem Valid.step (h : Valid t) (law : Law m)
    (turn : Tasks.Step m (.running t) (.running s)) : Valid s := by
  obtain ⟨n,count⟩ := h
  cases turn with
  | @schedule _ i tag v _ _ fire =>
    exact ⟨n + delta (m.dispatch v),advance (law.allowed v) law.add fire count⟩

theorem Valid.along (h : Valid t) (law : Law m)
    (path : Tasks.Reachable m (.running t) (.running s)) : Valid s := by
  generalize eq : (Tasks.State.running s : PoolState emptyObs) = z at path
  induction path generalizing s with
  | refl => cases eq; exact h
  | step _ move ih =>
    subst_vars
    cases move with
    | schedule slot turn =>
      exact (ih rfl).step law (.schedule slot turn)

theorem Valid.delay (h : Valid t) (law : Law m)
    (path : Delay m t (.running s)) : Valid s :=
  h.along law path.reachable

theorem Valid.same (h : Valid t) (cells : s.cells = t.cells) : Valid s := by
  obtain ⟨n,count⟩ := h
  exact ⟨n,by rw [cells];exact count.fresh,by rw [cells];exact count.value⟩

#print axioms advance
#print axioms resuming
#print axioms Valid.cell
#print axioms Valid.step
#print axioms Valid.along
#print axioms Valid.delay
#print axioms Valid.same
end PoolCounter
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
