import HostTypedExitLedger

/-! The two Core drops each remove exactly one counted reference.
    Replay the reference rule in source order and keep the other
    registry entries intact, independently of the remaining tasks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace ExitFrames


open Raw.Full.SharedHeap.Schedule (View Aligned)
open Mutex.Lifetime.Retire (erase)
variable {obs target : Machine.Obs} {p : Schema.Program} {q w : Node obs}
    {i j k n tag site level minimum slice : Nat} {r t : Pool obs}
    {base : Driver obs} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {name : Nat → Nat}

variable {s : S1.Frame} {f : Func} {l : SharedFrames.Registry}

def written (r : Pool obs) (q : Node obs) (s : S1.Frame) :=
  r.tasks.put 1 (some (.live 10 {q with aux := s}))

theorem decrease (parent : r.tasks.read 1 = some (.live 10 q)) (bound : 1 < r.tasks.next)
    (drops : Listener.Positive.dropBoth f q.aux = some s) (which : j = 1 ∨ j = 2) :
    (view obs j).count r.tasks j = (view obs j).count (written r q s) j + 1 := by
  obtain ⟨atom,lock,_,_,gone,free,other⟩ := Listener.Positive.released drops
  have localCount := released (n := 48) atom lock gone free other which
  have room : (if j = 1 then 12 else 17) < 48 := by split <;> decide
  rw [decide_eq_true room] at localCount
  have transfer := SharedHeap.Schedule.put (view obs j) bound
    (some (.live 10 {q with aux := s})) j
  rw [parent] at transfer
  change (view obs j).count (written r q s) j + (scan j q.aux 48).count j =
    (view obs j).count r.tasks j + (scan j s 48).count j at transfer
  rw [localCount] at transfer
  change _ + (_ + 1) = _ at transfer
  omega

def after (l : SharedFrames.Registry) (d : Jobs obs) (j : Nat) :=
  if (view obs j).count d j = 0 then l.put j none else l

def result (l : SharedFrames.Registry) (d : Jobs obs) := after (after l d 2) d 1

theorem elsewhere (ne : i ≠ j) (d : Jobs obs) :
    (after l d j).read i = l.read i := by
  unfold after
  split <;> simp [Tasks.Table.put,ne]

theorem gone {x : Tasks.Cell Raw.Full.Value} (slot : l.read i = some x) (d : Jobs obs) :
    (after l d i).read i = none ↔ (view obs i).count d i = 0 := by
  unfold after
  split <;> simp_all [Tasks.Table.put]

theorem cursor (d : Jobs obs) : (after l d j).next = l.next := by
  unfold after
  split <;> rfl

structure Receipt (r : Pool obs) (q : Node obs) (s : S1.Frame) (rx tx : Int) (n : Nat) : Prop where
  counter : ∃ old new, Paid r.tasks (written r q s) r.cells 2 17 q.data.next
    (Rounds.residue n) old new
  mutex : ∃ old new, Paid r.tasks (written r q s) (after r.cells (written r q s) 2)
    1 12 q.data.next (EchoLock.stats rx tx) old new
  counterDone : (result r.cells (written r q s)).read 2 = none ↔
    (view obs 2).count (written r q s) 2 = 0
  mutexDone : (result r.cells (written r q s)).read 1 = none ↔
    (view obs 1).count (written r q s) 1 = 0
  cursor : (result r.cells (written r q s)).next = r.cells.next
  other : ∀ i, i ≠ 1 → i ≠ 2 → (result r.cells (written r q s)).read i = r.cells.read i

theorem receipt {rx tx : Int} (parent : r.tasks.read 1 = some (.live 10 q))
    (bound : 1 < r.tasks.next) (drops : Listener.Positive.dropBoth f q.aux = some s)
    (read : SharedFrames.Reading r.cells rx tx n) : Receipt r q s rx tx n := by
  obtain ⟨_,_,_,stats,word,_⟩ := SharedFrames.values read
  refine ⟨pay word (decrease (j := 2) parent bound drops (.inr rfl)) (by decide) read.fresh
            (by rw [read.counter];rfl) 17 _,
          pay stats (decrease (j := 1) parent bound drops (.inl rfl)) (by decide) ?_ ?_ 12 _,?_,?_,?_,?_⟩
  · rw [cursor]
    exact Nat.lt_trans (by decide : 1 < 2) read.fresh
  · rw [elsewhere (by decide : 1 ≠ 2),read.mutex]
    rfl
  · unfold result
    rw [elsewhere (by decide : 2 ≠ 1)]
    exact gone read.counter _
  · exact gone ((elsewhere (by decide : 1 ≠ 2) _).trans read.mutex) _
  · unfold result
    rw [cursor,cursor]
  intro i one two
  unfold result
  rw [elsewhere one,elsewhere two]

#print axioms elsewhere
#print axioms gone
#print axioms cursor
#print axioms decrease
#print axioms receipt
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
