import HostTypedShared
import HostCellRetire
import TaskSelectionRange

/-! Count the actual visible references to one shared cell. The
    projection uses the same 48 auxiliary slots as Lifetime.owners.
    Occupied worker rows count until they become done. -/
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

abbrev Jobs (obs : Machine.Obs) := Tasks.Table (Tasks.Thread (Node obs) Raw.Full.Value)

def scan (j : Nat) (slots : S1.Frame) (n : Nat) :=
  (List.range n).flatMap fun k => (Mutex.Lifetime.refs id (slots k)).filter (· == j)

def view (obs : Machine.Obs) (j : Nat) : SharedHeap.Schedule.View (Node obs) Raw.Full.Value :=
  ⟨fun q => scan j q.aux 48,fun _ => []⟩

variable {a : Jobs obs} {s u : S1.Frame}

theorem next :
    scan j s (n+1) = scan j s n ++ (Mutex.Lifetime.refs id (s n)).filter (· == j) := by
  simp [scan,List.range_succ]

theorem absent (ne : i ≠ j) : ((view obs j).stack q).count i = 0 := by
  apply List.count_eq_zero.mpr
  intro member
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp member
  exact ne (beq_iff_eq.mp (List.mem_filter.mp hit).2)

theorem totalAbsent (ne : i ≠ j) : (view obs j).count a i = 0 := by
  obtain ⟨m,read⟩ := a
  induction m with
  | zero => rfl
  | succ m ih =>
    change (view obs j).count ⟨m,read⟩ i + ((view obs j).ids (read m)).count i = 0
    rw [ih,Nat.zero_add]
    cases read m with
    | none => rfl
    | some row =>
      cases row with
      | done => rfl
      | live => exact absent ne

theorem held (pos : i < a.next) (live : a.read i = some (.live tag q))
    (slot : k < 48) (seen : j ∈ Mutex.Lifetime.refs id (q.aux k)) :
    0 < (view obs j).count a j := by
  have member : j ∈ (view obs j).stack q :=
    List.mem_flatMap.mpr ⟨k,List.mem_range.mpr slot,List.mem_filter.mpr ⟨seen,beq_self_eq_true _⟩⟩
  have hit := List.count_pos_iff.mpr member
  have more := SharedHeap.Schedule.put (view obs j) pos none j
  rw [live] at more
  change _ + ((view obs j).stack q).count j = _ + 0 at more
  omega

theorem released (atom : s 17 = some (.shared (.atomic 2)))
    (lock : s 12 = some (.shared (.mutex 1))) (gone : u 17 = none) (free : u 12 = none)
    (other : ∀ i, i ≠ 17 → i ≠ 12 → u i = s i) (which : j = 1 ∨ j = 2) :
    (scan j s n).count j = (scan j u n).count j + (decide ((if j = 1 then 12 else 17) < n)).toNat := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [next,next,List.count_append,List.count_append]
    by_cases a : n = 17
    · subst n
      rcases which with rfl | rfl <;>
        simp [atom,gone,Mutex.Lifetime.refs] at ih ⊢ <;> omega
    by_cases l : n = 12
    · subst n
      rcases which with rfl | rfl <;>
        simp [lock,free,Mutex.Lifetime.refs] at ih ⊢ <;> omega
    rw [other n a l]
    have eq : (if j = 1 then 12 else 17) < n + 1 ↔ (if j = 1 then 12 else 17) < n := by
      split <;> omega
    simp only [eq]
    omega

#print axioms next
#print axioms absent
#print axioms totalAbsent
#print axioms held
#print axioms released
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
