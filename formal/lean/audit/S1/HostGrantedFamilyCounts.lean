import HostGrantedFamilyFrames

/-! The side table carries two aliases per live worker and a
    separate pair for the parent. Count occurrences in all active
    task frames and all published payloads, including repetitions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

theorem visible (f : Frames r) (lt : i < r.tasks.next) :
    policy.view.ids (r.tasks.read i) = if awake (r.tasks.read i) then [101,102] else [] := by
  have checked := List.all_eq_true.mp f.owners i (List.mem_range.mpr lt)
  cases hit : r.tasks.read i with
  | none => rfl
  | some thread =>
    cases thread with
    | done => rfl
    | live tag q =>
      rw [hit] at checked
      exact beq_iff_eq.mp checked

theorem counted (f : Frames r) (id : Nat) (le : k ≤ r.tasks.next) :
    ((List.range k).flatMap (fun i => policy.view.ids (r.tasks.read i))).count id =
      (((List.range k).filter (worker r)).length + if 1 < k then 1 else 0) *
        [101,102].count id := by
  induction k with
  | zero => simp
  | succ k ih =>
    have earlier := ih (by omega)
    rw [List.range_succ,List.flatMap_append,List.filter_append,List.count_append,earlier]
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,visible f le]
    by_cases one : k = 1
    · subst k
      obtain ⟨q,main⟩ := f.rows.parent
      simp [worker,main,awake,Nat.add_mul]
    have was : 1 < k+1 ↔ 1 < k := by omega
    cases alive : awake (r.tasks.read k) <;>
      simp [worker,alive,one,was,Nat.add_mul,Nat.add_right_comm]

theorem inventory (f : Frames r) (id : Nat) :
    Payload.total policy.view policy.read r id =
      ((workers r).length+1) * [101,102].count id := by
  have none : Payload.Inventory.entries (Payload.held policy.read) r.cells = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j _
    cases r.cells.read j <;> rfl
  rw [← Payload.Inventory.occurrences,Payload.Inventory.inspect,none,List.append_nil,
    Payload.Inventory.entries,counted f _ (Nat.le_refl _)]
  have low := f.rows.cursor
  simp [workers,show 1 < r.tasks.next by omega]

theorem exactCount (extra : Nat) (jobs : List Nat) (id : Nat) :
    (ledger extra jobs).refs.count id = (jobs.length+1)*[101,102].count id := by
  by_cases a : 101 = id
  · subst id; simp [ledger,SharedHeap.State.refs,refs,cell,List.count_replicate]
  by_cases b : 102 = id
  · subst id; simp [ledger,SharedHeap.State.refs,refs,cell,List.count_replicate]
  simp [ledger,SharedHeap.State.refs,refs,cell,List.count_replicate,a,b]

theorem aligned (f : Frames r) (good : SharedHeap.Good (ledger extra (workers r))) :
    Payload.Holds policy.view policy.read (ledger extra (workers r)) r :=
  ⟨good,fun id => (exactCount _ _ id).trans (inventory f id).symm⟩

#print axioms visible
#print axioms counted
#print axioms inventory
#print axioms exactCount
#print axioms aligned
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
