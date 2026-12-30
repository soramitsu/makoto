import HostGrantedFamilySlots
import HostTaskRoundRoster

/-! The local condition observes actual frames. Identify slot 1
    independently of the number or order of detached workers.
    Worker indices are collected in reverse issue order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

abbrev Slot := Option (Tasks.Thread Mutex.Start Raw.Full.Value)

def awake : Slot → Bool
  | some (.live ..) => true
  | _ => false

def worker (r : Mutex.Table) (i : Nat) :=
  decide (i ≠ 1) && awake (r.tasks.read i)

def workers (r : Mutex.Table) :=
  ((List.range r.tasks.next).filter (worker r)).reverse

def holds (r : Mutex.Table) :=
  (List.range r.tasks.next).all fun i => match r.tasks.read i with
    | some (.live _ w) => policy.view.stack w == [101,102]
    | _ => true

structure Frames (r : Mutex.Table) : Prop where
  rows : Rounds.Roster r
  cursor : Denial.cursor r = 2
  clear : waiting r = false
  owners : holds r = true

theorem unique (r : Mutex.Table) : (workers r).Nodup := by
  exact (List.reverse_perm _).nodup_iff.mpr (List.nodup_range.filter _)

theorem active : i ∈ workers r ↔ i < r.tasks.next ∧ worker r i = true := by
  simp [workers]

theorem listed (h : Frames r) : Issued (workers r) := by
  intro i mem
  have yes := (active.mp mem).2
  cases i with
  | zero => simp [worker,h.rows.zero,awake] at yes
  | succ i =>
    have ne := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1
    omega

theorem waitingAt (h : Frames r) (member : i ∈ workers r) :
    ∃ w, r.tasks.read i = some (.live 14 w) := by
  have low := listed h i member
  obtain ⟨high,ok⟩ := active.mp member
  rcases h.rows.rows i low high with found | ⟨_,gone⟩
  · exact found
  simp [worker,gone,awake] at ok

theorem empty (h : Frames r) (size : r.tasks.next = 2) : workers r = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i member
  have low := listed h i member
  have high := (active.mp member).1
  omega

theorem same (eq : r.tasks.next = t.tasks.next)
    (kept : ∀ i < r.tasks.next, awake (r.tasks.read i) = awake (t.tasks.read i)) :
    workers t = workers r := by
  simp only [workers,← eq]
  apply congrArg List.reverse
  apply List.filter_congr
  exact fun i mem => by rw [worker,worker,kept i (List.mem_range.mp mem)]

theorem push (h : Frames r) (new : t.tasks.next = r.tasks.next+1)
    (born : awake (t.tasks.read r.tasks.next) = true)
    (kept : ∀ i < r.tasks.next, awake (r.tasks.read i) = awake (t.tasks.read i)) :
    workers t = r.tasks.next :: workers r := by
  have eq : (List.range r.tasks.next).filter (worker t) =
      (List.range r.tasks.next).filter (worker r) := by
    apply List.filter_congr
    exact fun i mem => by rw [worker,worker,kept i (List.mem_range.mp mem)]
  have low := h.rows.cursor
  have yes : worker t r.tasks.next = true := by simp [worker,born,show r.tasks.next ≠ 1 by omega]
  simp [workers,new,List.range_succ,List.filter_append,eq,yes]

theorem pop (eq : r.tasks.next = t.tasks.next)
    (gone : awake (t.tasks.read i) = false)
    (kept : ∀ j, j ≠ i → awake (r.tasks.read j) = awake (t.tasks.read j)) :
    workers t = (workers r).erase i := by
  rw [List.Nodup.erase_eq_filter (unique r)]
  simp only [workers,← eq,List.filter_reverse,List.filter_filter]
  apply congrArg List.reverse
  apply List.filter_congr
  intro j _
  by_cases hit : j = i
  · subst j; simp [worker,gone]
  simp [worker,kept j hit,hit]

#print axioms unique
#print axioms active
#print axioms listed
#print axioms waitingAt
#print axioms empty
#print axioms same
#print axioms push
#print axioms pop
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
