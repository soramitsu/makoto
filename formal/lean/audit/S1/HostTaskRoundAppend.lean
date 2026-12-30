import HostTaskRoundInventory

/-! A worker may have returned between parent rounds. Retain those
    completed rows too. Only the new worker occupies the old cursor
    and no parent action writes below it except to the parent itself. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

variable {ds : Schedule}

theorem lastStamp (s : Stamp) (ds : Schedule) (yes : Bool) (misses : Nat) :
    ending s (ds ++ [(yes,misses)]) = (ending s ds).next yes misses := by
  induction ds generalizing s with
  | nil => rfl
  | cons pair ds ih => cases pair; exact ih _

theorem lastGrant (ds : Schedule) (yes : Bool) (misses : Nat) :
    2 + grants (ds ++ [(yes,misses)]) = if yes then 2 + grants ds + 1 else 2 + grants ds := by
  cases yes <;> simp [grants,List.filter_append,List.filter,Nat.add_assoc]

theorem Issued.extended (h : Issued m r t (ending ⟨0,0,0⟩ ds) yes misses)
    (prior : Inventory r ds) : Inventory t (ds ++ [(yes,misses)]) := by
  have cursor : t.tasks.next = 2 + grants (ds ++ [(yes,misses)]) := by
    rw [h.cursor,prior.cursor,lastGrant]
  have fresh : 1 < r.tasks.next := by rw [prior.cursor];omega
  have unused := prior.outside r.tasks.next (by simp [prior.cursor])
  have changed := h.cursor
  have beyond : ∀ i, t.tasks.next ≤ i → t.tasks.read i = none := by
    intro i high
    by_cases here : i = r.tasks.next
    · subst i
      obtain ⟨c,live⟩ := h.worker
      cases yes
      · exact live.trans unused
      · simp at changed;omega
    split at changed <;> rw [h.kept i (by omega) here] <;>
      exact prior.outside i (by rw [← prior.cursor]; omega)
  refine ⟨cursor,?_,by rw [← cursor]; exact beyond,?_,by rw [lastStamp]; exact h.next⟩
  · intro i low
    rw [← cursor]
    by_cases inside : i < t.tasks.next
    · refine iff_of_true ?_ inside
      by_cases atNew : i = r.tasks.next
      · subst i
        cases yes
        · simp at changed;omega
        exact .inl h.worker
      have old : i < 2 + grants ds := by
        rw [← prior.cursor]
        split at changed <;> omega
      have was := (prior.rows i low).mpr old
      simpa only [WorkerRow,h.kept i (by omega) atNew] using was
    have none := beyond i (by omega)
    simp [WorkerRow,none,inside]
  · rw [h.kept 0 (by decide) (by omega),prior.zero]


#print axioms lastStamp
#print axioms lastGrant
#print axioms Issued.extended
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
