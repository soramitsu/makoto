import HostTaskRoundBirth

/-! Inventory at arbitrary running cuts. The parent need not be at
    an offer and any worker can be interrupted between selections. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {act : Mutex.Act} {value : Raw.Full.Value}

structure Roster (r : Mutex.Table) : Prop where
  cursor : 2 ≤ r.tasks.next
  zero : r.tasks.read 0 = none
  parent : ∃ q, r.tasks.read 1 = some (.live 10 q)
  rows : ∀ i, 2 ≤ i → i < r.tasks.next → WorkerRow r i 14
  empty : ∀ i, r.tasks.next ≤ i → r.tasks.read i = none

theorem Inventory.roster (h : Inventory r ds) : Roster r := by
  obtain ⟨_,_,q,live,_⟩ := agrees h.sync
  refine ⟨by rw [h.cursor]; omega,h.zero,⟨q,live⟩,?_,?_⟩
  · intro i low hi
    rw [h.cursor] at hi
    exact (h.rows i low).mpr hi
  · rw [h.cursor]
    exact h.outside

theorem Roster.active (h : Roster r) (live : r.tasks.read i = some (.live tag q)) :
    1 ≤ i ∧ i < r.tasks.next ∧ (i = 1 → tag = 10) ∧ (i ≠ 1 → tag = 14) := by
  have pos : i ≠ 0 := by
    intro zero
    rw [zero,h.zero] at live
    contradiction
  have hi : i < r.tasks.next := by
    by_cases bound : i < r.tasks.next
    · exact bound
    rw [h.empty i (by omega)] at live
    contradiction
  refine ⟨by omega,hi,?_,?_⟩
  · rintro rfl
    obtain ⟨_,main⟩ := h.parent
    rw [live] at main
    cases main
    rfl
  · intro ne
    rcases h.rows i (by omega) hi with ⟨_,found⟩ | ⟨_,found⟩ <;>
      rw [live] at found <;> cases found
    rfl

def Arrived (p : Schema.Program) (r t : Mutex.Table) (q : Mutex.Start) (act : Mutex.Act) : Prop :=
  t.tasks.next = r.tasks.next + 1 ∧ ∃ child k, act = .spawn 14 child k ∧
    Born p q child ∧ t.tasks.read r.tasks.next = some (.live 14 child)

structure Mutation (p : Schema.Program) (r t : Mutex.Table) (i tag : Nat)
    (q : Mutex.Start) (act : Mutex.Act) : Prop where
  active : (∃ w, t.tasks.read i = some (.live tag w)) ∨
    (i ≠ 1 ∧ ∃ value, t.tasks.read i = some (.done tag value))
  kept : ∀ j, j ≠ i → j ≠ r.tasks.next → t.tasks.read j = r.tasks.read j
  next : (t.tasks.next = r.tasks.next ∧ t.tasks.read r.tasks.next = r.tasks.read r.tasks.next) ∨
    Arrived p r t q act

theorem mutation (allowed : BirthAction p q act) (lt : i < r.tasks.next)
    (hit : Tasks.Fire m r i tag act (.running t)) : Mutation p r t i tag q act := by
  have ne := Nat.ne_of_gt lt
  cases hit with
  | join => contradiction
  | @spawnYes childTag child k =>
    obtain ⟨rfl,born⟩ := allowed
    refine ⟨.inl ⟨k (some r.tasks.next),?_⟩,?_,.inr ⟨rfl,child,k,rfl,born,?_⟩⟩
    · simp [Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,Nat.ne_of_lt lt]
    · intro j diff apart
      simp [Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,diff,apart]
    · simp [Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put]
  | @finish value worker =>
    refine ⟨.inr ⟨worker,value,?_⟩,?_,.inl ⟨rfl,?_⟩⟩
    · simp [Tasks.Table.put]
    · intro j diff _
      simp [Tasks.Table.put,diff]
    · simp [Tasks.Table.put,ne]
  | next | host | newCell | intoInner | spawnNo | withLock | atomic =>
    refine ⟨.inl ?_,?_,.inl ⟨rfl,?_⟩⟩
    · simp [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put]
    · intro j diff _
      simp [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put,diff]
    · simp [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put,ne]

theorem Mutation.forward (h : Mutation p r t i tag q act)
    (before : Roster r) (live : r.tasks.read i = some (.live tag q)) : Roster t := by
  obtain ⟨pos,lt,parent,child⟩ := before.active live
  have low := before.cursor
  have order : r.tasks.next ≤ t.tasks.next := by
    rcases h.next with ⟨same,_⟩ | ⟨inc,_⟩ <;> omega
  refine ⟨by omega,(h.kept 0 (by omega) (by omega)).trans before.zero,?_,?_,?_⟩
  · by_cases main : i = 1
    · have id := parent main
      rw [← main,← id]
      exact h.active.resolve_right (fun done => done.1 main)
    rw [h.kept 1 (Ne.symm main) (by omega)]
    exact before.parent
  · intro j bound hi
    by_cases here : j = i
    · subst j
      rw [← child (by omega)]
      exact h.active.imp_right And.right
    by_cases fresh : j = r.tasks.next
    · subst j
      rcases h.next with ⟨same,_⟩ | ⟨_,c,_,_,_,added⟩
      · omega
      exact .inl ⟨c,added⟩
    have old : j < r.tasks.next := by
      rcases h.next with ⟨same,_⟩ | ⟨inc,_⟩ <;> omega
    simpa only [WorkerRow,h.kept j here fresh] using before.rows j bound old
  · intro j hi
    have same : t.tasks.read j = r.tasks.read j := by
      by_cases fresh : j = r.tasks.next
      · subst j
        rcases h.next with ⟨_,kept⟩ | ⟨inc,_⟩
        · exact kept
        omega
      exact h.kept j (by omega) fresh
    exact same.trans (before.empty j (by omega))

theorem Mutation.retains (h : Mutation p r t i tag q act)
    (before : Roster r) (live : r.tasks.read i = some (.live tag q))
    (done : r.tasks.read j = some (.done 14 value)) : t.tasks.read j = some (.done 14 value) := by
  have apart : j ≠ i := by
    rintro rfl
    rw [live] at done
    cases done
  have old : j ≠ r.tasks.next := by
    intro fresh
    rw [fresh,before.empty _ (Nat.le_refl _)] at done
    contradiction
  exact (h.kept j apart old).trans done

#print axioms Inventory.roster
#print axioms Roster.active
#print axioms mutation
#print axioms Mutation.forward
#print axioms Mutation.retains

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
