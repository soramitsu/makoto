import HostCellRunLanes

/-! After the second reply, both workers can run in any order.
    Each has three turns. The shared counter is the number that
    have already performed their atomic operation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Raw.Full Choices
set_option autoImplicit false
set_option maxHeartbeats 5000000

structure PairRun (m : Mutex.Machine) (base r : Table) (yes : Bool) (j k : Nat) : Prop where
  wraps : m.wrap 3 = AtomicWords.add
  parent : ∃ parent, r.tasks.read 1 = some (.live 10 parent) ∧ m.dispatch parent = .fault .limit
  left : Lane m true (r.tasks.read 2) j
  right : Lane m yes (r.tasks.read 3) k
  count : Count r (mark j + mark k)
  rest : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 3 → r.tasks.read i = none
  size : r.tasks.next = base.tasks.next
  registry : ∀ i, i ≠ 2 → r.cells.read i = base.cells.read i
  cursor : r.cells.next = base.cells.next

variable {m : Mutex.Machine} {base r u : Table} {j k i : Nat} {yes : Bool} {out : Choices.State}

theorem PairRun.move (h : PairRun m base r yes j k) (go : Chosen m r i out) :
    (i = 1 ∧ out = .fault .limit) ∨
    (i = 2 ∧ ∃ u, out = .running u ∧ PairRun m base u yes (j+1) k) ∨
    (i = 3 ∧ ∃ u, out = .running u ∧ PairRun m base u yes j (k+1)) := by
  obtain ⟨q,read,endAt⟩ := h.parent
  have range : 0 ≤ mark j + mark k ∧ mark j + mark k ≤ 2 := by
    unfold mark
    split <;> split <;> decide
  by_cases first : i = 1
  · subst i
    obtain ⟨_,_,hit,fire⟩ := go
    rw [read] at hit
    cases hit
    rw [endAt] at fire
    cases fire
    exact .inl ⟨rfl,rfl⟩
  by_cases second : i = 2
  · subst i
    obtain ⟨u,eq,after⟩ := h.left.move h.wraps (by decide) h.count range.1 range.2 go
    refine .inr (.inl ⟨rfl,u,eq,h.wraps,⟨q,(after.other 1 (by decide)).trans read,endAt⟩,
      after.next,?_,?_,?_,after.size.trans h.size,?_,after.cursor.trans h.cursor⟩)
    · rw [after.other 3 (by decide)]; exact h.right
    · rw [show mark (j+1) + mark k = mark j + mark k + mark (j+1) - mark j by omega]
      exact after.effect
    · exact fun l one two three => (after.other l two).trans (h.rest l one two three)
    · exact fun l ne => (after.cells l ne).trans (h.registry l ne)
  by_cases third : i = 3
  · subst i
    obtain ⟨u,eq,after⟩ := h.right.move h.wraps (by decide) h.count range.1 range.2 go
    refine .inr (.inr ⟨rfl,u,eq,h.wraps,⟨q,(after.other 1 (by decide)).trans read,endAt⟩,
      ?_,after.next,?_,?_,after.size.trans h.size,?_,after.cursor.trans h.cursor⟩)
    · rw [after.other 2 (by decide)]; exact h.left
    · rw [show mark j + mark (k+1) = mark j + mark k + mark (k+1) - mark k by omega]
      exact after.effect
    · exact fun l one two three => (after.other l three).trans (h.rest l one two three)
    · exact fun l ne => (after.cells l ne).trans (h.registry l ne)
  obtain ⟨_,_,hit,_⟩ := go
  rw [h.rest _ first second third] at hit
  contradiction

theorem PairRun.progress (h : PairRun m base r yes j k) : Chosen m r 1 (.fault .limit) := by
  obtain ⟨q,read,done⟩ := h.parent
  exact ⟨_,_,read,by rw [done]; exact .fault⟩

def Remains (m : Mutex.Machine) (base : Table) (yes : Bool) : Choices.State → Prop
  | .running u => ∃ j k, PairRun m base u yes j k
  | .fault f => f = .limit
  | _ => False

theorem PairRun.reachable (h : PairRun m base r yes j k)
    (reach : Tasks.Reachable m (.running r) out) : Remains m base yes out := by
  induction reach with
  | refl => exact ⟨_,_,h⟩
  | step _ step ih =>
    cases step with
    | @schedule pool i tag q t read fire =>
      obtain ⟨l,n,now⟩ := (show ∃ l n, PairRun m base pool yes l n from ih)
      rcases now.move (i := i) ⟨_,_,read,fire⟩ with
        ⟨_,rfl⟩|⟨_,_,rfl,next⟩|⟨_,_,rfl,next⟩
      · rfl
      · exact ⟨_,_,next⟩
      · exact ⟨_,_,next⟩

theorem PairRun.terminal (h : PairRun m base r yes j k)
    (reach : Tasks.Reachable m (.running r) out) (last : Decision.Stopped m out) :
    out = .fault .limit := by
  have after := h.reachable reach
  cases out with
  | fault f => exact congrArg Tasks.State.fault after
  | exit => contradiction
  | running a =>
    obtain ⟨_,_,now⟩ := (show ∃ l n, PairRun m base a yes l n from after)
    obtain ⟨_,_,live,fire⟩ := now.progress
    exact False.elim (last _ (.schedule live fire))

#print axioms PairRun.move
#print axioms PairRun.progress
#print axioms PairRun.reachable
#print axioms PairRun.terminal
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
