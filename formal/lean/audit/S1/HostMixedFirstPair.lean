import HostMixedCapacityResumed

/-! Characterize every possible first turn after the grant. The
    parent and child are both live. Progress requires an enabled
    turn and safety covers every enabled turn in either order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

namespace FirstPair
variable {obs : Machine.Obs} {m : Driver obs} {r : Pool obs}
    {v q w c : Node obs} {j : Nat} {z : PoolState obs}

structure Live (r : Pool obs) (j : Nat) (v c : Node obs) : Prop where
  parent : r.tasks.read 1 = some (.live 10 v)
  worker : r.tasks.read j = some (.live 14 c)
  only : ∀ i, i ≠ 1 → i ≠ j → r.tasks.read i = none

theorem issued (one : Only r v) (fresh : r.tasks.next ≠ 1)
    (child : Node obs) (k : Option Nat → Node obs) :
    Live (Tasks.Selection.fork r 1 10 14 child k true) r.tasks.next
      (k (some r.tasks.next)) child := by
  let v' := k (some r.tasks.next)
  have left := one.resume v'
  have eq : (r.resume 1 10 v').tasks.next = r.tasks.next := rfl
  refine ⟨?_,?_,?_⟩
  · change ((r.resume 1 10 v').tasks.push _).read 1 = _
    rw [Tasks.Table.push,eq,Tasks.Table.put]
    simp only [Ne.symm fresh,if_false]
    exact left.1
  · change ((r.resume 1 10 v').tasks.push _).read r.tasks.next = _
    simp [Tasks.Table.push,Tasks.Table.put,eq]
  · intro i first second
    change ((r.resume 1 10 v').tasks.push _).read i = _
    simp [Tasks.Table.push,Tasks.Table.put,eq,second,left.2 i first]

theorem schedule (both : Live r j v c) :
    Tasks.Step m (.running r) z ↔
      Tasks.Fire m r 1 10 (m.dispatch v) z ∨ Tasks.Fire m r j 14 (m.dispatch c) z := by
  constructor
  · intro step
    cases step with
    | @schedule _ i tag a _ slot ran =>
      by_cases first : i = 1
      · subst i
        rw [both.parent] at slot
        cases slot
        exact .inl ran
      by_cases second : i = j
      · subst i
        rw [both.worker] at slot
        cases slot
        exact .inr ran
      rw [both.only i first second] at slot
      contradiction
  exact fun h => h.elim (Tasks.Step.schedule both.parent) (Tasks.Step.schedule both.worker)

theorem moves (both : Live r j v c)
    (parent : m.dispatch v = .next q) (worker : m.dispatch c = .next w) :
    Safe m (.running r) ↔ Safe m (.running (r.resume 1 10 q)) ∧
      Safe m (.running (r.resume j 14 w)) := by
  have steps : ∀ y, Tasks.Step m (.running r) y ↔ y = .running (r.resume 1 10 q) ∨
      y = .running (r.resume j 14 w) := by
    intro y
    rw [schedule both,parent,worker]
    constructor
    · rintro (h|h)
      · cases h;exact .inl rfl
      · cases h;exact .inr rfl
    rintro (rfl|rfl)
    · exact .inl .next
    · exact .inr .next
  have first := (steps _).mpr (.inl rfl)
  have second := (steps _).mpr (.inr rfl)
  constructor
  · intro safe
    exact ⟨later (.step .refl first) safe,later (.step .refl second) safe⟩
  rintro ⟨left,right⟩ y path
  rcases front path with rfl | ⟨x,step,tail⟩
  · exact ⟨by simp, fun _ _ => ⟨_,first⟩⟩
  rcases (steps _).mp step with rfl | rfl
  · exact left y tail
  exact right y tail

#print axioms issued
#print axioms schedule
#print axioms moves
end FirstPair
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
