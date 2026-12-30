import HostMixedFirstReplies

/-! When each of the two jobs makes a local step, either order
    reaches the same complete table. Preserve the duties for schedules
    which run the same job again before the other gets a turn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

namespace FirstPair
variable {obs : Machine.Obs} {m : Driver obs} {r : Pool obs}
    {v q w c : Node obs} {j : Nat} {z : PoolState obs}

theorem separate (both : Live r j v c) : j ≠ 1 := by
  rintro rfl
  have clash := both.parent.symm.trans both.worker
  cases clash

theorem commute (distinct : j ≠ 1) (q w : Node obs) :
    (r.resume 1 10 q).resume j 14 w = (r.resume j 14 w).resume 1 10 q := by
  have reads : ∀ i, ((r.resume 1 10 q).resume j 14 w).tasks.read i =
      ((r.resume j 14 w).resume 1 10 q).tasks.read i := by
    intro i
    by_cases first : i = 1
    · subst i
      simp [Tasks.Pool.resume,Tasks.Table.put,Ne.symm distinct]
    simp [Tasks.Pool.resume,Tasks.Table.put,first]
  have same := funext reads
  simp only [Tasks.Pool.resume,Tasks.Table.put] at same ⊢
  rw [same]

theorem together (both : Live r j v c)
    (parent : m.dispatch v = .next q) (worker : m.dispatch c = .next w) :
    let s := (r.resume 1 10 q).resume j 14 w
    Tasks.Step m (.running (r.resume 1 10 q)) (.running s) ∧
    Tasks.Step m (.running (r.resume j 14 w)) (.running s) ∧ Live s j q w ∧
    s.cells = r.cells ∧ s.tasks.next = r.tasks.next := by
  have diff := separate both
  have childSlot : (r.resume 1 10 q).tasks.read j = some (.live 14 c) := by
    simp [Tasks.Pool.resume,Tasks.Table.put,diff,both.worker]
  have parentSlot : (r.resume j 14 w).tasks.read 1 = some (.live 10 v) := by
    simp [Tasks.Pool.resume,Tasks.Table.put,Ne.symm diff,both.parent]
  refine ⟨Tasks.Step.schedule childSlot (by rw [worker];exact .next),?_,?_,rfl,rfl⟩
  · rw [commute diff]
    exact Tasks.Step.schedule parentSlot (by rw [parent];exact .next)
  refine ⟨by simp [Tasks.Pool.resume,Tasks.Table.put,Ne.symm diff],
    by simp [Tasks.Pool.resume,Tasks.Table.put],?_⟩
  intro i first second
  simp [Tasks.Pool.resume,Tasks.Table.put,first,second,both.only i first second]

#print axioms separate
#print axioms commute
#print axioms together
end FirstPair
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
