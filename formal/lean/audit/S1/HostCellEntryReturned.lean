import HostCellEntryExtend

/-! At a decoded entry a return has no synchronization handoff.
    Its exact final clock suffices even if some closing transitions
    complete without advancing that clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

namespace Transcript

variable {rs : Machine.Tape obs} {i : Nat} {r : Report obs}

variable {value : Raw.Full.Value}

theorem noBoundary (ret : view (HostReserve.enter p a) = some (z,v,value)) :
    enter p a = none := by
  cases hit : enter p a with
  | none => rfl
  | some q =>
    obtain ⟨_,_,_,h⟩ := open_iff.mp hit
    rw [h.issued.2.2] at ret
    contradiction

theorem startTick (ready : Boot p a f c t) : c.ticks = 0 := by
  have init := ready.2.2.1
  simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at init
  obtain ⟨_,_,_,_,rfl⟩ := init
  rfl

theorem returned (ready : Boot p a f c t)
    (ret : view (HostReserve.enter p a) = some (z,v,value)) (m : Nat) :
    if z.ticks ≤ m then enter p (recap a m) = none ∧
      view (HostReserve.enter p (recap a m)) = some (z,v,value)
    else Limited p (recap a m) := by
  have zero := startTick ready
  obtain ⟨depth,fn,init,frame⟩ := ready
  have start (n : Nat) : HostReserve.enter p (recap a n) =
      drive Raw.machine (engine obs a.oracle) p f (recap a n).budget a.fuel c (HostBox.start a f t) := by
    simp only [HostReserve.enter,recap,Nat.ne_of_gt depth,ite_false,fn,init,frame]
    rfl
  rw [show HostReserve.enter p a =
    drive Raw.machine (engine obs a.oracle) p f a.budget a.fuel c (HostBox.start a f t)
    from start a.budget.steps] at ret
  cases run : drive Raw.machine (engine obs a.oracle) p f a.budget a.fuel c (HostBox.start a f t) with
  | rejected => rw [run] at ret; contradiction
  | success out =>
    rw [run] at ret
    simp only [view,Option.some.injEq,Prod.mk.injEq] at ret
    obtain ⟨rfl,rfl,rfl⟩ := ret
    have time := finalTick (u := (recap a m).budget) run (by simp [zero]) rfl (by simp [zero])
    rw [← start m] at time
    change (if out.state.ticks ≤ m then _ else _) at time
    split at time
    · rename_i le
      rw [if_pos le]
      have correct : view (HostReserve.enter p (recap a m)) =
          some (out.state,out.memory,out.value) := by rw [time];rfl
      exact ⟨noBoundary correct,correct⟩
    · rename_i low
      rw [if_neg low]
      obtain ⟨i,j,err⟩ := time
      exact limitOnly err

#print axioms noBoundary
#print axioms returned

end Transcript

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
