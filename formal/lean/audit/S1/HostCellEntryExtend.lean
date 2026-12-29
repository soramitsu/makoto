import HostCellEntryPaid

/-! Extending the program clock preserves a recorded execution, even
    at zero fuel or with different unconsumed host choices at replay.
    The recorder checks time before every recorded instruction. -/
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

theorem larger (ok : scan p f b o n c s = some r) (le : b.steps ≤ u.steps)
    (depth : u.depth = b.depth) : scan p f u o n c s = some r := by
  induction n generalizing c s r with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at ok ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
    obtain ⟨_,⟨plain,time⟩,rest⟩ := ok
    have room := Nat.lt_of_lt_of_le time le
    refine ⟨(),⟨plain,room⟩,?_⟩
    split at rest <;> try contradiction
    · rename_i fail
      have same (j : Constructor.Site) :
          caller p u (⟨c,s,fun _ => none⟩ : Node obs) j =
          caller p b (⟨c,s,fun _ => none⟩ : Node obs) j := by
        simp only [caller,room,time,depth]
      simpa only [make,same] using rest
    · rename_i d effect
      simp only [Option.bind_eq_some_iff,Calls.guarded] at rest ⊢
      obtain ⟨_,shape,res⟩ := rest
      refine ⟨(),shape,?_⟩
      rw [sameEvent time room depth]
      split at res <;> try contradiction
      · rename_i v status value
        exact res
      · rename_i status value
        simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at res ⊢
        obtain ⟨next,h,rfl⟩ := res
        exact ⟨next,ih h,rfl⟩

theorem longer (ok : capture p a = some r) (le : a.budget.steps ≤ m) :
    capture p (recap a m) = some r := by
  simp only [capture,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq] at ok ⊢
  obtain ⟨_,depth,f,slot,c,init,t,frame,h⟩ := ok
  exact ⟨(),depth,f,slot,c,init,t,frame,larger h le rfl⟩

#print axioms larger
#print axioms longer

end Transcript

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
