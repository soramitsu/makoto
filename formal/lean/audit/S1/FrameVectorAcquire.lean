import FrameVectorRun

/-! Success of the imperative binding loop is independent of allocation
    choices and previously saved snapshots. Correspondence of the
    remaining inputs follows after each argument is acquired. -/

namespace NativeProof.Frames.Vector
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {r r' : Roots} {h h' : Heap} {s t : File} {i : Nat}
    {x y : Slot} {o : TOp} {v : Value} {arg : TArg} {pl : Place}

theorem canCopy (ok : Loan r s i h x h' y) (a : Allocator) (r' : Roots) :
    ∃ z, snapshot a r' h s x = some z := by
  cases ok <;> exact ⟨_,rfl⟩

theorem canWrite (ok : Modify r s i h v x h' y) (a : Allocator) (r' : Roots) :
    ∃ z, modify a r' h s v x = some z := by
  cases ok <;> exact ⟨_,rfl⟩

theorem canRead (ok : Operand r h s o h' t y) (a : Allocator) (r' : Roots) :
    ∃ next u z, operand a r' h s o = some (next,u,z) ∧ u.size = t.size := by
  cases ok with
  | copy hit made =>
    obtain ⟨⟨_,_⟩,computed⟩ := canCopy made a r'
    simp [operand,hit,computed]
    exact ⟨_,_,⟨rfl,rfl⟩,by simp⟩
  | number | flag => exact ⟨_,_,_,rfl,rfl⟩

theorem canAssign (ok : Assign r h s pl o h' t) (a : Allocator) (r' : Roots) :
    ∃ out, assign a r' h s pl o = some out := by
  cases ok with
  | @whole d _ _ _ _ _ source dst =>
    obtain ⟨_,u,_,computed,same⟩ := canRead source a r'
    have fit : d < u.size := by rw [same]; exact (Array.getElem?_eq_some_iff.mp dst).choose
    simp [assign,computed,fit]
  | indexed rhs index hit array valid made =>
    obtain ⟨⟨_,_⟩,computed⟩ := canWrite made a r'
    simp [assign,rhs,index,hit,array,valid,guard,computed]

theorem canAcquire (ok : Acquire r h s arg h' t y) (a : Allocator) (r' : Roots) :
    ∃ out, acquire a r' h s arg = some out := by
  cases ok with
  | value src =>
    obtain ⟨_,_,_,done,_⟩ := canRead src a r'
    exact ⟨_,done⟩
  | shared src =>
    obtain ⟨_,_,_,done,_⟩ := canRead src a r'
    exact ⟨_,done⟩
  | mutable hit live => simp [acquire,hit,live]

variable {b : Binding} {args : List TArg} {k : Nat} {result : Storage.Binding}

theorem canBind (ok : Storage.bind (cells b.heap b.slots) k args = some result)
    (a : Allocator) (r : Roots) : ∃ out, bindArgs a r b k args = some out := by
  induction args generalizing b k result r with
  | nil => exact ⟨_,rfl⟩
  | cons arg args ih =>
    simp only [Storage.bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨_,_⟩,first,_,later,_⟩ := ok
    obtain ⟨_,_,_,someOrder,_⟩ := acquireExists first r
    obtain ⟨⟨h',t,y⟩,chosen⟩ := canAcquire someOrder a r
    obtain ⟨_,_,_,same⟩ := acquireSlot (acquired chosen)
    cases Option.some.inj (first.symm.trans same)
    let child : Binding :=
      ⟨h',t,b.args ++ [y],b.writes ++ Cursor.record k arg []⟩
    obtain ⟨out,done⟩ := ih (b := child) later (r.save y)
    exact ⟨out,by rw [bindArgs,chosen]; exact done⟩

theorem length {xs : List Slot} {writes : Cursor.Roots}
    (ok : Bind r h s k args h' t xs writes) : xs.length = args.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => simp [ih]

run_cmd do
  checkNativeProofAxioms ``canAssign
  checkNativeProofAxioms ``canBind

end NativeProof.Frames.Vector
