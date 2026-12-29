import HostHeapRecurModel

/-! The zero case returns a literal. Every enclosing call copies
    the returned value from its own destination. Popping a caller
    prepends the child's retired list to that caller's inventory. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)

variable {p : Schema.Program} {f : Func} {h : Header} {s : Scope} {r : Pool}
  {i id t : Nat} {ids : List Nat} {grant : Bool} {obs : Obs} {x : Machine.Choice obs}

variable {u : Pool}

def retOp (i : Nat) := if i = 0 then zero else leave

theorem readResult (ok : Layout p f h) :
    Calls.perform p (completed s h r i).calls (retOp i) =
      Calls.answer p (completed s h r i).calls (completed s h r i).calls.live.store (num 0) := by
  have fid : (completed s h r i).calls.live.fid = h.fid := by cases i <;> rfl
  cases i with
  | zero =>
    have read : readOperand (completed s h r 0).calls.live.store (.Const (.Int "0" .Usize)) =
        some (num 0,(completed s h r 0).calls.live.store) := by cbv
    simp only [retOp,ite_true,zero,Calls.perform,fid,ok.index,must,bind,Except.bind,read]
    rfl
  | succ i =>
    have read : readOperand (completed s h r (i+1)).calls.live.store (.Copy 4) =
        some (num 0,(completed s h r (i+1)).calls.live.store) := readNum rfl
    simp only [retOp,Nat.succ_ne_zero,ite_false,leave,Calls.perform,fid,ok.index,
      must,bind,Except.bind,read]
    rfl

theorem unseen :
    Calls.seen [] 0 (completed s h u i).calls.live.store.locals = [] := by
  cases i <;> simp [Calls.seen,completed,tested,Scope.state,num,number,bit,Full.empty,
    Full.Value.owners,Full.Kind.owns]

theorem restoredStore :
    Calls.resume (computed s h r i).calls.live (some 4) [] (num 0) =
      some (completed s h r (i+1)).calls.live.store := by
  have put : Full.assign (computed s h r i).calls.live.store ⟨4,[]⟩ (num 0) =
      some (completed s h r (i+1)).calls.live.store :=
    writeSlot (prior := Full.empty) rfl (by simp [Full.empty,Full.Value.owners,Full.Kind.owns])
      (numberLive _)
  simp only [Calls.resume,Calls.restore,Calls.result,Option.bind_eq_bind,Option.bind_some]
  exact put

theorem popped (ok : Layout p f h) (space : 0 < s.room) :
    let child := completed (s.push h r i) h u i
    Calls.answer p child.calls child.calls.live.store (num 0) =
      .ok {data := (completed s h (restored r u) (i+1)).calls} := by
  intro child
  have saved : child.calls.saved = (computed s h r i).calls.live :: s.saved :=
    by unfold child; cases i <;> rfl
  have fid : child.calls.live.fid = h.fid := by unfold child; cases i <;> rfl
  have views : child.calls.live.views = [] := by unfold child; cases i <;> rfl
  have loans : child.calls.live.back = [] := by unfold child; cases i <;> rfl
  have dest : child.calls.live.dst = some 4 := by unfold child; cases i <;> rfl
  have empty : Calls.seen [] 0 child.calls.live.store.locals = [] := unseen
  have fitsZero : fits p false 64 f.ret (num 0) = true := by rw [ok.ret]; rfl
  simp only [Calls.answer,saved,fid,ok.index,loans,views,Calls.collect,empty,
    numberLive,fitsZero,dest,restoredStore,must,bind,Except.bind]
  have up : s.room-1+1 = s.room := by omega
  unfold child
  cases i <;> simp only [completed,tested,Scope.state,Scope.push,up] <;> rfl

theorem returned (ok : Layout p f h) (space : 0 < s.room) :
    site p (completed (s.push h r i) h u i) (retOp i) grant x =
      .ok {data := completed s h (restored r u) (i+1)} := by
  apply Count.plain
  · cases i <;> rfl
  · cases i <;> rfl
  · cases i <;> rfl
  · rw [readResult ok]
    exact popped ok space
  · cases i <;> rfl

#print axioms readResult
#print axioms unseen
#print axioms restoredStore
#print axioms popped
#print axioms returned

end Makoto.S1.HostReserve.VC.Recur
