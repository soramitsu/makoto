import FrameSlotHistory

/-! Read, write and borrow after projecting slot values. The equalities
    include every failed operation and place no restrictions on slot
    ownership. They also apply to uninitialized and ghost slots. -/

namespace NativeProof.Frames.Storage
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem fetchView (s : Locals) (i : Nat) :
    (fetch s i).map Live.value = read (view s) i := by
  simp only [fetch,RuntimeFrame.read,view,Array.getElem?_map]
  cases s[i]? <;> rfl

theorem storeView (s : Locals) (i : Nat) (x : Live) :
    (store s i x).map view = put (view s) i x.value := by
  by_cases fit : i < s.size <;> simp [store,put,view,fit,Cell.value,Cell.executable]

theorem loanView (s : Locals) (i : Nat) :
    (loan s i).map (fun pair => pair.1.value) = read (view s) i := by
  rw [← fetchView]
  cases found : fetch s i <;> simp [loan,found,snapshotValue]

theorem takeView (s : Locals) (i : Nat) :
    (take s i).map (fun pair => pair.1.value) = read (view s) i := by
  rw [← fetchView]
  cases found : fetch s i <;> simp [take,found]

theorem operandView (s : Locals) (o : TOp) :
    (operand s o).map (fun pair => pair.1.value) = o.typed (read (view s)) := by
  cases o with
  | copy i => exact loanView s i
  | _ => rfl

theorem argumentView (s : Locals) (a : TArg) :
    (acquire s a).map (fun pair => pair.1.value) = input (view s) a := by
  cases a with
  | value o => exact operandView s o
  | shared i => exact loanView s i
  | mutable i => exact takeView s i

theorem rvalueView (s : Locals) (e : TExpr) :
    (rvalue s e).map (fun pair => pair.1.value) =
    (RuntimeEval.eval (view s) e).map Subtype.val := by
  cases e with
  | use o =>
    simp only [rvalue,operandView,RuntimeEval.eval]
    have projection (a : Option Value) : (RuntimeEval.returned a).map Subtype.val = a := by
      cases a <;> rfl
    exact (projection _).symm.trans (by cases RuntimeEval.returned (o.typed (read (view s))) <;> rfl)
  | _ => simp [rvalue,Function.comp_def]

theorem writeView (s : Locals) (pl : Place) (o : TOp) :
    (assign s pl o).map view = (o.typed (read (view s))).bind (writeAt (view s) pl) := by
  rcases pl with ⟨dst,idx⟩
  cases idx with
  | none =>
    rw [← operandView]
    cases used : operand s o with
    | none => simp [assign,used]
    | some result =>
      rcases result with ⟨x,t⟩
      simp [assign,used,storeView,(copied used).2,writeAt]
  | some i =>
    cases rhs : o.typed (read (view s)) with
    | none => simp [assign,rhs]
    | some val =>
      cases index : read (view s) i with
      | none => cases val <;> simp [assign,rhs,writeAt,index]
      | some indexVal =>
        cases found : fetch s dst with
        | none =>
          have miss := (fetchView s dst).symm
          rw [found] at miss
          cases val <;> cases indexVal <;> simp [assign,rhs,writeAt,index,found,miss]
        | some root =>
          cases val <;> cases indexVal <;> cases arr : root.value <;>
            simp [assign,rhs,writeAt,index,found,readAt found,arr,guard,Function.comp_def,storeView,modifiedValue]

theorem boundsView (s : Locals) (d i n : Nat) :
    (bounds s d i n).map view = storeBounds (view s) d i n := by
  cases bound : boundsValue i n <;> simp [bounds,bound,storeBounds,storeView]

end NativeProof.Frames.Storage
