import FrameHeapReturn

/-! Successful kernel statements over explicit shared addresses. Only
    primitive computations consume the read-only view. Whole copies,
    indexed updates and argument transfers act on the slots themselves. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def values (h : Heap) (s : File) : Slots := s.map (Slot.contents h)

def evaluate (h : Heap) (s : File) : TExpr → Option Value
  | .use _ => none
  | e => (RuntimeEval.eval (values h s) e).map Subtype.val

inductive Execute (p : Program) (h : Heap) (n : Nat) (s : File) (k : List Cursor.Cursor)
    (l : Cursor.Link) (r : Roots) : TStmt → Heap → State → Prop where
  | copy {o d h' t}
      (made : Assign r h s ⟨d,none⟩ o h' t) :
      Execute p h n s k l r (.letv d (.use o)) h' (.active n (⟨t,k,l⟩ :: r.stack))
  | computed {e v d old} (ran : evaluate h s e = some v) (dst : s[d]? = some old) :
      Execute p h n s k l r (.letv d e) h (.active n (⟨s.setIfInBounds d (.val v),k,l⟩ :: r.stack))
  | assign {pl o h' t} (made : Assign r h s pl o h' t) :
      Execute p h n s k l r (.assign pl o) h' (.active n (⟨t,k,l⟩ :: r.stack))
  | bounds {o pl i size v d old}
      (index : Cursor.index (values h s) o = some i)
      (length : Cursor.length (values h s) pl = some size)
      (valid : boundsValue i size = some v) (dst : s[d]? = some old) :
      Execute p h n s k l r (.bounds d o pl) h
        (.active n (⟨s.setIfInBounds d (.val v),k,l⟩ :: r.stack))
  | branch {o yes no b} (tested : Cursor.flag (values h s) o = some b) :
      Execute p h n s k l r (.branch o yes no) h
        (.active n (⟨s,.block (if b then yes else no) 0 :: k,l⟩ :: r.stack))
  | loop {head o body} :
      Execute p h n s k l r (.loop head o body) h
        (.active n (⟨s,.loop head o body .top :: k,l⟩ :: r.stack))
  | call {d id args h' t xs writes f}
      (target : p id = some f) (arity : args.length = f.signature.params.length)
      (made : Bind r h s 0 args h' t xs writes) (size : xs.length ≤ f.locals.length)
      (space : r.stack.length + 1 < maxDepth) :
      Execute p h n s k l r (.call d id args) h'
        (.active n (enter f xs (some ⟨d,writes⟩) :: ⟨t,k,l⟩ :: r.stack))
  | ret {o : TOp} {v out} (returned : o.typed (peek h s) = some v)
      (restored : finish h n s l r.stack v = some out) :
      Execute p h n s k l r (.ret o) h out

variable {h h' : Heap} {r : Roots} {s : File} {v : Value} {e : TExpr}
    {p : Program} {k : List Cursor.Cursor} {l : Cursor.Link} {n : Nat}
    {a : TStmt} {out : State}

theorem valuesRead (h : Heap) (s : File) : view (cells h s) = values h s := by
  simp [values,view,cells,Function.comp_def,slotValue]

theorem evaluated (ok : evaluate h s e = some v) :
    rvalue (cells h s) e = some (⟨.val,v⟩,cells h s) := by
  cases e with
  | use => cases ok
  | _ =>
    simp only [evaluate] at ok
    rw [← valuesRead,Option.map_eq_some_iff] at ok
    obtain ⟨_,hit,rfl⟩ := ok
    simp [rvalue,hit]

theorem dispatch (ok : Execute p h n s k l r a h' out) :
    Storage.statement p n (cells h s) k l (r.stack.map (Frame.read h)) a = some (out.read h') := by
  cases ok with
  | copy made =>
    have result := statement (p := p) (n := n) (k := k) (l := l) made
    simpa only [Storage.statement,Storage.assign,rvalue,bind_assoc,State.read,List.map_cons,Frame.read]
      using result
  | @computed e v d old ran dst =>
    have saved := replaced (h := h) (y := .val v) dst (by rfl)
    simp [Storage.statement,evaluated ran,saved,State.read,Frame.read]
  | assign made => exact statement made
  | @bounds o pl i size v d old index len valid dst =>
    have saved := replaced (h := h) (y := .val v) dst (by rfl)
    simp [Storage.statement,Storage.bounds,valuesRead,index,len,valid,saved,State.read,Frame.read]
  | branch tested => simp [Storage.statement,valuesRead,tested,State.read,Frame.read]
  | loop => rfl
  | call target arity made size space => exact call target arity made size space
  | ret returned restored =>
    rw [ret]
    simp [returned,restored]

run_cmd do
  checkNativeProofAxioms ``valuesRead
  checkNativeProofAxioms ``dispatch

end NativeProof.Frames.Storage.Memory
