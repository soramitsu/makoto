import FrameHeapOps

/-! Match successful whole and indexed assignments in the interpreter's
    kernel fragment. An indexed write reads both operand and index
    before obtaining mutable access. A whole assignment may promote its
    source slot and write back to that very slot. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def Slot.contents (h : Heap) : Slot → Option Value
  | .val v => some v
  | .shared a => some (h.shared a)
  | .borrowed a => some (h.borrowed a)
  | _ => none

def peek (h : Heap) (s : File) (i : Nat) : Option Value :=
  s[i]?.bind (Slot.contents h)

inductive Operand (r : Roots) (h : Heap) (s : File) :
    TOp → Heap → File → Slot → Prop where
  | copy {i x y h'} (atSlot : s[i]? = some x) (copied : Loan r s i h x h' y) :
      Operand r h s (.copy i) h' (s.setIfInBounds i y) y
  | number (ty n) : Operand r h s (.number ty n) h s (.val (.number ty n))
  | flag (b) : Operand r h s (.bool b) h s (.val (.flag b))

inductive Assign (r : Roots) (h : Heap) (s : File) :
    Place → TOp → Heap → File → Prop where
  | whole {d o h' t y previous}
      (source : Operand r h s o h' t y) (dst : t[d]? = some previous) :
      Assign r h s ⟨d,none⟩ o h' (t.setIfInBounds d y)
  | indexed {d j} {o : TOp} {h' ty tag n i xs x y}
      (rhs : o.typed (peek h s) = some (.number ty n))
      (index : peek h s j = some (.number tag i))
      (atSlot : s[d]? = some x) (array : x.contents h = some (.words xs))
      (valid : i < xs.length)
      (write : Modify r s d h (.words (xs.set i n)) x h' y) :
      Assign r h s ⟨d,some j⟩ o h' (s.setIfInBounds d y)

variable {h h' : Heap} {r : Roots} {s t : File} {x y : Slot} {v : Value}
    {o : TOp} {pl : Place} {p : Program} {k : List Cursor.Cursor} {l : Cursor.Link}
    {n : Nat} {stmts : List TStmt}

theorem slotValue (h : Heap) (x : Slot) :
    (x.read h).value = x.contents h := by cases x <;> rfl

theorem contents (seen : x.contents h = some v) :
    ∃ l, x.read h = .live l ∧ l.value = v := by
  rw [← slotValue] at seen
  cases x <;> simp [Slot.read,Cell.value,Cell.executable] at seen ⊢
  all_goals exact seen

theorem reads (h : Heap) (s : File) :
    read (view (cells h s)) = peek h s := by
  funext i
  simp [RuntimeFrame.read,view,cells,peek,Function.comp_def,slotValue]
  cases s[i]? <;> rfl

theorem operandSlot (ok : Operand r h s o h' t y) :
    Keeps r h h' ∧ ∃ z, y.read h' = .live z ∧
      operand (cells h s) o = some (z,cells h' t) := by
  cases ok with
  | copy hit copied => exact snapshot hit copied
  | number | flag => exact ⟨Keeps.same,_,rfl,rfl⟩

theorem assignment (ok : Assign r h s pl o h' t) :
    Keeps r h h' ∧ assign (cells h s) pl o = some (cells h' t) := by
  cases ok with
  | whole source dst =>
    obtain ⟨safe,_,live,ran⟩ := operandSlot source
    exact ⟨safe,by simp [assign,ran,replaced dst live]⟩
  | indexed rhs index hit array valid write =>
    obtain ⟨_,live,arr⟩ := contents array
    obtain ⟨safe,written⟩ := mutated hit live write
    exact ⟨safe,by simp [assign,reads,rhs,index,found hit live,arr,guard,valid,written]⟩

/-- All suspended locals, their control stacks and return links
    survive the mutation. The tick count is supplied by the caller. -/
theorem statement (ok : Assign r h s pl o h' t) :
    Storage.statement p n (cells h s) k l (r.stack.map (Frame.read h)) (.assign pl o) =
      some (.active n (⟨cells h' t,k,l⟩ :: r.stack.map (Frame.read h'))) := by
  obtain ⟨kept,ran⟩ := assignment ok
  simp [Storage.statement,ran,kept.stack]

theorem step {pc m : Nat} (ok : Assign r h s pl o h' t)
    (atPC : stmts[pc]? = some (TStmt.assign pl o))
    (charged : RuntimeEntry.step n maxSteps = some m) :
    Storage.next p (.active n (⟨cells h s,.block stmts pc :: k,l⟩ ::
      r.stack.map (Frame.read h))) =
      some (.active m (⟨cells h' t,.block stmts (pc+1) :: k,l⟩ ::
        r.stack.map (Frame.read h'))) := by
  have fit : pc < stmts.length := (List.getElem?_eq_some_iff.mp atPC).choose
  simp [Storage.next,Nat.ne_of_lt fit,atPC,charged,statement ok]

run_cmd do
  checkNativeProofAxioms ``reads
  checkNativeProofAxioms ``assignment
  checkNativeProofAxioms ``statement
  checkNativeProofAxioms ``step

end NativeProof.Frames.Storage.Memory
