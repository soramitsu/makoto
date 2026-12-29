import FrameHeap

/-! Memory effects of shared_loan, value_mut and take_value for kernel
    slots. The holder of a nonunique Arc has to detach before a write.
    This also protects earlier snapshots outside the active frame. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

inductive Loan (r : Roots) (s : File) (i : Nat) (h : Heap) : Slot → Heap → Slot → Prop where
  | number (t n) : Loan r s i h (.val (.number t n)) h (.val (.number t n))
  | flag (b) : Loan r s i h (.val (.flag b)) h (.val (.flag b))
  | shared (a) : Loan r s i h (.shared a) h (.shared a)
  | borrowed (a) : Loan r s i h (.borrowed a) h (.borrowed a)
  | promote (xs) {a} (free : Free r s i a) :
      Loan r s i h (.val (.words xs)) (h.put a (.words xs)) (.shared a)

inductive Modify (r : Roots) (s : File) (i : Nat) (h : Heap) (v : Value) :
    Slot → Heap → Slot → Prop where
  | owned (old) : Modify r s i h v (.val old) h (.val v)
  | clone (a) : Modify r s i h v (.borrowed a) h (.val v)
  | arc (a) {b} (free : Free r s i b) :
      Modify r s i h v (.shared a) (h.put b v) (.shared b)

inductive Take (h : Heap) : Slot → Value → Prop where
  | owned (v) : Take h (.val v) v
  | shared (a) : Take h (.shared a) (h.shared a)
  | borrowed (a) : Take h (.borrowed a) (h.borrowed a)

variable {r : Roots} {h h' : Heap} {s : File} {i j a b : Nat}
    {x y : Slot} {v : Value} {l : Live}

theorem Loan.effect (ok : Loan r s i h x h' y) : Effect r s i h h' := by
  cases ok with
  | promote _ free => exact .write _ free
  | _ => exact .unchanged

theorem Loan.value (ok : Loan r s i h x h' y) :
    ∃ l, x.read h = .live l ∧ y.read h' = .live l.snapshot := by
  cases ok with
  | promote xs free => exact ⟨_,rfl,by simp [Slot.read,Heap.put,Live.snapshot]⟩
  | _ => exact ⟨_,rfl,rfl⟩

theorem snapshot (atSlot : s[i]? = some x) (ok : Loan r s i h x h' y) :
    Keeps r h h' ∧ ∃ z, y.read h' = .live z ∧
      loan (cells h s) i = some (z,cells h' (s.setIfInBounds i y)) := by
  obtain ⟨old,start,finish⟩ := ok.value
  refine ⟨ok.effect.keeps,old.snapshot,finish,?_⟩
  rw [ok.effect.localFile,finish]
  simp [loan,found atSlot start]

theorem Modify.effect (ok : Modify r s i h v x h' y) : Effect r s i h h' := by
  cases ok with
  | arc _ free => exact .write _ free
  | _ => exact .unchanged

theorem Modify.value (ok : Modify r s i h v x h' y) (before : x.read h = .live l) :
    y.read h' = .live (l.modified v) := by
  cases ok <;> simp [Slot.read] at before <;> subst l <;>
    simp [Slot.read,Live.modified,Heap.put]

theorem mutated (atSlot : s[i]? = some x) (before : x.read h = .live l)
    (ok : Modify r s i h v x h' y) :
    Keeps r h h' ∧
    store (cells h s) i (l.modified v) = some (cells h' (s.setIfInBounds i y)) :=
  ⟨ok.effect.keeps,ok.effect.store atSlot (ok.value before)⟩

theorem extracted (atSlot : s[i]? = some x) (ok : Take h x v) :
    ∃ z, z.value = v ∧
      take (cells h s) i = some (z,cells h (s.setIfInBounds i .uninit)) := by
  have source : ∃ l, x.read h = .live l ∧ l.value = v := by
    cases ok <;> exact ⟨_,rfl,rfl⟩
  obtain ⟨old,read,value⟩ := source
  refine ⟨old,value,?_⟩
  rw [take,found atSlot read]
  simp [cells,Slot.read]

theorem detaches (ok : Modify r s i h v (.shared a) h' (.shared b))
    (alias : r.holds a ∨ ∃ j : Nat, j ≠ i ∧ s[j]? = some (Slot.shared a)) : b ≠ a := by
  cases ok with
  | arc _ free =>
    rintro rfl
    rcases alias with held | ⟨j,other,hit⟩
    · exact free.1 held
    exact free.2 j other hit

theorem exclusive (free : Free r s i a) :
    Modify r s i h v (.shared a) (h.put a v) (.shared a) := .arc _ free

run_cmd do
  checkNativeProofAxioms ``snapshot
  checkNativeProofAxioms ``mutated
  checkNativeProofAxioms ``extracted
  checkNativeProofAxioms ``detaches
  checkNativeProofAxioms ``exclusive

end NativeProof.Frames.Storage.Memory
