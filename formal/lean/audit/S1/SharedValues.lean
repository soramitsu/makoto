import Sync
import SharedCells

/-! The shared payload uses the address-free value model. Cell tags are
    checked by the registry, and are erased in the local value. -/
namespace Makoto.S1.SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000

def raw (h : Handle) : Value :=
  match h.kind with
  | .mutex => .mutex h.id
  | .atomic => .atomic h.id

def wrapped (h : Handle) := Value.shared (raw h)

variable {s t : Frame} {i j : Nat} {h : Handle} {v : Value}

theorem copyRefused (has : s i = some (wrapped h)) :
    operand s (.copy i) = none := by
  rw [operand,readSlot,has]
  rfl

theorem moved (has : s i = some (wrapped h)) :
    operand s (.move i) = some (wrapped h,setSlot s i none) := by
  rw [operand,readSlot,has]
  cases h with
  | mk id kind tag => cases kind <;> rfl

theorem dropped (has : s i = some (wrapped h)) :
    dropPlace s ⟨i,[]⟩ = some (setSlot s i none) := by
  unfold dropPlace readView view
  rw [has]
  cases h with
  | mk id kind tag => cases kind <;> rfl

theorem syncSlots {c : Sync.Call} {dst : Option Nat} (domain : (Sync.operation c dst).domain s)
    (post : (Sync.operation c dst).post s t) (has : s i = some (.shared v)) :
    t i = some (.shared v) := by
  obtain ⟨_,inputs,vacant⟩ := domain
  obtain ⟨out,_,rfl⟩ := post
  have other : dst ≠ some i := by
    intro eq
    specialize vacant i eq
    simp [has,Value.allowed,show (Access.copy != Access.copy) = false from rfl] at vacant
  have retained : Sync.consumed c ≠ some i := by
    cases c <;> simp only [Sync.consumed,ne_eq,reduceCtorEq,not_false_eq_true]
    intro eq
    cases eq
    have task := inputs.1
    rw [has] at task
    cases task
  exact (Sync.frame s c dst out i other retained).trans has

def duplicate (o : Heap.Oracle) (n src dst : Nat) (s : Frame) : Option (Nat × Frame) := do
  guard (src ≠ dst)
  let some (.shared x) := readSlot s src | none
  guard ((s dst).isNone)
  let some (.cloned y,k) := Heap.run o n (.sharedClone x) | none
  return (k,setSlot s dst (some (.shared y)))

theorem copied (o : Heap.Oracle) (n : Nat) (has : s i = some (wrapped h))
    (free : s j = none) :
    duplicate o n i j s = some (n,setSlot s j (some (wrapped h))) ∧
      setSlot s j (some (wrapped h)) i = some (wrapped h) := by
  have ne : i ≠ j := by rintro rfl; rw [has] at free; contradiction
  refine ⟨?_,(slot_frame _ _ ne).trans has⟩
  cases h with
  | mk id kind tag =>
    cases kind <;> simp [duplicate,readSlot,has,free,ne,guard,wrapped,raw,Value.allowed,Heap.run] <;> rfl

#print axioms syncSlots
#print axioms moved
#print axioms copied
#print axioms dropped
end Makoto.S1.SharedCells
