import ClosureCalls
import ClosureFrame

/-!
Physical scratch records at the two assertion sites in each call
block. The four unscaled stores use FP, sixteen bytes below the
original SP. They leave both the running totals and the saved
registers untouched, including when the assertion fails.
-/
namespace NiuePay.A64.Deferred.Slots
open NiuePay.Batch ColumnMemory ClosureFrame
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private def byte (m : Memory) (p : Word) (value : Byte) : Memory :=
  fun q => if p.toNat = q.toNat then some value else m q

/-- STUR X0, STURB W1, STUR X21 or X8, STURB WZR, in instruction order. -/
def emit (x : Regs) (m : Memory) (count status expected : Word) : Memory :=
  let fp := offset (sp x) 160
  let saved := write64 m (fp - 64) count
  let actual := byte saved (fp - 56) (status.setWidth 8)
  let reference := write64 actual (fp - 48) expected
  byte reference (fp - 40) 0

def readPair (x : Regs) (m : Memory) (k : Nat) : Option ClosureCalls.ResultPair := do
  return (← read64 m (offset (sp x) k), ← m (offset (sp x) (k+8)))

variable {x : Regs}

private theorem layout (x : Regs) (m : Memory) (count status expected : Word) :
    emit x m count status expected =
      byte (write64
        (byte (write64 m (offset (sp x) 96) count) (offset (sp x) 104) (status.setWidth 8))
        (offset (sp x) 112) expected)
        (offset (sp x) 120) 0 := by
  simp only [emit, offset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem effect (f : Frame x) (m : Memory) (count status expected q : Word) :
    let base := (sp x).toNat
    emit x m count status expected q =
      if base + 120 = q.toNat then some 0
      else if base + 112 ≤ q.toNat ∧ q.toNat < base + 112 + 8 then
        some (lane expected (q.toNat - (base + 112)))
      else if base + 104 = q.toNat then some (status.setWidth 8)
      else if base + 96 ≤ q.toNat ∧ q.toNat < base + 96 + 8 then
        some (lane count (q.toNat - (base + 96)))
      else m q := by
  rw [layout]
  simp only [byte, write64, f.position (k := 96) (by decide), f.position (k := 104) (by decide),
    f.position (k := 112) (by decide), f.position (k := 120) (by decide)]

theorem outside (f : Frame x) (m : Memory) (count status expected q : Word)
    (away : q.toNat < (sp x).toNat + 96 ∨ (sp x).toNat + 128 ≤ q.toNat) :
    emit x m count status expected q = m q := by
  rw [effect f, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private theorem position (f : Frame x) {k i : Nat} (limit : k+i < 176) :
    (offset (offset (sp x) k) i).toNat = (sp x).toNat + k + i := by
  rw [show offset (offset (sp x) k) i = offset (sp x) (k+i) by
        simp [offset, BitVec.add_assoc, BitVec.ofNat_add],
      f.position limit, Nat.add_assoc]

theorem readback (f : Frame x) (m : Memory) (count status expected : Word) :
    let now := emit x m count status expected
    readPair x now 96 = some (ClosureCalls.observe count status) ∧
    readPair x now 112 = some (expected, 0) := by
  let now := emit x m count status expected
  have first : read64 now (offset (sp x) 96) = some count := by
    apply littleEndian
    intro i hi
    unfold now
    rw [effect f, position f (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left]
  have second : read64 now (offset (sp x) 112) = some expected := by
    apply littleEndian
    intro i hi
    unfold now
    rw [effect f, position f (by omega),
      if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have actual : now (offset (sp x) 104) = some (status.setWidth 8) := by
    unfold now
    rw [effect f, f.position (by decide), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have zero : now (offset (sp x) 120) = some 0 := by
    unfold now
    rw [effect f, f.position (by decide), if_pos rfl]
  change readPair x now 96 = _ ∧ readPair x now 112 = _
  change now (offset (sp x) (96+8)) = _ at actual
  change now (offset (sp x) (112+8)) = _ at zero
  simp only [readPair, first, second, actual, zero, Option.bind_eq_bind, Option.bind_some]
  exact ⟨rfl, rfl⟩

#print axioms outside
#print axioms readback
end NiuePay.A64.Deferred.Slots
