import InnerMasks
import InnerPaths

namespace NiuePay.InnerMasks
open ExecutionReplies ExecutionWrites InnerPaths
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def noLength := Fault.error "Undefined" "" "src/v8_base.sail:30899.8-30899.32"
def wrongWidth := Fault.failed "src/v8_base.sail:30901.26-30901.27"
def allOnes := Fault.error "Undefined" "" "src/v8_base.sail:30905.8-30905.32"

abbrev Value := Except Fault (Nat × Nat)

def project : Value → Masks
  | .error (.error ..) => .undefined
  | .error (.failed _) => .assertion
  | .ok (a,b) => .pair a b

def signedSlice (s r size : Nat) : Nat := (((s : Int) - r) % (size : Int)).toNat

theorem difference (s r size : Nat) (small : r < size) :
    signedSlice s r size = (s+size-r) % size := by
  have eq : (s : Int) - r = ((s+size-r : Nat) : Int) - size := by omega
  unfold signedSlice
  rw [eq,Int.sub_emod_right]
  rw [← Int.natCast_emod,Int.toNat_natCast]

/-- Mathematical projection using signed subtraction and the low slice. -/
def sail (n s r : Nat) (immediate : Bool) (width : Nat) : Value :=
  let k := Nat.log2 (64*n+63-s)
  let size := 2^k
  if k < 1 then .error noLength
  else if width < size then .error wrongWidth
  else
    let count := s % size
    if immediate && count == size-1 then .error allOnes
    else
      let rotation := r % size
      let d := signedSlice count rotation size
      let raw := 2^(count+1)-1
      let mask := 2^size-1
      let rotated := ((raw >>> rotation) ||| (raw <<< (size-rotation))) &&& mask
      let copies := (2^width-1) / mask
      .ok (rotated * copies,(2^(d+1)-1) * copies)

/-- Normalized emitted projection. Both six-bit inputs are ANDed
with levels, and the signed difference is sliced after subtraction. -/
def emitted (n s r : Nat) (immediate : Bool) (width : Nat) : Value :=
  let k := Nat.log2 (64*n+(63-s))
  let size := 1 <<< k
  if k < 1 then .error noLength
  else if !(decide (width ≥ size)) then .error wrongWidth
  else
    let count := s &&& (2^k-1)
    if immediate && count == size-1 then .error allOnes
    else
      let rotation := r &&& (2^k-1)
      let d := (count+size-rotation) &&& (2^k-1)
      let raw := 2^(count+1)-1
      let mask := 2^size-1
      let rotated := ((raw >>> rotation) ||| (raw <<< (size-rotation))) &&& mask
      let copies := (2^width-1) / mask
      .ok (rotated * copies,(2^(d+1)-1) * copies)

theorem diff (s r k : Nat) :
    signedSlice s (r % 2^k) (2^k) = (s+2^k-r%2^k) % 2^k :=
  difference _ _ _ (Nat.mod_lt _ (by exact Nat.two_pow_pos k))

theorem equal (n s r : Nat) (imm : Bool) (width : Nat) (bits : s < 64) :
    emitted n s r imm width = sail n s r imm width := by
  have eq : 64*n+(63-s) = 64*n+63-s := by omega
  simp [emitted,sail,eq,Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod,diff]

theorem reply (n s r : Nat) (imm : Bool) (width : Nat) :
    project (sail n s r imm width) = masks n s r imm width := by
  simp only [sail,masks,diff]
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

/-- No other assertions can interrupt a legal-sized replication. -/
theorem bounds (n s r width : Nat) (a : n < 2) (w : width = 32 ∨ width = 64)
    (k : Nat) (hk : k = Nat.log2 (64*n+63-s)) (ok : 2^k ≤ width) :
    k ≤ 6 ∧ s%2^k + 1 ≤ 2^k ∧ signedSlice (s%2^k) (r%2^k) (2^k) + 1 ≤ 2^k ∧
    2^k ∣ width := by
  have cap : k < 7 := by
    rw [hk]
    by_cases z : 64*n+63-s = 0
    · rw [z]; decide
    · exact (Nat.log2_lt z).mpr (by omega)
  have small : ∀ y, y%2^k + 1 ≤ 2^k := fun y => Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨by omega,small _,by rw [diff]; exact small _,?_⟩
  rcases w with rfl|rfl
  · have lim : k ≤ 5 := by
      by_cases h : k = 6
      · rw [h] at ok; contradiction
      · omega
    exact Nat.pow_dvd_pow 2 lim
  · exact Nat.pow_dvd_pow 2 (show k ≤ 6 by omega)

#print axioms difference
#print axioms diff
#print axioms equal
#print axioms reply
#print axioms bounds
end NiuePay.InnerMasks
