import MemoryCallsLower

/-! Alignment and subdivision for the reached transfer widths. The
logical address of the last byte is representable on successful retail
transfers. The helper's intermediate addition can still wrap. -/
namespace NiuePay.MemoryCalls.Parts
open RetailDecode (cut)
open SailControl (trunc)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def align (a n : Nat) := (a/n)*n

theorem aligned (a n : Nat) : a = align a n ↔ a%n = 0 := by
  have := Nat.mod_add_div a n
  rw [Nat.mul_comm] at this
  unfold align
  omega

theorem sameBlock (a n : Nat) (positive : 0 < n) (inside : a+n ≤ 2^64) :
    align (cut (cut (a+n) 64 + (2^64-1)) 64) 16 = align a 16 ↔ a%16+n ≤ 16 := by
  simp only [trunc,align]
  omega

def required : Kind → Nat
  | .byte => 1
  | .word | .paired => 8
  | .vector => 16

theorem lowBits (a : Nat) (k : Kind) :
    a = align a (required k) ↔ (a%16) % required k = 0 := by
  rw [aligned]
  cases k <;> simp only [required] <;> omega

def subdivision (k : Kind) (lse dev : Bool) (r : Nat) : List Part :=
  let aligned := r % required k == 0
  let whole := [Part.mk 0 k.bytes aligned (k == .paired)]
  let halves := [Part.mk 0 8 aligned false,Part.mk 8 8 aligned false]
  if k == .vector && r % 8 == 0 then halves
  else if lse && decide (r+k.bytes ≤ 16) then whole
  else if k == .paired && aligned then halves
  else if aligned then whole
  else (List.range k.bytes).map fun i => ⟨i,1,i != 0 && dev,false⟩

theorem schedule (c : Bool) (k : Kind) (lse dev : Bool) :
    rows c k lse dev = (List.range 16).map (subdivision k lse dev) := by
  simp only [rows,equivalent,ite_self]
  cases k <;> cases lse <;> cases dev <;> rfl

theorem scheduleAt (e : Env) (a n : Nat) (pair : Bool) :
    pieces e a n pair = subdivision (kind n pair) e.lse e.dev (a%16) := by
  rw [pieces,schedule,List.getElem?_map,List.getElem?_range (by omega)]
  rfl

#print axioms aligned
#print axioms sameBlock
#print axioms lowBits
#print axioms schedule
#print axioms scheduleAt
end NiuePay.MemoryCalls.Parts
