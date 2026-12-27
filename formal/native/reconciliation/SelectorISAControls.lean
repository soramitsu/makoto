import SelectorISAProof
namespace NiuePay.Selector.ISA.Controls
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

def edited (pc mask : Nat) : List Nat :=
  code.modify (pc - 171) fun word => word ^^^ mask

-- Exactly one transition, in the first low byte. The two valid edits
-- independently lose that transition at the final scalar result.
def pulse : Bytes := fun i => if i = 0 then 11 else 7

theorem baseline : run code pulse = some 1 := by
  rw [result]
  rfl

theorem mask : run (edited 182 0x20) pulse = some 0 := by rfl
theorem high : run (edited 185 0x40000000) pulse = some 0 := by rfl

theorem unknown (k : Bytes) : run (edited 171 1) k = none := by rfl
theorem extract (k : Bytes) : run (edited 174 0x800) k = none := by rfl
theorem overrun (k : Bytes) : run (edited 175 0xe3000) k = none := by rfl
theorem width (k : Bytes) : run (edited 179 0x180000) k = none := by rfl
theorem spill (k : Bytes) : run (edited 201 0x40000) k = none := by rfl
theorem uninitialized (k : Bytes) : run (edited 201 0x400000) k = none := by rfl

#print axioms baseline
#print axioms mask
#print axioms high
#print axioms unknown
#print axioms extract
#print axioms overrun
#print axioms width
#print axioms spill
#print axioms uninitialized
end NiuePay.Selector.ISA.Controls
