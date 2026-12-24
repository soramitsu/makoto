import SailFields

/-! Total arithmetic used in the exported decoder expressions. The
readers retain comparisons and widths along each normal return path.
The input fields and their ordering come from SailFields. -/
namespace NiuePay.Body
set_option autoImplicit false

def signed64 (x width : Nat) :=
  if x.testBit (width-1) then x ||| (2^64-2^width) else x

def setBit (x bit value : Nat) :=
  x - (if x.testBit bit then 2^bit else 0) + value * 2^bit

theorem controls :
    signed64 255 8 = 2^64-1 ∧ signed64 0x7fff 16 = 32767 ∧
    setBit 7 1 0 = 5 ∧ setBit 4 1 1 = 6 ∧ setBit 6 1 1 = 6 := by decide +kernel

#print axioms controls
end NiuePay.Body
