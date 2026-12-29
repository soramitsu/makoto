import PreparedAssign
namespace Norito.Release.PreparedAssign.Controls
open SpanHeap
-- Slice descriptor at zero, input at 64, two UTF-8 code units.
def heap (last : Byte) (p : Nat) : Byte :=
  if p=0 then 64 else if p=8 then 2 else if p=64 then 0xc3 else if p=65 then last else 0
theorem inputBytes : originalData (heap 0xa9) 0 = [2,0xc3,0xa9] := by decide +kernel
theorem changedInput : originalData (heap 0xa9) 0 ≠ originalData (heap 0xa8) 0 := by decide +kernel
end Norito.Release.PreparedAssign.Controls
