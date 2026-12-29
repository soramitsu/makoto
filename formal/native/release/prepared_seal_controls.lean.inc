import PreparedSeal
namespace Norito.Release.PreparedSeal.Controls
open EncoderSealResult
namespace Changed
CHANGED_RETURN
end Changed
theorem wrongSome : Changed.sourceReturn (some 42) ≠ sourceReturn (some 42) := by decide +kernel
theorem wrongNone : Changed.sourceReturn none ≠ sourceReturn none := by decide +kernel
def reply (p : SpanHeap.W) := callee 4096 256 16 p 1 1 (fun _ => 0) id
theorem staleCursor : (reply 42).size=42 ∧ (reply 40).size=40 ∧ (reply 40).size≠(reply 42).size := by decide +kernel
def heap (p : Nat) : BitVec 8 := if p=4096 then 17 else 0
theorem differentOutputLoan :
    slice (address heap) 4096 1 ≠ SpanHeap.view heap 4097 1 := by decide +kernel
end Norito.Release.PreparedSeal.Controls
