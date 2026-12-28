import FrameWordRange
namespace FrameWordRange
private def limit : BitVec 64 := 0xffffffffffffffff
theorem fittedExtremes :
    (run 8 0 0x1020304050607080 0 37).2 = 128 ∧
    (run limit (limit-8) 0x1020304050607080 (limit-8) 37).2 = 128 ∧
    (run limit (limit-8) 0x1020304050607080 (limit-1) 37).2 = 16 ∧
    (run limit (limit-8) 0x1020304050607080 (limit-9) 37).2 = 37 ∧
    (run limit (limit-8) 0x1020304050607080 limit 37).2 = 37 := by decide
end FrameWordRange
