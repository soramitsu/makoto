import LifetimeOutput
import LifetimeFailureCaller

/-!
An acquired prefix of fresh columns. Model the arbitrary bytes of
the returned storage using the post-allocation memory. Zero lengths
give no permission to read them. Untouched slots keep the original
aligned dangling pointer supplied by that vector's empty layout.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

def requested (x : Regs) := min 65535 (x 1).toNat

def width (c : Nat) := stride (wide c)

def pointers (b : Bases) (k : Nat) : Bases :=
  fun c => if c < k then b c else BitVec.ofNat 64 (width c)

def vectors (n k : Nat) (b : Bases) (m : Memory) : Vectors := fun c =>
  ⟨0, if c < k then n else 0, fun i => m (offset (b c) i)⟩

theorem widths (c : Nat) : width c = 1 ∨ width c = 8 := by
  unfold width stride
  split <;> simp

theorem limit (x : Regs) : requested x ≤ 65535 := Nat.min_le_left _ _

#print axioms widths
#print axioms limit
end NiuePay.A64.Deferred.Capture.Projection.Acquire
