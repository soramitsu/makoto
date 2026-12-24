import HeapTransientData

/-! Direct kernel controls. These edit individual event words and
lifetime witnesses *after* the Python replay, bypassing all digests. -/
namespace NiuePay.HeapTransientControls
open HeapTransient HeapTransientData
set_option autoImplicit false
set_option maxHeartbeats 6000000

def replace (raw offset width value : Nat) :=
  raw - (((raw >>> offset) % (1 <<< width)) <<< offset) + (value <<< offset)

def change (i j value : Nat) : History :=
  { trace with events := fun k => if k = i then replace (trace.events i) (64*j) 64 value
                                  else trace.events k }

def witness (i offset value : Nat) : History :=
  { trace with lives := fun k => if k = i then replace (trace.lives i) offset 16 value
                                 else trace.lives k }

/-- Replace both the pointer *and* its auxiliary reference. The requested
eight bytes match the retired block's actual base and size. -/
def redirect (tick source : Nat) : History :=
  let e := event trace source
  let word := replace (trace.events tick) 448 64 e.id
  let word := replace word 512 64 e.base
  let word := replace word 592 16 (primary trace source)
  { trace with events := fun k => if k = tick then word else trace.events k }

example :
    operation trace 0 ∧ operation trace 24 ∧ operation trace 52 ∧ operation trace 158 ∧
    lifetime trace (primary trace 154) ∧ lifetime trace (primary trace 155) := by
  decide +kernel

-- Use a retired limb block, then one not yet allocated.
example : operation (redirect 158 154) 158 = false := by decide +kernel
example : operation (redirect 0 53) 0 = false := by decide +kernel
-- One-past vector index, zero stride, high-bit overflow, stale sentinel,
-- excess positive and negative limb counts, wrong domain and resize tag.
example : operation (change 24 7 259) 24 = false := by decide +kernel
example : operation (change 24 6 0) 24 = false := by decide +kernel
example : operation (change 24 6 0x8000000000000001) 24 = false := by decide +kernel
example : operation (change 52 8 8) 52 = false := by decide +kernel
example : operation (change 0 6 2) 0 = false := by decide +kernel
example : operation (change 0 6 0xfffffffe) 0 = false := by decide +kernel
example : operation (change 0 4 1) 0 = false := by decide +kernel
example : operation (change 155 0 0) 154 = false := by decide +kernel
-- A same-address resize cannot prolong the old reservation or move
-- the new one into the release gap. Rank and inverse are independent.
example : lifetime (witness (primary trace 154) 336 156) (primary trace 154) = false :=
  by decide +kernel
example : lifetime (witness (primary trace 155) 320 155) (primary trace 155) = false :=
  by decide +kernel
example : lifetime (witness 0 352 65535) 0 = false := by decide +kernel
example : lifetime (witness 0 368 65535) 0 = false := by decide +kernel
end NiuePay.HeapTransientControls
