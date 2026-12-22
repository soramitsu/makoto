import HeapPrefixData
import HeapPrefixIndex

/-! Alter the generated witnesses directly, past all Python checks. -/
namespace NiuePay.HeapPrefixControls
open HeapTransient HeapPrefix HeapPrefixData HeapPrefixIndex
set_option autoImplicit false
set_option maxHeartbeats 6000000

def patch (raw offset width value : Nat) :=
  raw - (((raw >>> offset) % (1 <<< width)) <<< offset) + (value <<< offset)

def editNode (i slot value : Nat) : Wire :=
  { wire with nodes := fun k => if k = i then patch (wire.nodes i) (slot*16) 16 value
    else wire.nodes k }

def editChunk (i off size value : Nat) : Wire :=
  { wire with chunks := fun k => if k = i then patch (wire.chunks i) off size value
    else wire.chunks k }

def editEvent (i off width value : Nat) : History :=
  { trace with events := fun k => if k = i then patch (trace.events i) off width value
    else trace.events k }

example : validChunk trace wire 2 ∧ validNode trace wire 0 ∧ validNode trace wire 2 ∧
    (observed trace wire 3 2).id = 1704 ∧ operation trace 2206 ∧ operation trace 3422 :=
  by decide +kernel

-- Remove a nonempty repeat group, move a wire boundary or use a guard
-- whose two copies both precede the purported observation.
example : validChunk trace (editChunk 2 32 16 0) 2 = false := by decide +kernel
example : validChunk trace (editChunk 3 0 32 3) 2 = false := by decide +kernel
example : validChunk trace (editNode 0 2 2) 2 = false := by decide +kernel
-- Keep the tree and static dimensions but change the last header ID.
example : validNode (editEvent 31410 64 64 1705) wire 0 = false := by decide +kernel
-- Replacing a repeated observation with two equal allocator actions,
-- a cyclic subtree, a fabricated width or a widened interval must fail.
def allocationLeaf : Wire :=
  { wire with nodes := fun k => if k = 0 then 1 + (9 <<< 16) + (9 <<< 32)
                                 else wire.nodes k }
example : (event trace 9).op = 0 ∧ validNode trace allocationLeaf 0 = false := by decide +kernel
example : validNode trace (editNode 2 3 2) 2 = false := by decide +kernel
example : validNode trace (editNode 2 0 3) 2 = false := by decide +kernel
example : validNode trace (editNode 2 1 0) 2 = false := by decide +kernel
-- Even a consistent pointer, ID and index cannot borrow the next
-- stack reservation before its opening, or a prior one after closing.
def redirect (i j : Nat) : History :=
  let e := event trace j
  let data := patch (trace.events i) 64 64 e.id
  let data := patch data 128 64 e.base
  let data := patch data 576 16 (primary trace j)
  { trace with events := fun k => if k = i then data else trace.events k }

example : operation (redirect 2206 3422) 2206 = false := by decide +kernel
example : operation (redirect 3422 2206) 3422 = false := by decide +kernel
-- The last observed release cannot be followed by a hidden guard.
example : (event trace 29439).op = 5 ∧
    validChunk trace (editChunk 29439 32 16 1) 29439 = false := by decide +kernel
end NiuePay.HeapPrefixControls
