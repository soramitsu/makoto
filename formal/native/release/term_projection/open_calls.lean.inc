import FrameOpenObserved
import Std.Tactic.BVDecide
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
namespace Norito.Release.FrameOpen
open Norito.Release.FramePrimitives
def called (input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC : BitVec 64) : Bool :=
@0@
def needs (capacity used align tag layout size allPaddingZero : BitVec 64) :=
  let s := offsetValue (layout.setWidth 32) align
  decide (40 ≤ used ∧ used ≤ capacity ∧ tag=1 ∧ 40 ≤ s ∧ s < used ∧ used-s=size ∧ (s=40 ∨ allPaddingZero=1))
theorem calls (input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC : BitVec 64) (abi : validABI input schema capacity schemaLen tag layout allPaddingZero = true) :
    called input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC = needs capacity used align tag layout size allPaddingZero := by
  unfold validABI at abi;unfold called needs offsetValue
  bv_decide (config := {binaryProofs := false,trimProofs := false,timeout := 480})
end Norito.Release.FrameOpen
namespace FrameOpenCallAudit
@1@
run_cmd checkCoreAxioms `Norito.Release.FrameOpen.calls true
end FrameOpenCallAudit
