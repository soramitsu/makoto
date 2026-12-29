import FrameSuccessLink
import Std.Tactic.BVDecide
namespace Norito.Release.FrameOpen
open Norito.Release.FramePrimitives Norito.Release.HeaderContract
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
def observed (result input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC : BitVec 64) : Bool × BitVec 192 :=
@0@
def validABI (input schema capacity schemaLen tag layout pad : BitVec 64) : Bool :=
  decide (input ≤ (18446744073709551615 : BitVec 64)-capacity ∧ schema ≤ (18446744073709551615 : BitVec 64)-schemaLen ∧
    tag ≤ 1 ∧ layout ≤ 2 ∧ pad ≤ 1 ∧ (capacity=0 ∨ input≠0))
def accept (cap used align tag layout size check pad crc : BitVec 64) : Bool :=
  let s := offsetValue (layout.setWidth 32) align
  decide (40 ≤ used ∧ used ≤ cap ∧ tag = 1 ∧ 40 ≤ s ∧ s ≤ used ∧ used-s = size ∧
    (s = 40 ∨ pad = 1) ∧ check = (if used=s then 0 else crc))
def reply (s l : BitVec 64) : BitVec 192 := (1 : BitVec 64) ++ s ++ l
theorem linked (result input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC : BitVec 64) (abi : validABI input schema capacity schemaLen tag layout allPaddingZero = true) :
    let o := observed result input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC
    o.1 && (o.2 == (if accept capacity used align tag layout size checksum allPaddingZero actualCRC then
      reply (offsetValue (layout.setWidth 32) align) layout else 0)) = true := by
  unfold validABI at abi
  unfold observed accept reply offsetValue
  bv_decide (config := {binaryProofs := false,trimProofs := false,timeout := 480})
end Norito.Release.FrameOpen
namespace FrameOpenAudit
@1@
run_cmd checkCoreAxioms `Norito.Release.FrameOpen.linked true
end FrameOpenAudit
