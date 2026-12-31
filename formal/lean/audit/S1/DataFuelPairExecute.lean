import DataFuelPairArithmetic

/-! Run the two switches and the mutable scratch call in the
    released order. Both absent inputs count as completed reads. -/
namespace Makoto.S1.Raw.Full.Goal.PairRows.Reader
open Schema
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 42000000

attribute [local cbv_opaque] valueOf difference
attribute [local cbv_eval] parse0 parse23 parse7 received fitsIn subtract fitsOut

theorem both (x y : UInt8) (tail : Calls.Oracle) :
    result (Calls.enter program 6 [] ⟨32,2⟩ 128 (prepend (some x) (prepend (some y) tail))) =
      some (number (difference (valueOf x) (valueOf y)) .U8,tail) := by cbv

theorem leftDefault (y : UInt8) (tail : Calls.Oracle) :
    result (Calls.enter program 6 [] ⟨32,2⟩ 128 (prepend none (prepend (some y) tail))) =
      some (number (difference 23 (valueOf y)) .U8,tail) := by cbv

theorem rightDefault (x : UInt8) (tail : Calls.Oracle) :
    result (Calls.enter program 6 [] ⟨32,2⟩ 128 (prepend (some x) (prepend none tail))) =
      some (number (difference (valueOf x) 7) .U8,tail) := by cbv

theorem bothDefault (tail : Calls.Oracle) :
    result (Calls.enter program 6 [] ⟨32,2⟩ 128 (prepend none (prepend none tail))) =
      some (number (difference 23 7) .U8,tail) := by cbv

theorem responses (x y : Option UInt8) (tail : Calls.Oracle) :
    result (Calls.enter program 6 [] ⟨32,2⟩ 128 (prepend x (prepend y tail))) =
      some (answer x y,tail) := by
  cases x <;> cases y
  · exact bothDefault tail
  · exact leftDefault _ tail
  · exact rightDefault _ tail
  · exact both _ _ tail

#print axioms responses
end Makoto.S1.Raw.Full.Goal.PairRows.Reader
