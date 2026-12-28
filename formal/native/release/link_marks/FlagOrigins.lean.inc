import SlotArguments
open Norito.Release.SlotArguments
namespace FlagsOnly
def words : List Nat := [@0@]
def preserved (w : Nat) := (List.range 31).all fun r => decide (source w r = some (r,0))
theorem flagsOnly : words.all preserved = true := by decide +kernel
theorem lostOrigin : source 4198771008 0 = some (0,0) ∧ source 2969571648 0 = none := by decide +kernel
end FlagsOnly
