import ControlBounds
set_option maxRecDepth 65536
set_option maxHeartbeats 0
@0@
namespace Norito.Release.PrefixControl
open Norito.Release.Bounds
def base := @1@
def raw : Array Nat := #@2@
def ranks : Table := @3@
theorem rankChecked : checked raw @1@ ranks = true := by decide +kernel
theorem entryCredit : creditAt ranks (key @1@ 0 0) = @4@ := by decide +kernel
theorem prefixReturns (branch : Nat → Bool) (byte : Nat → BitVec 8) :
    ∃ n, Run (program raw @1@) branch byte (key @1@ 0 0) n ∧ n ≤ @4@ := by
  obtain ⟨n,done,lim⟩ := finish rankChecked branch byte (key @1@ 0 0) (by rw [entryCredit]; decide)
  rw [entryCredit] at lim
  exact ⟨n,done,by omega⟩
def frozenShift := raw.set! 22 0x110001ad
theorem stuckShift : program frozenShift @1@ @5@ = some (.go 1 @6@) ∧
    ((program frozenShift @1@ @5@).map (fits (creditAt ranks) @5@)).getD false = false := by decide +kernel
end Norito.Release.PrefixControl
#print axioms Norito.Release.PrefixControl.prefixReturns
