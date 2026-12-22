import LoanInnerDispatch

/-! Deliberately faulty calls, insufficient depth and a bad edit after
both child returns must fail without publishing a successful trace. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Inner.Samples
open Fixture (Row byte)
open Example (outerInput)
open Sequence.Demo (atIndex fanPlan)
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 18000000

def row : Row := ⟨11,12,13,14,15,16,17⟩
def sample := outerInput row row row row
def empty : Frame := fun _ => none

theorem depth :
    simulate (atIndex 1) Sequence.plain 0 8 sample = none ∧
    simulate (atIndex 1) Sequence.plain 1 8 sample = none ∧
    simulate (atIndex 1) Sequence.plain 2 8 sample = none ∧
    simulate (atIndex 1) Sequence.plain 3 8 sample = none ∧
    (simulate (atIndex 1) Sequence.plain 4 8 sample).isSome = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem refusals :
    simulate (atIndex 1) Sequence.plain 4 8 empty = none ∧
    simulate (atIndex 1) Sequence.plain 4 99 sample = none ∧
    simulate (atIndex 1) Sequence.plain 4 8 (setSlot empty 0 (some (byte 1))) = none ∧
    simulate (atIndex 6) Sequence.plain 4 8 sample = none ∧
    walk (fun _ _ => some (empty,[])) Sequence.plain 7
      (.call [] 0 fanPlan (.done [])) (Example.middle row row row row) = none ∧
    walk (fun _ _ => none) Sequence.plain 7
      (.call [] 0 fanPlan (.done [])) (Example.middle row row row row) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Inner.Samples
