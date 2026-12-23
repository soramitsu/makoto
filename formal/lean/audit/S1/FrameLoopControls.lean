import FrameLoopRelease

/-! An actual helper grant can invalidate either overlapping snapshot.
The modular proof also needs to cover changes to noninitial cells of
the two return slices, which the helper contract leaves unspecified. -/
namespace Makoto.S1.FrameLoop.Controls
open Projection

private def sample (box : Bool) (offset : Nat) : Shape :=
  ⟨8,9,10,3,4,4,1,3,0,2,2,5,box,offset,20,25⟩

private def input : Forest.Roots
  | 0 => List.replicate 8 (.num .u8 17)
  | 1 => List.replicate 9 (.num .u8 25)
  | _ => List.replicate 10 (.num .u8 17)

private def inspect (draw : Heap.Oracle) (count fuel : Nat) := do
  let (t,cursor) ← run (sample false 0) draw fuel (Dispatch.initial 3 input 0 0 count) 0
  let .array a ← t 0 | none
  let .array b ← t 2 | none
  guard ((t 9).isNone && (t 10).isNone)
  return (cursor,← a[0]?,← a[1]?,← b[2]?,← b[5]?)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem changes :
    inspect (fun j => j == 1) 3 4 =
      some (3,.num .u8 17,.num .u8 25,.num .u8 0,.num .u8 17) ∧
    inspect (fun _ => false) 3 4 =
      some (3,.num .u8 17,.num .u8 17,.num .u8 17,.num .u8 17) ∧
    inspect (fun _ => true) 3 3 = none := by
  exact ⟨rfl,rfl,rfl⟩

theorem boundaries :
    Valid (sample false 0).goals ∧ Valid (sample true 5).goals ∧
    ¬ Valid (sample false 1).goals ∧ ¬ Valid (sample false 2).goals ∧
    ¬ Valid (sample true 2).goals ∧ ¬ Valid (sample true 4).goals := by
  refine ⟨Shape.sufficient (by decide +kernel) (by decide +kernel),
    Shape.sufficient (by decide +kernel) (by decide +kernel),?_,?_,?_,?_⟩
  all_goals
    intro h
    have ok := Shape.necessary (by decide +kernel) h
    exact (by decide +kernel : ¬ _) ok

-- The initial count alone does not determine which cuts are admissible.
private def empty (cap : Nat) : Shape := {sample false 1 with m := 0, cap := cap}

theorem vacuous :
    Valid (empty 0).goals ∧ ¬ Valid (empty 1).goals ∧
    inspect (fun _ => true) 0 1 =
      some (0,.num .u8 17,.num .u8 17,.num .u8 17,.num .u8 17) := by
  refine ⟨Shape.sufficient (by decide +kernel) (by decide +kernel),?_,rfl⟩
  intro h
  exact (by decide +kernel : ¬ (empty 1).Safe) (Shape.necessary (by decide +kernel) h)

end Makoto.S1.FrameLoop.Controls
