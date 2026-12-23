import MultiFrameRelease

/-! Distinguish revisiting the same sum from reaching a new one.
The interval check also covers interior overlaps, unequal cut limits
and vacuous induction when one of the two cuts cannot take a step. -/
namespace Makoto.S1.MultiFrame.Controls
open Projection

private def sample (l r : Nat) : Shape :=
  ⟨14,15,16,3,4,4,4,1,3,0,2,2,5,l,r,20,30,25,35⟩

private def input : Forest.Roots
  | 0 => List.replicate 14 (.num .u8 17)
  | 1 => List.replicate 15 (.num .u8 25)
  | _ => List.replicate 16 (.num .u8 17)

private def inspect (draw : Heap.Oracle) (fuel : Nat) := do
  let (t,cursor) ← run (sample 0 11) draw fuel (Dispatch.initial 3 input 0 0 2) 0
  let .array a ← t 0 | none
  let .array b ← t 2 | none
  guard ((t 14).isNone && (t 15).isNone)
  let cells ← [a[0]?,a[1]?,a[2]?,a[3]?,b[2]?,b[3]?,b[4]?,b[11]?].mapM id
  return (cursor,cells)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def bytes (xs : List Int) := xs.map (fun x => Value.num .u8 x)

theorem changes :
    inspect (fun j => j == 0 || j == 3) 3 =
      some (4,bytes [17,25,17,25,0,17,0,17]) ∧
    inspect (fun j => j == 1) 3 = some (4,bytes [17,17,25,17,17,0,17,17]) ∧
    inspect (fun j => j == 2) 3 = some (4,bytes [17,17,25,17,17,0,17,17]) ∧
    inspect (fun _ => false) 3 = some (4,bytes [17,17,17,17,17,17,17,17]) ∧
    inspect (fun _ => true) 2 = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem boundaries :
    Valid (sample 0 11).goals ∧ Valid (sample 9 1).goals ∧
    ¬ Valid (sample 8 11).goals ∧ ¬ Valid (sample 0 10).goals ∧
    ¬ Valid (sample 4 11).goals ∧ ¬ Valid (sample 0 5).goals := by
  refine ⟨Shape.sufficient (by decide +kernel) (by decide +kernel),
    Shape.sufficient (by decide +kernel) (by decide +kernel),?_,?_,?_,?_⟩
  all_goals
    intro h
    have ok := Shape.necessary (by decide +kernel) h
    exact (by decide +kernel : ¬ _) ok

private def limits (m u v : Nat) : Shape := {sample 4 6 with m := m, u := u, v := v}

theorem cuts :
    Valid (limits 1 1 2).goals ∧ Valid (limits 0 4 0).goals ∧ Valid (limits 0 0 4).goals ∧
    ¬ Valid (limits 0 2 2).goals ∧ ¬ Valid (limits 1 1 0).goals ∧
    ¬ Valid (limits 1 0 1).goals := by
  refine ⟨Shape.sufficient (by decide +kernel) (by decide +kernel),
    Shape.sufficient (by decide +kernel) (by decide +kernel),
    Shape.sufficient (by decide +kernel) (by decide +kernel),?_,?_,?_⟩
  all_goals
    intro h
    have ok := Shape.necessary (by decide +kernel) h
    exact (by decide +kernel : ¬ _) ok

end Makoto.S1.MultiFrame.Controls
