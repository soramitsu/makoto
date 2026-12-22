import SplitMixRelease

/-! At cursor 11 the first root reads the shared byte at index 2.
The next attempt repeats the same base but declines the allocation.
A later grant writes the payload two cells beyond the first destination. -/
namespace Makoto.S1.SplitMix.Controls
open Forest (Roots trace)
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

private def row (xs : List Int) := xs.map (Value.num .u8)
private def input : Roots
  | 0 => row [1,2,3,4]
  | 1 => row [200,201,202,203,204]
  | _ => row [10,11,12,13,14,15]

private def sample : Values := ⟨0,2,1,3,2,4⟩
private def choose : Heap.Oracle := fun c => c == 11 || c == 13
private def yes : Heap.Oracle := fun _ => true
private def no : Heap.Oracle := fun _ => false

private def observe (p : Values) (oracle : Heap.Oracle) (i j fuel : Nat) :
    Option (List Value × Nat) := do
  let (t,next) ← run oracle fuel (initial input i 99 j p) 10
  guard ((t 25).isNone && (t 26).isNone)
  return ([← t 0,← t 1,← t 2],next)

private def result (xs : List (List Int)) (d : Nat) := some (xs.map (Value.array ∘ row),d)

theorem contents :
    observe sample choose 2 2 3 =
      result [[201,202,3,4],[200,201,202,203,204],[10,11,99,99,14,15]] 14 ∧
    observe sample yes 2 2 3 =
      result [[201,202,203,4],[200,201,202,203,204],[10,11,99,99,99,15]] 14 ∧
    observe sample no 2 2 3 =
      result [[1,2,3,4],[200,201,202,203,204],[10,11,12,13,14,15]] 14 := by
  exact ⟨rfl,rfl,rfl⟩

theorem origins :
    let xs := schedule sample choose 99 2 2 10 input
    trace choose xs 10 (.cell 0 1) = .cell 1 2 ∧
    trace choose xs 10 (.cell 2 3) = .box 11 ∧
    trace choose xs 10 (.cell 2 2) = .box 13 ∧
    trace choose xs 10 (.cell 2 4) = .cell 2 4 := by decide +kernel

theorem faults :
    observe {sample with a := -1} no 0 0 1 = none ∧
    observe {sample with b := 3} yes 2 2 3 = none ∧
    observe {sample with d := 3} yes 2 2 3 = none ∧
    observe {sample with g := 5} yes 2 2 3 = none ∧
    observe sample yes 2 2 2 = none ∧
    (observe {sample with g := 5} no 2 2 3).map Prod.snd = some 14 ∧
    (observe {sample with g := 5} yes 2 0 3).map Prod.snd = some 10 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def empty (u : Nat) : Shape :=
  ⟨4,5,6,u,1,⟨2,2⟩,⟨0,1⟩,⟨3,4⟩,⟨1,1⟩,⟨0,0⟩,⟨9,9⟩⟩

theorem unreachable :
    Projection.Valid (empty 0).goals ∧ ¬ Projection.Valid (empty 1).goals ∧
    ¬ Projection.Valid {empty 0 with g := ⟨-1,1⟩}.goals := by
  rw [Shape.valid_iff (by decide),Shape.valid_iff (q := empty 1) (by decide),
    Shape.valid_iff (q := {empty 0 with g := ⟨-1,1⟩}) (by decide)]
  decide +kernel

end Makoto.S1.SplitMix.Controls
