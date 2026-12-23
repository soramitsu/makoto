import SignedTreeRelease
import LoopCells

/-! Four levels visit four different combinations even with two seeds.
A grant may use a different byte for the source, target and box. -/
namespace Makoto.S1.SignedTree.Controls
open Forest (Roots trace)

set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

private def q : Shape :=
  ⟨4,5,4,2,1,[false,true,false,true],[⟨-1,-1⟩,⟨2,2⟩,⟨4,4⟩,⟨5,5⟩],
    [.count 0,.count 1,.count 2,.count 3,.mul 4 0,.add 8 1,.sub 1 6,.add 5 7,.mul 4 6,.add 12 1],
    ⟨9,2,10,3,13,2⟩⟩

private def row (xs : List Int) := xs.map (Value.num .u8)
private def arrays : Roots
  | 0 => row [10,11,12,13]
  | 1 => row [20,21,22,23,24]
  | _ => row [30,31,32,33]

private def values : Nat → Int
  | 0 => -1
  | 1 => 2
  | 2 => 4
  | _ => 5

private def choose : Heap.Oracle := fun n => n == 0 || n == 3

private def observe (q : Shape) (oracle : Heap.Oracle) (j fuel : Nat) (c := values) :
    Option (List Value × Nat) := do
  let (t,next) ← run q oracle fuel (initialFrame q arrays 2 99 j c) 0
  guard ((t q.dst).isNone && (t (q.dst+1)).isNone)
  return ([← t 0,← t 1,← t 2],next)

private def result (xs : List (List Int)) (d : Nat) := some (xs.map (Value.array ∘ row),d)

theorem valid : Projection.Valid q.goals := by
  have b : q.Bounded := by decide +kernel
  exact (Shape.valid_iff b).mpr ((Shape.finite_iff b).mp (by decide +kernel))

theorem contents :
    observe q choose 1 3 =
      result [[10,21,22,13],[20,21,22,23,24],[30,31,99,99]] 4 ∧
    observe q (fun _ => false) 1 3 =
      result [[10,11,12,13],[20,21,22,23,24],[30,31,32,33]] 4 ∧
    observe q choose 0 3 =
      result [[10,11,12,13],[20,21,22,23,24],[30,31,32,33]] 0 ∧
    observe q choose 1 2 = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem origins :
    let xs := q.schedule choose 99 2 1 values 0 arrays
    xs.length = 4 ∧
    trace choose xs 0 (.cell 0 1) = .cell 1 1 ∧
    trace choose xs 0 (.cell 0 2) = .cell 1 2 ∧
    trace choose xs 0 (.cell 2 3) = .box 0 ∧
    trace choose xs 0 (.cell 2 2) = .box 3 := by
  decide +kernel

theorem stable (oracle : Heap.Oracle) :
    LoopCells.Stable ⟨0,0,20,true⟩ (q.schedule oracle 99 2 1 values 0 arrays) oracle 0 99 arrays := by
  apply stable_cells ((Shape.valid_iff (by decide +kernel : q.Bounded)).mp valid)
    (Nat.le_refl _) (Nat.le_refl _)
  · intro k h
    have : k < 4 := h
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> simp [q,values,SignedSlice.Bounds.Has,SignedScale.Word]
  · intro r h
    have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases cases with rfl|rfl|rfl <;> rfl
  intro ns ok
  have bound : ns 0 < 2 := ok 0 (by decide)
  have small : ns 0 = 0 ∨ ns 0 = 1 := by omega
  change ((false || decide (0 < 0 + ((ns 0 : Int) * (-1) + 2).toNat) || decide (0+4 ≤ 0)) && true) = true
  rcases small with h | h <;> rw [h] <;> rfl

-- The signed operations and the casts execute before allocation. A
-- refused draw cannot mask overflow or a negative endpoint.
theorem faults :
    observe q (fun _ => false) 1 3 (fun n => if n = 0 then 9223372036854775807 else values n) = none ∧
    observe q (fun _ => false) 1 3 (fun n => if n = 0 then -3 else values n) = none := by
  exact ⟨rfl,rfl⟩

end Makoto.S1.SignedTree.Controls
