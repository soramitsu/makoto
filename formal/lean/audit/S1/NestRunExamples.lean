import NestRun

/-! Three levels visit the same sum with different final counters.
The first draw can change both sides of later comparisons. Refusing
that draw also changes which roots the second helper borrows. -/
namespace Makoto.S1.Nest.Controls
open Forest (Roots trace)

set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

private def n (d : Nat) : Grid.Index := ⟨false,d⟩
private def h (d : Nat) : Grid.Index := ⟨true,d⟩
private def first : Grid.Call := ⟨⟨0,h 0,n 6⟩,⟨1,n 1,h 3⟩,⟨2,h 1,h 2⟩⟩
private def other : Grid.Call := ⟨⟨3,n 1,h 4⟩,⟨2,h 0,n 7⟩,⟨0,n 0,h 3⟩⟩
private def program : Shape :=
  ⟨[8,9,10,11],3,2,[⟨false,3⟩,⟨true,2⟩,⟨false,3⟩],⟨0,h 1⟩,⟨2,n 2⟩,
    false,first,other,[(2,10)],none⟩

private def row (xs : List Int) := xs.map (Value.num .u8)
private def input : Roots
  | 0 => row [0,2,1,5,4,5,6,7]
  | 1 => row [8,9,40,11,12,13,14,15,16]
  | 2 => row [10,11,20,15,14,15,16,17,18,19]
  | _ => row [20,21,22,23,24,25,26,27,28,29,30]

private def all : Heap.Oracle := fun _ => true
private def skip : Heap.Oracle := fun d => d != 10
private def seq (oracle : Heap.Oracle) := program.schedule oracle 99 2 1 10 input

theorem reread :
    seq all = [(0,first.atPoint 1 2),(0,other.atPoint 0 1),
               (0,first.atPoint 1 1),(0,first.atPoint 0 0)] ∧
    seq skip = [(0,first.atPoint 1 2),(0,first.atPoint 0 1),
                (0,first.atPoint 1 1),(0,first.atPoint 0 0)] ∧
    trace all (seq all) 10 (.cell 2 3) = .box 10 ∧
    trace all (seq all) 10 (.cell 3 1) = .cell 2 1 ∧
    trace skip (seq skip) 10 (.cell 3 1) = .cell 3 1 := by decide +kernel

private def observe (q : Shape) (oracle : Heap.Oracle) (i j fuel : Nat) :
    Option (List Value × Nat) := do
  let (t,next) ← q.run oracle fuel (Grid.initial 4 input i 99 j) 10
  let d := 4+q.gap
  guard ([d,d+1,d+14,d+15].all fun j => (t j).isNone)
  return ([← t 0,← t 1,← t 2,← t 3],next)

private def result (xs : List (List Int)) (d : Nat) := some (xs.map (Value.array ∘ row),d)

theorem mixed_results :
    observe program all 2 1 3 =
      result [[9,40,40,5,4,5,6,7],[8,9,40,11,12,13,14,15,16],[10,99,99,99,14,15,16,17,18,19],
        [20,11,22,23,24,25,26,27,28,29,30]] 14 ∧
    observe program skip 2 1 3 =
      result [[9,40,1,5,4,5,6,7],[8,9,40,11,12,13,14,15,16],[10,99,99,15,14,15,16,17,18,19],
        [20,21,22,23,24,25,26,27,28,29,30]] 14 ∧
    observe {program with gt := true} all 1 1 2 =
      result [[99,2,1,5,4,5,6,7],[8,9,40,11,12,13,14,15,16],[10,11,20,15,14,15,16,17,18,19],
        [20,10,22,23,24,25,26,27,28,29,30]] 11 := by
  exact ⟨rfl,rfl,rfl⟩

private def deep := {program with layers := program.layers ++ [Layer.mk true 2,Layer.mk false 3]}
private def high := setSlot (setSlot (fun _ => none) 15 (some (.num .usize (2^64-1))))
  16 (some (.num .usize 1))

theorem checks :
    (observe deep all 1 1 2).map Prod.snd = some 11 ∧
    (observe deep all 2 0 3).map Prod.snd = some 10 ∧
    observe program all 2 1 2 = none ∧
    observe program all 1 2 2 = none ∧
    observe {program with right := ⟨2,n 9⟩} (fun _ => false) 2 1 3 = none ∧
    accumulate 4 2 (fun s d => some (s,d)) high 10 = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def compound (either gt rhsGt : Bool) (offset : Nat) : Shape :=
  {program with gt := gt, extra := some ⟨either,⟨1,n 1⟩,⟨3,h offset⟩,rhsGt⟩}

-- At (0,0) the first comparison is 2 < 20 (or 2 > 20). The index
-- 11 into an eleven-byte root must fail exactly when the RHS runs,
-- even with a refusing allocator.
theorem short_circuit :
    (observe (compound false true true 11) skip 1 1 2).map Prod.snd = some 11 ∧
    observe (compound false false true 11) skip 1 1 2 = none ∧
    (observe (compound true false true 11) skip 1 1 2).map Prod.snd = some 11 ∧
    observe (compound true true true 11) skip 1 1 2 = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- The second draw changes root 3 cell 1 from 21 to 11. Its success
-- makes 15 > 11 true on the last visit. Refusal leaves 15 > 21 false.
private def altered : Roots := fun r =>
  if r = 1 then row [8,15,40,11,12,13,14,15,16] else input r
private def refused : Heap.Oracle := fun d => d != 11
private def path (oracle : Heap.Oracle) :=
  (compound false false true 1).schedule oracle 99 2 1 10 altered

theorem joined_results :
    observe (compound false false true 1) all 1 1 2 =
      result [[99,2,1,5,4,5,6,7],[8,9,40,11,12,13,14,15,16],[10,11,20,15,14,15,16,17,18,19],
        [20,10,22,23,24,25,26,27,28,29,30]] 11 ∧
    observe (compound true true false 1) all 1 1 2 =
      result [[9,2,1,5,4,5,6,7],[8,9,40,11,12,13,14,15,16],[10,99,20,15,14,15,16,17,18,19],
        [20,21,22,23,24,25,26,27,28,29,30]] 11 ∧
    trace all (path all) 10 (.cell 0 0) = .cell 1 1 ∧
    trace refused (path refused) 10 (.cell 0 0) = .box 13 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Makoto.S1.Nest.Controls
