import GridRun

/-! At (1,0) the first helper copies 200 to root 0 cell 1. The next
guard therefore takes the other arm. If that allocation succeeds it
writes 99 to this same cell, changing the final guard back again. -/
namespace Makoto.S1.Grid.Controls
open Forest (Roots trace)

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private def n (d : Nat) : Index := ⟨false,d⟩
private def k (d : Nat) : Index := ⟨true,d⟩

private def first : Call := ⟨⟨0,n 0,k 3⟩,⟨1,k 1,k 2⟩,⟨2,n 1,n 2⟩⟩
private def other : Call := ⟨⟨3,k 1,n 3⟩,⟨2,n 0,k 4⟩,⟨0,k 0,n 2⟩⟩
private def program : Shape := ⟨[4,5,6,7],3,2,3,2,0,n 1,128,first,other,[(2,6)]⟩

private def row (xs : List Int) := xs.map (Value.num .u8)
private def input : Roots
  | 0 => row [1,2,3,4]
  | 1 => row [5,200,201,8,9]
  | 2 => row [10,11,12,13,14,15]
  | _ => row [16,17,18,19,20,21,22]

private def all : Heap.Oracle := fun _ => true
private def skip : Heap.Oracle := fun d => d != 12
private def seq (oracle : Heap.Oracle) := program.schedule oracle 99 2 2 10 input

theorem reread :
    seq all = [(0,first.atPoint 1 1),(0,first.atPoint 1 0),
               (0,other.atPoint 0 1),(0,first.atPoint 0 0)] ∧
    seq skip = [(0,first.atPoint 1 1),(0,first.atPoint 1 0),
                (0,other.atPoint 0 1),(0,other.atPoint 0 0)] ∧
    trace all (seq all) 10 (.cell 0 1) = .box 12 ∧
    trace skip (seq skip) 10 (.cell 0 1) = .cell 1 1 := by decide +kernel

private def observe (q : Shape) (oracle : Heap.Oracle) (i j fuel : Nat) :
    Option (List Value × Nat) := do
  let (t,next) ← q.run oracle fuel (initial 4 input i 99 j) 10
  guard ([17,18,31,32].all fun d => (t d).isNone)
  return ([← t 0,← t 1,← t 2,← t 3],next)

private def result (xs : List (List Int)) (d : Nat) := some (xs.map (Value.array ∘ row),d)

theorem mixed_results :
    observe program all 2 2 3 =
      result [[200,99,3,4],[5,200,201,8,9],[10,99,99,13,14,15],[16,17,10,19,20,21,22]] 14 ∧
    observe program skip 2 2 3 =
      result [[99,200,3,4],[5,200,201,8,9],[10,11,99,13,14,15],[16,10,18,19,20,21,22]] 14 := by
  exact ⟨rfl,rfl⟩

theorem checks :
    observe program all 2 1 2 = none ∧
    observe program all 1 2 2 = none ∧
    (observe program all 0 2 1).map Prod.snd = some 10 ∧
    (observe program all 2 0 3).map Prod.snd = some 10 ∧
    observe {program with index := k 3} (fun _ => false) 1 2 3 = none ∧
    observe {program with index := n (2^64-1)} all 2 1 3 = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- A zero threshold still evaluates the checked byte. Only its true
-- arm, which would try to borrow the inverted range 3..0, is dead.
private def unreachable (threshold : Nat) : Shape :=
  {program with
    l := 1, m := 1, v := 1, w := 1, threshold := threshold
    yes := {first with a := ⟨0,n 3,k 0⟩}}

theorem zero_threshold :
    (unreachable 0).Bounded ∧ (unreachable 0).Safe ∧
    ¬ (unreachable 0).yes.Fits program.sizes 0 0 ∧ ¬ (unreachable 3).Safe ∧
    observe (unreachable 0) all 1 1 2 =
      result [[99,2,3,4],[5,200,201,8,9],[10,11,12,13,14,15],[16,10,18,19,20,21,22]] 11 ∧
    observe {(unreachable 0) with index := n 4} all 1 1 2 = none ∧
    observe (unreachable 3) all 1 1 2 = none := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,rfl,rfl,rfl⟩

end Makoto.S1.Grid.Controls
