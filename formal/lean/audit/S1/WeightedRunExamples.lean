import WeightedRun

/-! On the first visit the helper writes the array read on the
second visit. The two allocation schedules therefore choose different
borrow sets at the next comparison. -/
namespace Makoto.S1.Weighted.Controls
open Forest (Roots trace)

set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

private def k (n : Nat) : Grid.Index := ⟨false,n⟩
private def h (n : Nat) : Grid.Index := ⟨true,n⟩

private def first : Grid.Call := ⟨⟨2,h 0,h 1⟩,⟨1,h 0,h 1⟩,⟨0,k 0,k 1⟩⟩
private def other : Grid.Call := ⟨⟨1,k 0,k 1⟩,⟨0,h 0,h 1⟩,⟨2,h 0,h 1⟩⟩
private def same : Guard := .cmp ⟨0,k 1⟩ ⟨0,k 1⟩ .lt
private def condition : Guard :=
  .join false (.neg same)
    (.join true (.cmp ⟨0,k 1⟩ ⟨0,h 1⟩ .lt) (.neg (.cmp ⟨1,h 0⟩ ⟨1,k 0⟩ .gt)))

private def program : Shape :=
  ⟨[8,8,8],2,2,[⟨false,2,2,1⟩,⟨true,2,3,0⟩],condition,first,other,[]⟩

private def row (xs : List Int) := xs.map (Value.num .u8)
private def input : Roots
  | 0 => row [1,2,3,4,5,6,7,8]
  | 1 => row [20,21,22,23,24,25,26,27]
  | _ => row [30,31,32,33,34,35,36,37]

private def all : Heap.Oracle := fun _ => true
private def skip : Heap.Oracle := fun d => d != 10
private def seq (oracle : Heap.Oracle) := program.schedule oracle 99 2 2 10 input

theorem reread :
    seq all = [(0,first.atPoint 1 6),(0,other.atPoint 0 3),
               (0,first.atPoint 1 4),(0,other.atPoint 0 1)] ∧
    seq skip = [(0,first.atPoint 1 6),(0,first.atPoint 0 3),
                (0,first.atPoint 1 4),(0,other.atPoint 0 1)] ∧
    trace all (seq all) 10 (.cell 1 0) = .box 12 ∧
    trace all (seq all) 10 (.cell 2 3) = .box 11 ∧
    trace skip (seq skip) 10 (.cell 2 3) = .cell 1 3 := by decide +kernel

private def observe (q : Shape) (oracle : Heap.Oracle) (i j fuel : Nat) :
    Option (List Value × Nat) := do
  let (t,next) ← q.run oracle fuel (Grid.initial 3 input i 99 j) 10
  let d := 3+q.gap
  guard ([d,d+1,d+14,d+15].all fun j => (t j).isNone)
  return ([← t 0,← t 1,← t 2],next)

private def result (xs : List (List Int)) (d : Nat) := some (xs.map (Value.array ∘ row),d)

theorem mixed_results :
    observe program all 2 2 3 = result
      [[1,99,3,4,5,6,7,8],[99,21,22,23,24,25,26,27],[30,99,32,99,24,35,26,37]] 14 ∧
    observe program skip 2 2 3 = result
      [[99,99,3,4,5,6,7,8],[99,21,22,23,24,25,26,27],[30,99,32,23,24,35,36,37]] 14 ∧
    observe program all 2 2 2 = none ∧
    (observe program all 2 0 3).map Prod.snd = some 10 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def out : Guard := .cmp ⟨0,k 8⟩ ⟨1,h 0⟩ .gt
private def bad : Grid.Call := { first with a := ⟨2,h 0,h 8⟩ }
private def branch (either : Bool) (g : Guard) : Shape :=
  { program with guard := .join either g out, yes := bad }

-- Both the invalid read and the invalid call are on impossible paths.
-- The comparison uses the same byte, irrespective of the current state.
theorem impossible_arm : (branch false same).Fits 0 1 := by
  intro a _ _
  have never : same.eval 0 1 a = false := by simp [same,Guard.eval,Cmp.value,Cmp.test]
  refine ⟨?_,?_⟩
  · simp only [branch,Guard.Safe,never,ne_eq,not_true_eq_false,false_implies,and_true]
    rw [same,Guard.Safe]
    decide +kernel
  simp only [Shape.pick,Shape.takeYes,branch,Guard.eval,never,if_true,Bool.false_eq_true,if_false]
  decide +kernel

theorem skipped_reads :
    (observe (branch false same) all 1 1 2).map Prod.snd = some 11 ∧
    observe (branch true same) skip 1 1 2 = none ∧
    observe (branch false (.neg same)) skip 1 1 2 = none ∧
    (observe (branch true (.neg same)) skip 1 1 2).map Prod.snd = some 11 ∧
    observe (branch true (.neg same)) all 1 1 2 = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- With one iteration, k = 0 and h = 1. Two different index expressions
-- may name the same byte. The right-hand read fails exactly when the
-- comparison is true, before allocation can affect the outcome.
private def trial (op : Cmp) (offset : Nat) :=
  (observe (branch false (.cmp ⟨0,k offset⟩ ⟨0,h 0⟩ op)) skip 1 1 2).map Prod.snd

theorem compare_reads :
    trial .eq 1 = none ∧ trial .eq 0 = some 11 ∧
    trial .ne 1 = some 11 ∧ trial .ne 0 = none ∧
    trial .le 1 = none ∧ trial .le 2 = some 11 ∧
    trial .ge 1 = none ∧ trial .ge 0 = some 11 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def weighted (limit x b : Nat) : Shape :=
  { program with l := limit, m := 0, layers := [⟨false,limit,x,b⟩,⟨true,0,0,0⟩] }

private def shifted : Shape :=
  { weighted 1 0 1 with layers := [⟨false,1,0,2^64-1⟩,⟨false,1,0,1⟩,⟨true,0,0,0⟩] }

-- Even an empty inner loop must not bypass multiplication or addition.
theorem overflow :
    observe (weighted 3 (2^63) 0) all 3 0 4 = none ∧
    observe shifted all 1 0 2 = none ∧
    observe (weighted 2 (2^64-1) 1) all 2 0 3 = none ∧
    (observe (weighted 2 (2^64-1) 0) all 2 0 3).map Prod.snd = some 10 ∧
    (observe (weighted 3 0 (2^64-1)) all 3 0 4).map Prod.snd = some 10 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Makoto.S1.Weighted.Controls
