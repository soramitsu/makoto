import InterleaveRun

/-! The outer index survives a full inner countdown. A later call
copies a byte installed by an earlier grant. Denied attempts also
advance the cursor and leave both owning slots empty. -/
namespace Makoto.S1.Interleave.Controls
open Forest (Roots Call trace)

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private def first : Call := ⟨⟨0,0,1⟩,⟨1,0,1⟩,⟨2,0,1⟩⟩
private def inner : Call := ⟨⟨2,0,1⟩,⟨0,0,1⟩,⟨1,0,1⟩⟩
private def last : Call := ⟨⟨1,0,1⟩,⟨2,0,1⟩,⟨0,0,1⟩⟩

private def q : Shape :=
  ⟨[4,4,4],2,2,2,.loop false 2 false
    (.call first (.loop true 2 false (.call inner .done) (.call last .done))) (.call first .done),[]⟩

private def grant : Heap.Oracle := fun n => [10,12,15,17,18].contains n
private def xs := q.schedule 2 2 2

theorem indices_and_draws :
    q.Bounded ∧ q.Safe ∧ q.code.draws 2 2 = 9 ∧
    xs.map Prod.fst = [2,2,0,2,0,2,0,0,2] ∧
    (q.schedule 2 2 0).map Prod.fst = [0,0,0,0,0,0,0,0,2] ∧
    (q.schedule 2 0 2).map Prod.fst = [2,2,0,0,2] ∧
    trace grant xs 10 (.cell 0 2) = .box 15 ∧
    trace grant xs 10 (.cell 1 0) = .cell 0 0 ∧
    trace grant xs 10 (.cell 2 2) = .box 18 := by decide +kernel

private def row (xs : List Int) := xs.map (Value.num .u8)
private def input : Roots
  | 0 => row [11,12,13,14]
  | 1 => row [21,22,23,24]
  | _ => row [31,32,33,34]

private def observe (fuel : Nat) : Option (List Value × Nat) := do
  let (t,next) ← q.run grant fuel (initial 3 input 2 99 2 2) 10
  guard ([11,29,43,57].all fun j => (t j).isNone && (t (j+1)).isNone)
  return ([← t 0,← t 1,← t 2],next)

theorem nested_run :
    observe 3 = some (([[99,12,99,14],[11,22,99,24],[11,32,99,34]].map (Value.array ∘ row)),19) ∧
    observe 2 = none := by exact ⟨rfl,rfl⟩

-- Arithmetic executes before any allocation. With zero trips the same
-- factor has no effect on the call following the loop.
private def overflow (i : Nat) :=
  (q.run (fun _ => false) 4 (initial 3 input i 99 0 (2^64-1)) 10).map Prod.snd

theorem checked_scale : overflow 3 = none ∧ overflow 0 = some 11 := by decide +kernel

private def carried : Shape :=
  ⟨[8,8,8],2,2,2,.loop false 2 true
    (.loop true 2 true (.call inner .done) (.call last .done)) (.call first .done),[]⟩

private def wide : Roots
  | 0 => row [11,12,13,14,15,16,17,18]
  | 1 => row [21,22,23,24,25,26,27,28]
  | _ => row [31,32,33,34,35,36,37,38]

private def granted : Option (List Value × Nat) := do
  let (t,next) ← carried.run (fun _ => true) 3 (initial 3 wide 2 99 2 2) 10
  guard ([17,31,45].all fun j => (t j).isNone && (t (j+1)).isNone)
  return ([← t 0,← t 1,← t 2],next)

theorem sum_run : granted = some (([
    [11,12,13,14,99,16,17,18], [21,22,13,24,99,26,99,28],
    [31,32,99,34,99,36,17,38]].map (Value.array ∘ row)),17) := by rfl

-- Each inner iteration starts with the same outer sum. A denied
-- allocation does not suppress either checked operation.
private def checked (scale : Nat) :=
  (carried.run (fun _ => false) 3 (initial 3 wide 2 99 0 scale) 10).map Prod.snd

theorem checked_sum :
    carried.Safe ∧ (carried.schedule 2 2 2).map Prod.fst = [6,4,4,4,2,2,2] ∧
    checked (2^64-3) = some 13 ∧ checked (2^64-2) = none := by decide +kernel

end Makoto.S1.Interleave.Controls
