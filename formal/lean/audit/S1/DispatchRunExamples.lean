import DispatchRun

/-! A grant in the first iteration changes the next guard. The false
arm runs another countdown with its own guards. In both paths the
continuation uses the original index and the current cursor. -/
namespace Makoto.S1.Dispatch.Controls
open Forest (Roots Call trace)

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private def first : Call := ⟨⟨0,0,1⟩,⟨1,0,1⟩,⟨2,0,1⟩⟩
private def second : Call := ⟨⟨2,0,1⟩,⟨0,0,1⟩,⟨1,0,1⟩⟩
private def third : Call := ⟨⟨1,0,1⟩,⟨2,0,1⟩,⟨0,0,1⟩⟩

private def nested : Code :=
  .loop true 2 (.branch 2 0 50 (.call second .done) (.call third .done) .done) .done

private def q : Shape :=
  ⟨[3,3,3],2,2,.loop false 2
    (.branch 2 1 50 (.call first .done) nested .done) (.call first .done),[]⟩

private def row (xs : List Int) := xs.map (Value.num .u8)
private def input : Roots
  | 0 => row [11,12,13]
  | 1 => row [21,22,23]
  | _ => row [31,32,33]

private def grant : Heap.Oracle := fun _ => true
private def skip : Heap.Oracle := fun d => d != 10
private def xs := q.schedule grant 50 2 2 10 input

theorem branch_paths :
    q.Bounded ∧ q.Safe ∧
    xs = [(1,first),(1,third),(0,second),(2,first)] ∧
    q.schedule skip 50 2 2 10 input = [(1,first),(0,first),(2,first)] ∧
    q.schedule grant 49 2 2 10 input = [(1,first),(0,first),(2,first)] ∧
    q.schedule grant 50 2 0 10 input = [(1,first),(2,first)] ∧
    trace grant xs 10 (.cell 1 1) = .box 10 ∧
    trace grant xs 10 (.cell 2 0) = .cell 0 0 ∧
    trace grant xs 10 (.cell 2 2) = .box 13 := by decide +kernel

private def observe (oracle : Heap.Oracle) (fuel : Nat) : Option (List Value × Nat) := do
  let (t,next) ← q.run oracle fuel (initial 3 input 2 50 2) 10
  guard ([13,34,48,62].all fun j => (t j).isNone && (t (j+1)).isNone)
  return ([← t 0,← t 1,← t 2],next)

theorem nested_run :
    observe grant 3 = some (([[11,50,23],[50,50,23],[11,50,50]].map (Value.array ∘ row)),14) ∧
    observe skip 3 = some (([[21,12,23],[21,22,23],[50,32,50]].map (Value.array ∘ row)),13) ∧
    observe grant 2 = none := by exact ⟨rfl,rfl,rfl⟩

-- No allocation can mask failure in the guard itself.
private def draw (o : Nat) : Option Nat :=
  let c := Code.branch 2 o 50 (.call first .done) .done .done
  (c.run (fun _ => false) 3 0 3 6 0 (initial 3 input 2 50 2) 10).map Prod.snd

theorem checked_load : draw 0 = some 11 ∧ draw 1 = none ∧ draw (2^64-1) = none := by
  decide +kernel

end Makoto.S1.Dispatch.Controls
