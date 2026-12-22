import ForestRun

/-! Five roots, unequal paths, and an unselected alternative. The outer
arm draws one answer, the inner arms draw two and three. At counter 0
the continuation reads the byte just unpacked at another index. -/
namespace Makoto.S1.Forest.Controls

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private def first : Call := ⟨⟨0,1,2⟩,⟨1,0,2⟩,⟨2,0,1⟩⟩
private def second : Call := ⟨⟨3,0,1⟩,⟨0,1,2⟩,⟨4,1,2⟩⟩
private def last : Call := ⟨⟨1,1,2⟩,⟨2,0,1⟩,⟨0,0,1⟩⟩
private def other : Call := ⟨⟨0,0,1⟩,⟨1,0,1⟩,⟨2,0,1⟩⟩

private def program (form : Form) : Shape :=
  ⟨[3,3,3,3,3],form,.branch 2
    (.branch 1 (.call first .done) (.call second (.call first .done)) (.call last .done))
    (.call other .done) .done,[]⟩

private def answer : Heap.Oracle := fun n => n != 11
private def seq := (program (.recur 2)).schedule 2

theorem traces :
    seq = [(1,second),(1,first),(1,last),(0,first),(0,last)] ∧
    trace answer seq 10 (.cell 1 1) = .box 13 ∧
    trace answer seq 10 (.cell 0 1) = .cell 1 0 ∧
    trace answer seq 10 (.cell 3 1) = .cell 0 2 ∧
    trace answer seq 10 (.cell 1 2) = .cell 2 1 ∧
    trace (fun _ => true) seq 10 (.cell 1 2) = .box 11 := by decide +kernel

private def row (xs : List Int) := xs.map (Value.num .u8)
private def input : Roots
  | 0 => row [10,11,12]
  | 1 => row [20,21,22]
  | 2 => row [30,31,32]
  | 3 => row [40,41,42]
  | _ => row [50,51,52]

private def observe (q : Shape) (i fuel : Nat) (oracle : Heap.Oracle) : Option (List Value × Nat) := do
  let (t,next) ← q.run oracle fuel (initial 5 input i 99) 10
  let d := q.start
  guard ([d+2,d+16,d+30,d+44,d+58].all fun j => (t j).isNone && (t (j+1)).isNone)
  return ([← t 0,← t 1,← t 2,← t 3,← t 4],next)

private def result (xs : List (List Int)) (n : Nat) := some (xs.map (Value.array ∘ row),n)
private def expected :=
  result [[99,20,12],[20,99,31],[99,31,32],[40,12,42],[50,51,99]] 15

theorem paths_run :
    observe (program (.straight 2)) 2 1 answer =
      result [[10,11,22],[20,21,22],[30,31,99],[40,41,42],[50,51,52]] 11 ∧
    observe (program (.loop 2 2)) 2 3 answer = expected ∧
    observe (program (.recur 2)) 2 3 answer = expected ∧
    observe (program (.recur 2)) 2 2 answer = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def bad (lo hi : Nat) : Shape :=
  ⟨[3,3,3,3,3],.straight 1,.call {first with a := ⟨0,lo,hi⟩} .done,[]⟩

theorem fail_closed :
    ((bad 1 2).run (fun _ => true) 2 (initial 5 input 1 99) 10).map Prod.snd = some 11 ∧
    (bad 1 3).run (fun _ => true) 2 (initial 5 input 1 99) 10 = none ∧
    (bad 2 1).run (fun _ => true) 2 (initial 5 input 1 99) 10 = none ∧
    (bad 1 1).run (fun _ => true) 2 (initial 5 input 1 99) 10 = none ∧
    (bad 1 (2^64-1)).run (fun _ => true) 2 (initial 5 input 1 99) 10 = none ∧
    ((bad 1 (2^64-1)).run (fun _ => false) 2 (initial 5 input 1 99) 10).map Prod.snd = some 11 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Makoto.S1.Forest.Controls
