import BlendRun

/-! An inner loop copies a guarded byte but cannot change its root.
A subsequent call does write the guarded root. The next comparison
must use the new byte when that call receives a box. -/
namespace Makoto.S1.Blend.Controls
open Forest (Roots Call trace)

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

private def first : Call := ⟨⟨0,0,1⟩,⟨1,0,1⟩,⟨2,0,1⟩⟩
private def second : Call := ⟨⟨2,0,1⟩,⟨0,0,1⟩,⟨1,0,1⟩⟩
private def third : Call := ⟨⟨1,0,1⟩,⟨2,0,1⟩,⟨0,0,1⟩⟩
private def outside : Call := ⟨⟨0,0,5⟩,⟨1,0,1⟩,⟨2,0,1⟩⟩

private def reread : Code :=
  .call second (.branch 1 0 40 (.call first .done) (.call third .done) .done)

private def test (t : Nat) : Code :=
  .branch 1 0 t reread (.call outside .done) .done

private def nested (t : Nat) : Code :=
  .loop true 2 1 (.call first .done) (test t)

private def program (t : Nat) : Shape :=
  ⟨[4,4,4],2,2,2,[⟨-1,0⟩,⟨0,1⟩],.loop false 2 0
    (.branch 1 0 40 (nested t) .done .done) (.call first .done),[]⟩

private def q := program 60

-- The out-of-bounds call is unreachable only if the threshold is
-- high enough and all intervening branches preserve the guarded root.
private def protectedBy (body : Code) : Shape :=
  {q with code := .branch 1 0 40 body .done .done}

private def choose (g : Call) :=
  Code.branch 2 0 10 (.call first .done) (.call g .done) (test 60)

theorem correlated :
    q.Bounded ∧ q.Safe ∧ ¬ (program 39).Safe ∧
    (protectedBy (.call first (test 40))).Safe ∧
    ¬ (protectedBy (.call second (test 40))).Safe ∧
    (protectedBy (choose first)).Safe ∧ ¬ (protectedBy (choose second)).Safe := by
  decide +kernel

private def row (xs : List Int) := xs.map (Value.num .u8)
private def input : Roots
  | 0 => row [11,12,13,14]
  | 1 => row [31,32,33,34]
  | _ => row [21,22,23,24]

private def grant : Heap.Oracle := fun _ => true
private def skip : Heap.Oracle := fun d => d != 2
private def factors (a b : Int) : Nat → Int := fun f => if f = 0 then a else b

private def xs := q.schedule grant 50 2 2 (factors (-1) 1) 0 input
private def ys := q.schedule skip 50 2 2 (factors (-1) 1) 0 input

theorem signed_paths :
    xs = [(2,first),(1,first),(1,second),(1,third),
      (3,first),(2,first),(2,second),(2,third),(2,first)] ∧
    ys = [(2,first),(1,first),(1,second),(1,first),
      (3,first),(2,first),(2,second),(2,third),(2,first)] ∧
    (q.schedule grant 50 2 2 (factors 0 1) 0 input).map Prod.fst =
      [3,2,2,2,3,2,2,2,2] ∧
    (q.schedule grant 50 2 2 (factors (-1) 0) 0 input).map Prod.fst =
      [1,1,1,1,2,2,2,2,2] ∧
    trace grant xs 0 (.cell 0 1) = .box 3 ∧ trace skip ys 0 (.cell 0 1) = .cell 1 1 := by
  decide +kernel

private def observe (oracle : Heap.Oracle) (fuel : Nat) : Option (List Value × Nat) := do
  let (t,next) ← q.run oracle fuel (initial 3 2 input 2 50 2 (factors (-1) 1)) 0
  guard ([28,46,64,78,92,106].all fun d => (t d).isNone && (t (d+1)).isNone)
  return ([← t 0,← t 1,← t 2],next)

theorem signed_run :
    observe grant 3 = some (([[11,50,33,34],[31,32,33,34],[21,32,50,50]].map (Value.array ∘ row)),9) ∧
    observe skip 3 = some (([[11,32,33,34],[31,32,33,34],[21,50,50,50]].map (Value.array ∘ row)),9) ∧
    observe grant 2 = none := by exact ⟨rfl,rfl,rfl⟩

private def arithmetic (k n : Nat) (c : Int) : Except Fault Frame :=
  prepare 3 0 3 7 0 (setSlot (initial 3 1 input k 50 2 (fun _ => c)) 7 (some (.num .usize n)))

theorem cast_faults :
    arithmetic (2^63) 0 0 = .error ⟨6,5,"overflow",1⟩ ∧
    arithmetic 1 (2^63) 0 = .error ⟨6,6,"overflow",1⟩ ∧
    arithmetic 1 2 (2^62) = .error ⟨6,7,"overflow",1⟩ ∧
    arithmetic (2^63-1) 1 1 = .error ⟨6,8,"overflow",1⟩ ∧
    arithmetic 1 2 (-1) = .error ⟨6,9,"overflow",1⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Makoto.S1.Blend.Controls
