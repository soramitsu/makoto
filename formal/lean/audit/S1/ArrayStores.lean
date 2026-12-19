import ObservedArrayCalcBox
import ObservedArrayTakeBox

/-! The arithmetic obligations are identical. Execute the two decoded
helpers on the same inputs to check the ownership-sensitive difference. -/
namespace Makoto.S1.ArrayCall.Cases
open Windows Projection

private def inputs : Env where
  ints := fun i => ([0,0,1,5,9] : List Int)[i]?.getD 0
  lists := fun _ => List.replicate 8 0

private def stored (q : ArrayCall.Shape) : Option Int := do
  let call ← run 0 (q.initial inputs) q.steps
  let (saved,entry) ← Mixed.prepare call q.plan
  let out ← q.body entry
  let result ← Mixed.finish q.plan saved out .unit
  guard ((result 4).isNone && (out 3).isNone)
  let some (.array (.scalar (.num .u8 byte) :: _)) := result 0 | none
  return byte

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem different_stores :
    CalcBox.observed.rows = TakeBox.observed.rows ∧ CalcBox.bytes ≠ TakeBox.bytes ∧
    Holds inputs CalcBox.program.start.facts ∧ Holds inputs TakeBox.program.start.facts ∧
    (∀ q, CoreBytes.Projected CalcBox.bytes ArrayCall.read q → stored q = some 5) ∧
    (∀ q, CoreBytes.Projected TakeBox.bytes ArrayCall.read q → stored q = some 9) := by
  have pre : Holds inputs CalcBox.program.start.facts := by
    simp only [CalcBox.program,Shape.start,List.map,holds_cons,holds_nil,holds_append,array_iff,
      List.zipIdx_cons,List.zipIdx_nil,word,Cond.test,if_true,E.eval,Kind.denote]
    exact ⟨⟨⟨⟨rfl,zero_bytes 8⟩,trivial⟩,by decide +kernel⟩,by decide +kernel⟩
  refine ⟨rfl,by decide +kernel,pre,pre,?_,?_⟩
  · intro q h
    cases CalcBox.source.unique h
    decide +kernel
  · intro q h
    cases TakeBox.source.unique h
    decide +kernel

end Makoto.S1.ArrayCall.Cases
