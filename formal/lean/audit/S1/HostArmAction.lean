import HostFlowGoals

/-! A nonmoving branch condition either fails to read as a Boolean or
    supplies the exact branch decision and preserves the whole machine. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem branchAction {p : Schema.Program} {f : Func} {i : Nat}
    {cond : Schema.Operand} {yes no : Block} {obs : Machine.Obs}
    (idx : p.fns[i]? = some f) (quiet : Goal.stays cond = true)
    (s : Store) (b : Raw.Budget) (input : Calls.Oracle)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ (.If cond yes no) = .error .invalid ∨
      ∃ v : Bool, Full.readOperand s cond = some (Full.bit v,s) ∧
        Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ (.If cond yes no) =
          .ok {data := ⟨Calls.boot f i s b input,w,rs⟩,advice := {condition := v}} := by
  have noMoves : Calls.moved cond = [] := by cases cond <;> first | rfl | contradiction
  simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,Calls.perform,
    Calls.boot,idx,Calls.touched,noMoves,Calls.inside,Full.perform,Full.branch]
  cases read : Full.readOperand s cond with
  | none => exact .inl rfl
  | some pair =>
    obtain ⟨⟨k,children⟩,t⟩ := pair
    have same := @Goal.stayed (Goal.meaning p id) _ _ _ _ quiet read
    subst t
    cases k <;> try exact .inl rfl
    cases children <;> first | exact .inl rfl | exact .inr ⟨_,rfl,rfl⟩

end Makoto.S1.HostLive.StaticFlow.Sequence
