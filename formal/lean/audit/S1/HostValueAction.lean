import HostFlowPositions
import DataGoalStack

/-! A value argument is read before suspending the caller. A move
    therefore saves the store after consumption of the argument. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem valueAction [Goal.Meaning] {p : Schema.Program} {g : Func} {m : Calls.State}
    {j dst : Nat} {op : Schema.Operand} {obs : Machine.Obs}
    (fn : p.fns[j]? = some g) (body : g.body.isSome = true)
    (ordinary : g.intrinsic = none) (params : g.params = [⟨0,.Value⟩])
    (w : Effects.World) (rs : Machine.Tape obs) :
    (∃ why, Machine.perform p ⟨m,w,rs⟩ (.Call (some dst) (.Fn j) [.Value op] []) = .error why ∧
        ¬Static.Named why) ∨
      ∃ v t, Full.readOperand m.live.store op = some (v,t) ∧ v.live = true ∧ 0 < m.room ∧
        Machine.perform p ⟨m,w,rs⟩ (.Call (some dst) (.Fn j) [.Value op] []) =
          .ok {data := ⟨⟨⟨j,Goal.loaded g [v],[],[],some dst⟩,m.input,
            {m.live with store := t}::m.saved,m.room-1⟩,w,rs⟩} := by
  simp only [Machine.perform,Machine.marked,fn,Option.bind_some,ordinary,Bool.false_eq_true,ite_false]
  cases ran : Calls.perform p m (.Call (some dst) (.Fn j) [.Value op] []) with
  | error e => exact .inl ⟨e,rfl,Goal.callBad fn body ran⟩
  | ok d =>
    obtain ⟨room,vs,looks,back,t,given,_,rfl⟩ := Goal.callResult fn body ran
    simp only [params,Calls.lend,Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at given
    obtain ⟨_,_,_,_,⟨v,r,read,rfl,rfl,rfl,rfl⟩,_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := given
    exact .inr ⟨v,r,read,Goal.oneLive read,room,rfl⟩

end Makoto.S1.HostLive.StaticFlow.Sequence
