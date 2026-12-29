import HostFlowPositions
import DataGoalStack

/-! A single borrowed slice enters a local activation. No observation
    is consumed, and both the tape and the caller's store are preserved. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem directAction [Goal.Meaning] {p : Schema.Program} {g : Func} {m : Calls.State}
    {j dst : Nat} {q : Schema.Place} {obs : Machine.Obs}
    (fn : p.fns[j]? = some g) (body : g.body.isSome = true)
    (ordinary : g.intrinsic = none) (params : g.params = [⟨0,.Ref⟩]) (slice : Calls.elems p g 0 = true)
    (w : Effects.World) (rs : Machine.Tape obs) :
    (∃ why, Machine.perform p ⟨m,w,rs⟩ (.Call (some dst) (.Fn j) [.Shared q] []) = .error why ∧
        ¬Static.Named why) ∨
      ∃ v, Full.view m.live.store q true = some v ∧ v.live = true ∧ 0 < m.room ∧
        Machine.perform p ⟨m,w,rs⟩ (.Call (some dst) (.Fn j) [.Shared q] []) =
          .ok {data := ⟨⟨⟨j,Goal.loaded g [v],[0],[],some dst⟩,m.input,m.live::m.saved,m.room-1⟩,w,rs⟩} := by
  simp only [Machine.perform,Machine.marked,fn,Option.bind_some,ordinary,Bool.false_eq_true,ite_false]
  cases ran : Calls.perform p m (.Call (some dst) (.Fn j) [.Shared q] []) with
  | error e => exact .inl ⟨e,rfl,Goal.callBad fn body ran⟩
  | ok d =>
    obtain ⟨room,vs,looks,back,t,given,_,rfl⟩ := Goal.callResult fn body ran
    have live := (Goal.lentLive given).2
    simp only [params,Calls.lend,Calls.pass,slice,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at given
    obtain ⟨_,_,_,_,⟨v,read,rfl,rfl,rfl,rfl⟩,_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := given
    exact .inr ⟨v,read,live _ (.head _),room,rfl⟩

#print axioms directAction
end Makoto.S1.HostLive.StaticFlow.Sequence
