import HostNullaryStep

/-! Restore the waiting frame on a nested return. The host world passed
    to the continuation is the one at the end of the called body. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable [Meaning] {p : Schema.Program} {f g : Func} {b : Raw.Budget}
  {m : Calls.State} {c : Raw.Config Window} {x next : Window}
  {spine : Raw.Spine Window} {site dst : Nat} {sp : Schema.Span}
  {obs : Machine.Obs} {w : Effects.World} {I : Continue Window}
  {Q : Machine.Goal Window} {o : Option Schema.Operand}
  {up : Calls.Act} {rest : List Calls.Act}
  {caller : Raw.Frame Window} {cs : List (Raw.Frame Window)}
  {root : Origin} {slots : List Nat}

private theorem delivered {v : Full.Value} {u r : Store}
    (put : Calls.resume up (some dst) [] v = some u) :
    Goal.Delivered [] up.store r (some dst) v {u with retired := r.retired ++ u.retired} := by
  simp only [Calls.resume,Calls.restore,Calls.result,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Static.guarded] at put
  obtain ⟨_,_,put⟩ := put
  exact ⟨up.views,up.store,rfl,u,(Goal.assignSlot put).2,rfl⟩

private theorem answered {r : Store} {v : Full.Value}
    (fn : p.fns[m.live.fid]? = some g)
    (saved : m.saved = up::rest) (back : m.live.back = []) (dest : m.live.dst = some dst) :
    Calls.answer p m r v = .error .invalid ∨
    ∃ u, Static.Has p false g.ret v ∧ Goal.Delivered [] up.store r (some dst) v u ∧
      Calls.answer p m r v = .ok {data := ⟨{up with store := u},m.input,rest,m.room+1⟩} := by
  by_cases good : ((Calls.seen m.live.views 0 r.locals).isEmpty && v.live &&
      fits p false 64 g.ret v) = true
  · cases put : Calls.resume up (some dst) [] v with
    | none =>
      left
      simp [Calls.answer,saved,fn,back,Calls.collect,Full.must,Full.require,good,dest,
        put,Bind.bind,Except.bind]
    | some u =>
      refine .inr ⟨_,Static.fitsHas (Bool.and_eq_true_iff.mp good).2,delivered put,?_⟩
      simp only [Calls.answer,saved,back,dest,bindOk,mustOk,reqOk,pureOk,Prod.exists]
      exact ⟨g,fn,[],r,rfl,(),good,u,put,rfl⟩
  · left
    simp only [Calls.answer,saved,fn,back,Calls.collect,Full.must,Full.require,good,
      Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind]

private theorem returning
    (fn : p.fns[m.live.fid]? = some g)
    (saved : m.saved = up::rest) (back : m.live.back = []) (dest : m.live.dst = some dst) :
    Calls.perform p m (.Return o) = .error .invalid ∨
    ∃ v r u, Wrapper.returned m.live.store o = some (v,r) ∧
      Static.Has p false g.ret v ∧ Goal.Delivered [] up.store r (some dst) v u ∧
      Calls.perform p m (.Return o) =
        .ok {data := ⟨{up with store := u},m.input,rest,m.room+1⟩} := by
  by_cases valid : ((Calls.touched (.Return o)).all fun l => !m.live.views.contains l) = true
  · have step : Calls.perform p m (.Return o) =
        match Wrapper.returned m.live.store o with
        | none => .error .invalid
        | some (v,r) => Calls.answer p m r v := by
      cases o with
      | none =>
        simp only [Calls.perform,fn,valid,Full.must,Full.require,Wrapper.returned,
          ↓reduceIte,Bind.bind,Except.bind]
        rfl
      | some a =>
        cases read : Full.readOperand m.live.store a with
        | none =>
          simp only [Calls.perform,fn,valid,Full.must,Full.require,Wrapper.returned,read,
            ↓reduceIte,Bind.bind,Except.bind]
        | some pair =>
          obtain ⟨v,r⟩ := pair
          simp only [Calls.perform,fn,valid,Full.must,Full.require,Wrapper.returned,read,
            ↓reduceIte,Bind.bind,Except.bind]
    rw [step]
    cases read : Wrapper.returned m.live.store o with
    | none => exact Or.inl rfl
    | some pair =>
      obtain ⟨v,r⟩ := pair
      rcases answered (r := r) (v := v) fn saved back dest with bad | ⟨u,has,given,home⟩
      · exact .inl bad
      exact .inr ⟨v,r,u,rfl,has,given,home⟩
  · left
    simp only [Calls.perform,fn,valid,Full.must,Full.require,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind]

theorem nullaryReturn (selected : selection p slots = true)
    (inv : Inv slots.contains root p b c m)
    (fn : p.fns[m.live.fid]? = some g)
    (frames : c.saved = caller::cs) (saved : m.saved = up::rest)
    (back : m.live.back = []) (dest : m.live.dst = some dst)
    (top : c.live.stack = .block x :: spine)
    (found : machine.fetch x = some (⟨.Return o,site,sp⟩,next))
    (fresh : spent machine b c = false) (rs : Machine.Tape obs)
    (resume : ∀ v r u, Wrapper.returned m.live.store o = some (v,r) →
      Static.Has p false g.ret v → Goal.Delivered [] up.store r (some dst) v u →
      Calls.shape p ⟨{up with store := u},m.input,rest,m.room+1⟩ = true →
      I ⟨caller,cs,c.ticks+1⟩ ⟨{up with store := u},m.input,rest,m.room+1⟩ w) :
    localGoal p b Q I c
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack) := by
  have progress := advance (f := f) (closedCalls selected) inv fresh w rs
  simp only [top,effectAt,found,Machine.engine,Machine.perform,Machine.marked,
    Bool.false_eq_true,ite_false] at progress ⊢
  rcases returning (o := o) fn saved back dest with bad | ⟨v,r,u,read,has,given,run⟩
  · rw [bad]
    exact fun named => named.1 rfl
  rw [run] at progress ⊢
  have returned : (Raw.step machine p b {} c).state = ⟨caller,cs,c.ticks+1⟩ := by
    rw [Static.fetched' top found (Goal.ticking fresh top found) rfl]
    simp only [Raw.plan,Bool.false_eq_true,if_false,Raw.act,frames]
  simp only [Machine.ordinary,localGoal,returned]
  exact resume v r u read has given progress.1

end Makoto.S1.HostLive.StaticFlow.Sequence
