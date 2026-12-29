import HostFlowPositions

/-! Select through the ordinary view check, then enter the selected arm.
    Reading, moving, binding and retiring the scrutinee all belong to
    the same step. No host or console observation is consumed. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {p : Schema.Program} {i : Nat} {o : Schema.Operand} {as : List SwitchArm}

theorem switchAction {f : Func} {obs : Machine.Obs}
    (idx : p.fns[i]? = some f)
    (s : Store) (b : Raw.Budget) (input : Calls.Oracle)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ (.Switch o as) = .error .invalid ∨
      ∃ d : Full.Change, Full.select s o (as.map (·.pattern)) = .ok d ∧
        d.advice = {arm := d.advice.arm} ∧ d.result = none ∧
        Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ (.Switch o as) =
          .ok {data := ⟨Calls.boot f i d.data b input,w,rs⟩,advice := d.advice} := by
  simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,Calls.perform,
    Calls.boot,idx,Calls.inside,Full.perform]
  cases allow : ((Calls.touched (.Switch o as)).all fun l => !(Calls.viewsOf f).contains l) with
  | false => exact .inl rfl
  | true =>
    cases ran : Full.select s o (as.map (·.pattern)) with
    | error e =>
      have := Full.selectInvalid ran
      subst e
      exact .inl rfl
    | ok d =>
      simp only [Full.select,bindOk,mustOk,pureOk,Prod.exists] at ran
      obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := ran
      exact .inr ⟨_,rfl,rfl,rfl,rfl⟩

theorem switchDispatch {x next : Window} {site n j : Nat} {sp : Schema.Span}
    {b : Raw.Budget} {spine : Raw.Spine Window} {a : SwitchArm}
    (found : machine.fetch x = some (⟨.Switch o as,site,sp⟩,next))
    (fresh : spent machine b (pos i x n spine) = false)
    (here : as[j]? = some a) :
    (Raw.step machine p b {arm := j} (pos i x n spine)).state =
      pos i (machine.start a.body) (n+1) (.block next :: spine) := by
  have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
  simp [pos,Raw.step,Raw.dispatch,found,Raw.fetch,Raw.locking,enough,Raw.plan,
    here,Raw.act,Raw.moving,Raw.Config.set]

end Makoto.S1.HostLive.StaticFlow.Sequence
