import GateEntryState

/-! Data and control effects of Gate's entry after draw returns. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

variable {s t : Store} {k : StmtKind} {adv : Raw.Advice}

private theorem localStep (m : Main p f h mp) (simple : direct k = true)
    (eff : Raw.Full.perform h s k = .ok {data := t,advice := adv}) :
    Calls.perform p (state s) k = .ok {data := state t,advice := adv} := by
  have free : ((Calls.touched k).all fun l => !((state s).live.views.contains l)) = true := by
    simp [state]
  unfold Calls.perform
  rw [free]
  simp only [state,m.main,must,require,ite_true,bind,Except.bind]
  cases k <;> try contradiction
  all_goals simp only [Calls.inside,eff]; rfl

theorem save (m : Main p f h mp) :
    Calls.perform p (state (received x)) (.Let 1 (.Use (.Copy 0))) =
      .ok {data := state (copied x)} := by
  refine localStep m rfl ?_
  have op := copy (s := received x) (i := 0) rfl (numberLive x .U8) (numberFree x .U8)
  have set : Raw.Full.assign (received x) ⟨1,[]⟩ (number x .U8) = some (copied x) := by
    simp [Raw.Full.assign,received,copied,locate,resolve,Raw.Full.get,Raw.Full.patch,
      Store.replace,guard,empty,Raw.Full.Value.owners,Kind.owns]
  rw [Raw.Full.perform,compute,op]
  simp only [bind,Except.bind,must,pure,Except.pure,set]

theorem console {i : Nat} {xs : List Arg} {bs : List Nat} (m : Main p f h mp)
    (site : Calls.printSite p none i xs [] = some (.literal bs)) :
    Calls.perform p (state s) (.Call none (.Fn i) xs []) = .ok {data := state s} ∧
    Raw.invoke p {} i false = .next := by
  obtain ⟨fn,idx,out⟩ := Option.bind_eq_some_iff.mp site
  obtain ⟨body,op⟩ := Calls.outputBody out
  constructor
  · unfold Calls.perform
    simp [state,m.main,must,bind,Except.bind,require]
    change Calls.reach p (state s) none i xs [] = _
    simp only [Calls.reach,idx,must,bind,Except.bind,op,out]
    rfl
  · simp [Raw.invoke,idx,body]

theorem compare (m : Main p f h mp) (lo : 1 ≤ x) :
    Calls.perform p (state (copied x)) testByte = .ok {data := state (tested x)} := by
  have eq : Raw.Full.binary .Ne (number x .U8) (number 0 .U8) = .ok (bit true) := by
    simp [Raw.Full.binary,require,number,Raw.Full.Value.kind,kin,Raw.Full.Value.owners,
      Kind.owns,same,sameAll,show x ≠ 0 by omega] <;> rfl
  have op := copy (s := copied x) (i := 1) rfl (numberLive x .U8) (numberFree x .U8)
  have z : readOperand (copied x) (.Const (.Int "0" .U8)) =
      some (number 0 .U8,copied x) := by cbv
  have set : Raw.Full.assign (copied x) ⟨2,[]⟩ (bit true) = some (tested x) := by
    simp [Raw.Full.assign,copied,tested,locate,resolve,Raw.Full.get,Raw.Full.patch,
      Store.replace,guard,empty,Raw.Full.Value.owners,Kind.owns]
  refine localStep m rfl ?_
  rw [testByte,Raw.Full.perform,compute,op]
  simp only [bind,Except.bind,must,pure,Except.pure,z,eq,set]

theorem choose (m : Main p f h mp) :
    Calls.perform p (state (tested x)) (.If (.Copy 2) (yes mp) (no mp)) =
      .ok {data := state (tested x), advice := {condition := true}} :=
  localStep m rfl (decideAt _ _ _ rfl)

theorem status (m : Main p f h mp) :
    Calls.perform p (state (tested x)) zero = .ok {data := state (finished x)} := by
  have set : Raw.Full.assign (tested x) ⟨3,[]⟩ (number 0 .U8) = some (finished x) := by
    simp [Raw.Full.assign,tested,finished,locate,resolve,Raw.Full.get,Raw.Full.patch,
      Store.replace,guard,empty,Raw.Full.Value.owners,Kind.owns]
  have val : compute (tested x) (.Use (.Const (.Int "0" .U8))) =
      .ok (number 0 .U8,tested x) := by cbv
  refine localStep m rfl ?_
  rw [zero,Raw.Full.perform,val]
  simp only [bind,Except.bind,must,set]
  rfl

theorem leave (m : Main p f h mp) :
    Calls.perform p (state (finished x)) (.Return (some (.Copy 3))) =
      .ok {data := state (finished x),result := some (number 0 .U8)} ∧
    Calls.finish p (state (finished x)) (number 0 .U8) = true := by
  have op := copy (s := finished x) (i := 3) rfl (numberLive 0 .U8) (numberFree 0 .U8)
  constructor
  · simp only [Calls.perform,state,m.main,must,bind,Except.bind,op]
    rfl
  · simp [Calls.finish,state,m.main,m.ret,Calls.seen,finished]
    rfl

end Makoto.S1.GateRaw.Entry
