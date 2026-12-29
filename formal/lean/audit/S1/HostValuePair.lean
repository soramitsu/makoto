import HostValueJoin

/-! A two-value direct call threads the post-read store through the
    second argument and resumes from the store left by both reads. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Goal
set_option autoImplicit false

theorem valuePair [Meaning] {p : Schema.Program} {f g : Func} {dst i site : Nat}
    {sp : Schema.Span} {args : List Full.Value} {tail : Block} {s t t' : Store}
    {R : Store → Prop} {x y : Full.Value} {a b : Schema.Operand}
    (left : Pending p f args
      (⟨.Call (some dst) (.Fn i) [.Value a,.Value b] [],site,sp⟩::tail) s R)
    (atSlot : p.fns[i]? = some g) (ordinary : g.intrinsic = none)
    (params : g.params = [⟨0,.Value⟩,⟨1,.Value⟩])
    (read₀ : Full.readOperand s a = some (x,t))
    (read₁ : Full.readOperand t b = some (y,t')) :
    Goal.Requires p g [x,y] ∧ ∀ v r u, Static.Has p false g.ret v →
      Goal.Promises p g [x,y] r v → Goal.Delivered [] t' r (some dst) v u →
      Full.typed p f u = true → Pending p f args tail u R := by
  have given : Calls.lend p (Calls.elems p g) s 0 g.params [.Value a,.Value b] =
      some ([x,y],[],[],t') := by simp [params,Calls.lend,Calls.pass,read₀,read₁]
  obtain ⟨pre,after⟩ := standardCall left atSlot ordinary rfl given
  have noMut : ∀ j, exclusive g j = false := by
    intro j
    match j with
    | 0 | 1 | _+2 => simp [exclusive,params]
  exact ⟨pre,fun v r u value =>
    after v r u value (by simp [Complete,noMut]) (by simp [Spans,noMut])⟩

#print axioms valuePair
end Makoto.S1.HostLive.StaticFlow.Wrapper
