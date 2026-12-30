import HostValueJoin
import HostTimedValues

/-! Arbitrary lists of by-value arguments. Moves consume their source
    before the next operand is read. Resume from that exact post-read
    store when the callee returns. No exclusive target is created. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Branches
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {dst i site : Nat}
    {sp : Schema.Span} {args vs : List Full.Value} {tail : Block} {s t : Store}
    {R : Store → Prop} {xs : List Arg} {os : List Schema.Operand}

theorem standard (values : Calls.operandsOf xs = some os) :
    xs.all Wrapper.standardArg = true := by
  induction xs generalizing os with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp only [Calls.operandsOf] at values <;> try contradiction
    obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp values
    exact Bool.and_eq_true_iff.mpr ⟨rfl,ih read⟩

theorem free (modes : ∀ q ∈ g.params, q.mode = .Value) (k : Nat) :
    Goal.exclusive g k = false := by
  unfold Goal.exclusive
  cases idx : g.params[k]? with
  | none => rfl
  | some arg => simp [modes arg (List.mem_of_getElem? idx)]

theorem delivery [Meaning] (left : Wrapper.Pending p f args
      (⟨.Call (some dst) (.Fn i) xs [],site,sp⟩::tail) s R)
    (atSlot : p.fns[i]? = some g) (ordinary : g.intrinsic = none)
    (modes : ∀ q ∈ g.params, q.mode = .Value)
    (values : Calls.operandsOf xs = some os) (len : g.params.length = os.length)
    (read : Full.readAll s os = some (vs,t)) :
    Goal.Requires p g vs ∧ ∀ v r u, Static.Has p false g.ret v →
      Goal.Promises p g vs r v → Goal.Delivered [] t r (some dst) v u →
      Full.typed p f u = true → Wrapper.Pending p f args tail u R := by
  have given : Calls.lend p (Calls.elems p g) s 0 g.params xs = some (vs,[],[],t) := by
    rw [Calls.lendValues values modes len,read]
    rfl
  obtain ⟨pre,next⟩ := Wrapper.standardCall left atSlot ordinary (standard values) given
  exact ⟨pre,fun v r u value => next v r u value
    (by simp [Complete,free modes]) (by simp [Spans,free modes])⟩

#print axioms standard
#print axioms free
#print axioms delivery
end Makoto.S1.HostLive.StaticFlow.Sequence.Branches
