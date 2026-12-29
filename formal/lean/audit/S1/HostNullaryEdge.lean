import HostValueJoin
import HostFlowSequence

/-! An ordinary call with no arguments. No restriction on the effects
    of the called body is needed at the symbolic call site. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Sequence

def byNullary (slot : Nat) : Policy
  | j,[] => decide (j = slot)
  | _,_ => false

theorem nullary {slot j : Nat} {xs : List Arg} (ok : byNullary slot j xs = true) :
    j = slot ∧ xs = [] := by
  cases xs <;> simp_all [byNullary]

theorem nullaryBoot {p : Schema.Program} {g : Func} {allows : Nat → Bool}
    {j : Nat} {code : Block} {b : Raw.Budget}
    (accepted : accepts p g allows = true) (fn : p.fns[j]? = some g)
    (params : g.params = []) (body : g.body = some code)
    (depth : 0 < b.depth) (input : Calls.Oracle) :
    Calls.prepare p g [] = some (Goal.loaded g []) ∧
    Inv allows ⟨g,[]⟩ p b ⟨Raw.start machine j code,[],0⟩
      (Calls.boot g j (Goal.loaded g []) b input) := by
  have good : Static.Admissible p g [] := ⟨by simp [params],by simp,by simp,by simp⟩
  obtain ⟨s,_,code',prep,inv,_⟩ := entry accepted fn good depth input
  rw [body] at code'
  cases code'
  have eq : s = Goal.loaded g [] := (Calls.prepared prep).1
  rw [eq] at prep inv
  exact ⟨prep,inv⟩

end Sequence

theorem Wrapper.nullaryCall [Meaning] {p : Schema.Program} {f g : Func}
    {dst i site : Nat} {sp : Schema.Span} {args : List Full.Value} {tail : Block}
    {s : Store} {R : Store → Prop}
    (left : Pending p f args
      (⟨.Call (some dst) (.Fn i) [] [],site,sp⟩::tail) s R)
    (atSlot : p.fns[i]? = some g) (ordinary : g.intrinsic = none)
    (params : g.params = []) :
    Goal.Requires p g [] ∧ ∀ v r u, Static.Has p false g.ret v →
      Goal.Promises p g [] r v → Goal.Delivered [] s r (some dst) v u →
      Full.typed p f u = true → Pending p f args tail u R := by
  have given : Calls.lend p (Calls.elems p g) s 0 g.params [] =
      some ([],[],[],s) := by rw [params]; rfl
  obtain ⟨pre,after⟩ := standardCall left atSlot ordinary rfl given
  have noMut : ∀ j, exclusive g j = false := by simp [exclusive,params]
  exact ⟨pre,fun v r u value =>
    after v r u value (by simp [Complete,noMut]) (by simp [Spans,noMut])⟩

end Makoto.S1.HostLive.StaticFlow
