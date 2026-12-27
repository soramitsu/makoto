import HostNestedApply
import HostNestedLoan

/-! A nested function may call an ordinary host wrapper with a mutable
    buffer. The wrapper's world is passed back to the suspended body. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {slots : List Nat} {i j N H : Nat}
  {f g entry : Func} {b : Raw.Budget} {root : Origin} {obs : Machine.Obs}
  {input : Calls.Oracle} {w : Effects.World} {code body : Block}
  {I J : Continue Window} {Q : Machine.Goal Window} {allow : Policy}

theorem borrowed {h : Wrapper.Head} {rows : List Obligation}
    (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (params : f.params = []) (agree : HostQuestions.Fixed.Agrees p obs)
    (ready : plan p (byMutable j) code = true)
    (start : Goal.Requires p f [] → Wrapper.Pending p f [] code (Goal.loaded f []) (fun _ => False))
    (fn : p.fns[j]? = some g) (plain : g.intrinsic = none)
    (modes : g.params = [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩])
    (slices : ∀ l, l < 4 → ∃ d, g.locals[l]? = some d ∧ d.ty = .Slice (.Int .U8))
    (block : g.body = some h.body) (recognized : Wrapper.recognize p h.body = some h)
    (away : 4 ≤ h.dst)
    (made : HostQuestions.walk p g none = some rows) (valid : Wrapper.AllGoals p rows) :
    Callee p slots i f code b obs (allowance 2 code) := by
  apply build selected idx params agree ready start
  intro root entry H Q I
  refine ⟨_,?_,loanEdge selected idx fn plain modes slices block⟩
  refine ⟨fun _ _ _ h => .inl h,?_,?_⟩
  · rintro _ _ _ (before | active)
    · exact .inl before
    · exact .inr active.early
  · rintro c m w inv (before | active) fresh rs
    · exact .inl before
    · exact .inr (Lent.step selected fn block (Wrapper.parts recognized).2.1
        (by rw [modes]; exact away) made valid agree inv active fresh rs)

#print axioms borrowed
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
