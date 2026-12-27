import HostStaticFlow
import HostStaticLocal

/-! Both kinds of return use the same checked operand. Before answering
    the suspended caller, the callee still has a modeled local store and
    correctly typed ticket destinations. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {allows : Nat → Bool} {p : Schema.Program} {f : Func} {st : St} {m : Calls.State}
  {arg : Option Schema.Operand} {o : Static.Out}

theorem returnValue (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (quiet : Calls.gentle f (.Return arg) = true) (ok : action p f allows (.Return arg) st = some o) :
    ∃ t v u, Calls.perform p m (.Return arg) = Calls.answer p m t v ∧
      Has p false f.ret v ∧ Models p f u t ∧ TicketTypes f t ∧ Calls.Fixed p f m.live.store t ∧
      Calls.leave p f u = true := by
  have safe : ((Calls.touched (.Return arg)).all fun l => !m.live.views.contains l) = true := by
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp quiet).1
  cases arg with
  | none =>
    simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
    obtain ⟨_,⟨unit',free⟩,_⟩ := ok
    refine ⟨m.live.store,Full.unit,st,?_,by rw [unit']; exact .unit,live.model,live.tickets,fun _ _ _ _ => .refl,free⟩
    simp only [Calls.perform,live.active,must,safe,require,if_true]
    rfl
  | some operand =>
    simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists] at ok
    obtain ⟨_,u,got,_,⟨rfl,_,free⟩,_⟩ := ok
    obtain ⟨v,t,read,value,model⟩ := operandOk live.model got
    refine ⟨t,v,u,?_,value,model,live.tickets.read read,fun _ _ _ _ => Calls.operandStays read,free⟩
    simp only [Calls.perform,live.active,must,safe,require,if_true,read]
    rfl

#print axioms returnValue
end Makoto.S1.HostLive.StaticFlow
