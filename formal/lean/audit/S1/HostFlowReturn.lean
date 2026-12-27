import HostStaticFlow
import HostStaticLocal

/-! Checked returns at the bottom of a host-enabled activation stack.
    All exclusive parameters remain live and typed. The bottom finish
    check does not compare their lengths with a suspended caller. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f : Func} {st : St} {m : Calls.State} {obs : Machine.Obs}
  {arg : Option Schema.Operand} {o : Static.Out} {t : Store} {v : Full.Value}

private theorem bottom (good : function p f = true) (standing : Calls.Stands p f m.live)
    (alone : m.saved = []) (models : Models p f st t) (free : Calls.leave p f st = true)
    (value : Has p false f.ret v) : Calls.finish p (Machine.put m t) v = true := by
  obtain ⟨enough,closed,_,_⟩ := functionParts good
  have ready := Calls.leaves enough models Calls.sizedOwn free standing.back
  have ids : Calls.seen (m.live.views ++ m.live.back.map (·.1)) 0 t.locals = [] :=
    Calls.seenNone fun i x atSlot far => by
      simp only [Nat.zero_add,List.mem_append,not_or,standing.views] at far
      exact ready.clear i x far.1 far.2 atSlot
  have intact : (m.live.back.all fun x => Calls.intact p f t x.1) = true := by
    refine List.all_eq_true.mpr fun ⟨j,q⟩ member => ?_
    obtain ⟨_,x,d,atSlot,decl,typed,_⟩ := ready.whole j q member
    simp [Calls.intact,atSlot,decl,hasLive typed,slotFits (closed.locals j d decl) typed]
  simp only [Calls.finish,Machine.put,alone,ids,hasLive value,standing.fn,hasFits closed.ret value,
    intact,List.isEmpty_nil,Bool.and_self]

theorem returnStep (good : function p f = true)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m) (standing : Calls.Stands p f m.live)
    (alone : m.saved = []) (quiet : Calls.gentle f (.Return arg) = true)
    (ok : action p f (.Return arg) st = some o) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ out v, Machine.perform p ⟨m,w,rs⟩ (.Return arg) =
      .ok {data := ⟨Machine.put m out,w,rs⟩,result := some v} ∧
      Calls.shape p (Machine.put m out) = true ∧ Calls.finish p (Machine.put m out) v = true := by
  have safe : ((Calls.touched (.Return arg)).all fun l => !m.live.views.contains l) = true := by
    rw [standing.views]
    exact (Bool.and_eq_true_iff.mp quiet).1
  have returned : ∃ t v u, Calls.perform p m (.Return arg) = Calls.answer p m t v ∧
      Has p false f.ret v ∧ Models p f u t ∧ TicketTypes f t ∧ Calls.leave p f u = true := by
    cases arg with
    | none =>
      simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
      obtain ⟨_,⟨unit',free⟩,_⟩ := ok
      refine ⟨m.live.store,Full.unit,st,?_,by rw [unit']; exact .unit,live.model,live.tickets,free⟩
      simp only [Calls.perform,standing.fn,must,safe,require,if_true]
      rfl
    | some operand =>
      simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists] at ok
      obtain ⟨_,u,got,_,⟨rfl,_,free⟩,_⟩ := ok
      obtain ⟨v,t,read,value,model⟩ := operandOk live.model got
      refine ⟨t,v,u,?_,value,model,live.tickets.read read,free⟩
      simp only [Calls.perform,standing.fn,must,safe,require,if_true,read]
      rfl
  obtain ⟨out,v,u,run,value,model,types,free⟩ := returned
  have frame := live.put (functionParts good).2.1 model types
  refine ⟨out,v,?_,frame.shape,bottom good standing alone model free value⟩
  simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,run,Calls.answer,Machine.put,alone]
  rfl

#print axioms returnStep
end Makoto.S1.HostLive.StaticFlow
