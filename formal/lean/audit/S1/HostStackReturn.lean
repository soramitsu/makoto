import HostReturnValue

/-! Return to a suspended activation when the callee has no exclusive
    loans. The suspended caller supplies the destination proof for any
    well-typed answer. The actual return appends its retirement records
    and restores one unit of call depth. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {allows : Nat → Bool} {p : Schema.Program} {f g : Func} {st u : St} {m : Calls.State} {obs : Machine.Obs}
  {arg : Option Schema.Operand} {o : Static.Out} {up : Calls.Act} {rest : List Calls.Act}

theorem stackReturn (good : Calls.declared p f = true)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m) (standing : Calls.Stands p f m.live)
    (saved : m.saved = up::rest) (back : m.live.back = [])
    (quiet : Calls.gentle f (.Return arg) = true) (ok : action p f allows (.Return arg) st = some o)
    (resume : ∀ v, Static.Has p false f.ret v → ∃ t, Calls.resume up m.live.dst [] v = some t ∧
      Static.Models p g u t ∧ TicketTypes g t)
    (parent : Calls.Stands p g up) (closed : Static.Closed p g)
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ store, Machine.perform p ⟨m,w,rs⟩ (.Return arg) =
      .ok {data := ⟨⟨{up with store},m.input,rest,m.room+1⟩,w,rs⟩} ∧
      StaticSite.Frame p g (Calls.viewsOf g) u ⟨{up with store},m.input,rest,m.room+1⟩ := by
  obtain ⟨out,v,e,run,value,model,_,free⟩ := returnValue live quiet ok
  obtain ⟨enough,ty,_⟩ := Calls.declaredParts good
  have ready := Calls.leaves enough model Calls.sizedOwn free standing.back
  obtain ⟨outs,t,got,_,none⟩ := Calls.collects ready
  simp only [back,Calls.collect,Option.some.injEq,Prod.mk.injEq] at got
  obtain ⟨rfl,rfl⟩ := got
  obtain ⟨home,stored,homeModel,tickets⟩ := resume v value
  let store := {home with retired := out.retired ++ home.retired}
  have restored : Static.Models p g u store := Static.retire homeModel
  refine ⟨store,?_,⟨parent.fn,parent.views,?_,restored,tickets⟩⟩
  · have answer : Calls.answer p m out v =
        .ok {data := ⟨{up with store},m.input,rest,m.room+1⟩} := by
      simp only [Calls.answer,saved,bindOk,mustOk,reqOk,pureOk,Prod.exists,standing.views,back]
      exact ⟨f,standing.fn,[],out,rfl,(),by simp [none,hasLive value,hasFits ty.ret value],
        home,stored,rfl⟩
    simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,run,answer]
    rfl
  · have prior := live.shape
    simp only [Calls.shape,Calls.State.acts,saved,List.all_cons,parent.fn,Bool.and_eq_true] at prior ⊢
    exact ⟨Static.shaped closed restored,prior.2.2⟩

#print axioms stackReturn
end Makoto.S1.HostLive.StaticFlow
