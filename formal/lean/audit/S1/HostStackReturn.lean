import HostReturnValue
import HostStackCall

/-! Restore all exclusive arguments before placing the result in
    the caller's destination. The suspended caller supplies a proof for
    every complete answer with the original slice lengths. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {allows : Nat → Bool} {p : Schema.Program} {f g : Func} {st u : St} {m : Calls.State} {obs : Machine.Obs}
  {arg : Option Schema.Operand} {o : Static.Out} {up : Calls.Act} {rest : List Calls.Act}

theorem stackReturn {L : Nat → Nat} (good : Calls.declared p f = true)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m) (standing : Calls.Stands p f m.live)
    (saved : m.saved = up::rest) (long : Calls.Sized p f L m.live.store)
    (quiet : Calls.gentle f (.Return arg) = true) (ok : action p f allows (.Return arg) st = some o)
    (tickets : TicketTypes g up.store) (resume : Calls.Waits p g f L up m.live.back m.live.dst u)
    (parent : Calls.Stands p g up) (closed : Static.Closed p g)
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ store, Machine.perform p ⟨m,w,rs⟩ (.Return arg) =
      .ok {data := ⟨⟨{up with store},m.input,rest,m.room+1⟩,w,rs⟩} ∧
      Calls.Fixed p g up.store store ∧
      StaticSite.Frame p g (Calls.viewsOf g) u ⟨{up with store},m.input,rest,m.room+1⟩ := by
  obtain ⟨out,v,e,run,value,model,_,fixed,free⟩ := returnValue live quiet ok
  obtain ⟨enough,ty,_⟩ := Calls.declaredParts good
  have ready := Calls.leaves enough model (long.fixed fixed) free standing.back
  obtain ⟨outs,t,got,fine,none⟩ := Calls.collects ready
  obtain ⟨home,stored,homeModel,kept⟩ := resume outs v fine value
  let store := {home with retired := t.retired ++ home.retired}
  have restored : Static.Models p g u store := Static.retire homeModel
  refine ⟨store,?_,kept,⟨parent.fn,parent.views,?_,restored,(show TicketTypes g home from tickets.resumed stored)⟩⟩
  · have answer : Calls.answer p m out v =
        .ok {data := ⟨{up with store},m.input,rest,m.room+1⟩} := by
      simp only [Calls.answer,saved,bindOk,mustOk,reqOk,pureOk,Prod.exists,standing.views]
      exact ⟨f,standing.fn,outs,t,got,(),by simp [none,hasLive value,hasFits ty.ret value],
        home,stored,rfl⟩
    simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,run,answer]
    rfl
  · have prior := live.shape
    simp only [Calls.shape,Calls.State.acts,saved,List.all_cons,parent.fn,Bool.and_eq_true] at prior ⊢
    exact ⟨Static.shaped closed restored,prior.2.2⟩

#print axioms stackReturn
end Makoto.S1.HostLive.StaticFlow
