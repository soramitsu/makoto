import HostReturnValue
import HostFlowState

/-! Checked returns at the bottom of a host-enabled activation stack.
    All exclusive parameters remain live and typed. Each exclusively
    lent slice returns with its original number of elements. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {root : Origin} {allows : Nat → Bool} {p : Schema.Program} {f : Func} {st : St} {m : Calls.State} {obs : Machine.Obs}
  {arg : Option Schema.Operand} {o : Static.Out} {t : Store} {v : Full.Value}

private theorem bottom (start : root.fn = f)
    (long : Calls.Sized p f (Calls.sizes root.args) t) (good : Calls.declared p f = true) (standing : Calls.Stands p f m.live)
    (alone : m.saved = []) (models : Models p f st t) (free : Calls.leave p f st = true)
    (value : Has p false f.ret v) : Calls.finish p (Machine.put m t) v = true ∧ root.lengths p (Machine.put m t) := by
  obtain ⟨enough,closed,_⟩ := Calls.declaredParts good
  have ready := Calls.leaves enough models long free standing.back
  have ids : Calls.seen (m.live.views ++ m.live.back.map (·.1)) 0 t.locals = [] :=
    Calls.seenNone fun i x atSlot far => by
      simp only [Nat.zero_add,List.mem_append,not_or,standing.views] at far
      exact ready.clear i x far.1 far.2 atSlot
  have intact : (m.live.back.all fun x => Calls.intact p f t x.1) = true := by
    refine List.all_eq_true.mpr fun ⟨j,q⟩ member => ?_
    obtain ⟨_,x,d,atSlot,decl,typed,_⟩ := ready.whole j q member
    simp [Calls.intact,atSlot,decl,hasLive typed,slotFits (closed.locals j d decl) typed]
  constructor
  · simp only [Calls.finish,Machine.put,alone,ids,hasLive value,standing.fn,hasFits closed.ret value,
      intact,List.isEmpty_nil,Bool.and_self]
  · unfold Origin.lengths
    rw [start]
    intro k inside d decl slice
    rw [← standing.back] at inside
    obtain ⟨⟨k,q⟩,within,rfl⟩ := List.mem_map.mp inside
    obtain ⟨_,x,d',atSlot,decl',_,len⟩ := ready.whole k q within
    rw [decl] at decl'
    cases decl'
    exact ⟨x,atSlot,len slice⟩

theorem declaredReturn (start : root.fn = f) (long : Calls.Sized p f (Calls.sizes root.args) m.live.store)
    (good : Calls.declared p f = true)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m) (standing : Calls.Stands p f m.live)
    (alone : m.saved = []) (quiet : Calls.gentle f (.Return arg) = true)
    (ok : action p f allows (.Return arg) st = some o) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ out v, Machine.perform p ⟨m,w,rs⟩ (.Return arg) =
      .ok {data := ⟨Machine.put m out,w,rs⟩,result := some v} ∧
      Calls.shape p (Machine.put m out) = true ∧ Calls.finish p (Machine.put m out) v = true ∧
      root.lengths p (Machine.put m out) := by
  obtain ⟨out,v,u,run,value,model,types,fixed,free⟩ := returnValue live quiet ok
  have frame := live.put (Calls.declaredParts good).2.1 model types
  refine ⟨out,v,?_,frame.shape,bottom start (long.fixed fixed) good standing alone model free value⟩
  simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,run,Calls.answer,Machine.put,alone]
  rfl

theorem returnStep (start : root.fn = f) (long : Calls.Sized p f (Calls.sizes root.args) m.live.store)
    (good : accepts p f allows = true)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m) (standing : Calls.Stands p f m.live)
    (alone : m.saved = []) (quiet : Calls.gentle f (.Return arg) = true)
    (ok : action p f allows (.Return arg) st = some o) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ out v, Machine.perform p ⟨m,w,rs⟩ (.Return arg) =
      .ok {data := ⟨Machine.put m out,w,rs⟩,result := some v} ∧
      Calls.shape p (Machine.put m out) = true ∧ Calls.finish p (Machine.put m out) v = true ∧
      root.lengths p (Machine.put m out) :=
  declaredReturn start long (Bool.and_eq_true_iff.mp good).1 live standing alone quiet ok w rs

#print axioms returnStep
end Makoto.S1.HostLive.StaticFlow
