import HostHeapForkArms

/-! Recover the chosen index from the actual match on the store. Verify
    every binding, the returned tickets and the common continuation. -/
namespace Makoto.S1.HostReserve.StaticBox.Fork
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Across (Scan)

def Sound (p : Schema.Program) (visit : Scan) :=
  ∀ {f st code u a}, visit f st code = some (u,a) →
    Runs p f st code u a ∧ a.draws ≤ a.ticks

variable {p : Schema.Program} {f : Func} {st u : Static.St} {a : Cost}
    {op : Schema.Operand} {xs : List SwitchArm} {visit : Scan}

theorem chosen (count : ∀ {f st code u a}, visit f st code = some (u,a) → a.draws ≤ a.ticks)
    (ok : switched p visit f st op xs = some (u,a)) :
    a.draws ≤ a.ticks ∧
  ∀ {obs : Obs} {s : Memory obs},
    Static.Closed p f → StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls →
    ∀ (o : Oracle) (site : Nat) (loc : Span),
    ∃ out adv arm mid post cost,
      HostReserve.perform o p s (.Switch op xs) =
        .ok {data := put s 0 s.stock out,advice := adv} ∧
      Raw.plan p adv ⟨.Switch op xs,site,loc⟩ = .enter arm ∧ adv.moreTasks = false ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) mid (Machine.put s.host.calls out) ∧
      visit f mid arm = some (post,cost) ∧ Static.Sub p f post u ∧
      cost.ticks+1 ≤ a.ticks ∧ cost.extra ≤ a.extra ∧ cost.draws ≤ a.draws := by
  simp only [switched,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,quiet,ty,w,read,_,total,all,checked,_,meet,rfl,rfl⟩ := ok
  refine ⟨Nat.le_succ_of_le (counted checked count),?_⟩
  intro obs s closed live o site loc
  obtain ⟨i,pat,start,t,ran,atPattern,arrive,model⟩ :=
    Static.selectOk live.model read total fun i pat atPattern => by
      simp only [List.getElem?_map,Option.map_eq_some_iff] at atPattern
      obtain ⟨y,atArm,rfl⟩ := atPattern
      obtain ⟨v,_,_,known,_⟩ := armAt checked i y atArm
      exact ⟨v,known⟩
  simp only [List.getElem?_map,Option.map_eq_some_iff] at atPattern
  obtain ⟨y,atArm,rfl⟩ := atPattern
  obtain ⟨_,z,cost,known,body,inside⟩ := armAt checked i y atArm
  rw [arrive] at known
  cases known
  have fixed : Calls.Fixed p f s.host.calls.live.store t := by
    intro l d decl slice
    refine Calls.insideStays (f := f) (d := {data := t,advice := {arm := i}})
      (k := .Switch op xs) ?_ ran
    intro boundSlot
    obtain ⟨arm,member,bound⟩ := List.mem_flatMap.mp boundSlot
    obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨_,_,_,allowed,_⟩ := armAt checked j arm found
    rw [Calls.arrivedFlat allowed bound decl] at slice
    contradiction
  have free : ((Calls.touched (.Switch op xs)).all
      fun l => !s.host.calls.live.views.contains l) = true := by
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp quiet).1
  refine ⟨t,{arm := i},y.body,start,z,cost,?_,?_,rfl,fixed,
    live.put closed model (live.tickets.selected ran),body,?_,upper inside⟩
  · change HostBox.ordinary s (Machine.ordinary s.host
      (Calls.perform p s.host.calls (.Switch op xs))) = _
    simp only [Calls.perform,live.active,free,Calls.inside,Full.perform,ran]
    rfl
  · simp [Raw.plan,atArm]
  · have member : z ∈ all.map (·.1) := List.mem_map.mpr ⟨(z,cost),inside,rfl⟩
    obtain ⟨_,eq,result⟩ := Static.met (p := p) (f := f) member
    rw [meet] at eq
    cases eq
    exact result

theorem selection (sub : Sound p visit) (ok : switched p visit f st op xs = some (u,a)) :
    Choices p f st (.Switch op xs) u a ∧ a.draws ≤ a.ticks := by
  obtain ⟨bound,actual⟩ := chosen (fun h => (sub h).2) ok
  refine ⟨?_,bound⟩
  intro obs s closed live o site loc
  obtain ⟨out,adv,arm,mid,post,cost,ran,plan,solo,fixed,frame,body,joined,time⟩ :=
    actual (s := s) closed live o site loc
  exact ⟨out,adv,arm,mid,post,cost,ran,plan,solo,fixed,frame,(sub body).1,joined,time⟩

#print axioms chosen
#print axioms selection

end Makoto.S1.HostReserve.StaticBox.Fork
