import HostHeapForkPath

/-! Both edges of a conditional come from the actual instruction. Leaving
    the chosen arm resumes the original caller without spending a tick. -/
namespace Makoto.S1.HostReserve.StaticBox.Fork
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {root f : Func} {b : Raw.Budget} {o : Oracle}
    {s t : Memory obs} {fid tick site : Nat} {x y : Window} {k : Spine Window}
    {saved : List (Raw.Frame Window)} {loc : Span} {op : StmtKind} {arm : Block}
    {adv : Advice}

theorem push (found : machine.fetch x = some (⟨op,site,loc⟩,y))
    (ran : HostReserve.perform o p s op = .ok {data := t,advice := adv})
    (valid : Calls.shape p t.host.calls = true)
    (selected : Raw.plan p adv ⟨op,site,loc⟩ = .enter arm)
    (solo : adv.moreTasks = false) (room : tick < b.steps) :
    path p root b o 1 (point fid x k saved tick) s
      (point fid (machine.start arm) (.block y::k) saved (tick+1)) t := by
  let c := point fid x k saved tick
  have move : Raw.step machine p b adv c = ⟨.enter,.running,
      point fid (machine.start arm) (.block y::k) saved (tick+1)⟩ := by
    rw [Static.fetched' (c := c) (b := b) (k := k) rfl found room solo,selected]
    rfl
  refine Live.more (d := {data := t,advice := adv}) ⟨?_,valid,?_,rfl⟩ ?_
  · change effectAt machine (HostReserve.engine obs o) p root s (.block x::k) = _
    rw [effectAt,found]
    exact ran
  · exact congrArg Event.status move
  · change path p root b o 0 (Raw.step machine p b adv c).state t _ _
    rw [move]
    exact .here ..

theorem pop (pos : machine.rest x = []) (valid : Calls.shape p t.host.calls = true) :
    path p root b o 1 (point fid x (.block y::k) saved tick) t (point fid y k saved tick) t := by
  have none : machine.fetch x = none := by
    have current := machine.current x
    rw [pos,uncons] at current
    exact Option.map_eq_none_iff.mp current
  have move : Raw.step machine p b {} (point fid x (.block y::k) saved tick) =
      ⟨.pop,.running,point fid y k saved tick⟩ := by
    simp [Raw.step,dispatch,point,none,fetch,moving,Config.set]
  refine Live.more (d := {data := t}) ⟨?_,valid,?_,rfl⟩ ?_
  · change effectAt machine (HostReserve.engine obs o) p root t (.block x::_) = _
    rw [effectAt,none]
  · exact congrArg Event.status move
  · change path p root b o 0 (Raw.step machine p b {} _).state t _ _
    rw [move]
    exact .here ..

variable {st u : Static.St} {cond : Schema.Operand} {yes no : Block}

theorem test (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (quiet : Calls.gentle f (.If cond yes no) = true)
    (check : Static.operand p f st cond = some (.Bool,u)) (o : Oracle) :
    ∃ out q, HostReserve.perform o p s (.If cond yes no) =
      .ok {data := put s 0 s.stock out,advice := {condition := q}} ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls out) := by
  obtain ⟨q,t,ran,model⟩ := Static.branchOk live.model check
  have free : ((Calls.touched (.If cond yes no)).all
      fun l => !s.host.calls.live.views.contains l) = true := by
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp quiet).1
  refine ⟨t,q,?_,?_,live.put closed model (live.tickets.branch ran)⟩
  · change HostBox.ordinary s (Machine.ordinary s.host
      (Calls.perform p s.host.calls (.If cond yes no))) = _
    simp only [Calls.perform,live.active,free,Calls.inside,Full.perform,ran]
    rfl
  · intro j d decl slice
    exact Calls.insideStays (f := f) (k := .If cond [] []) (d := {data := t,advice := {condition := q}})
      (by simp [Calls.whole]) ran

#print axioms push
#print axioms pop
#print axioms test

end Makoto.S1.HostReserve.StaticBox.Fork
