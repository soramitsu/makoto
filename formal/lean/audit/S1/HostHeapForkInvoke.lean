import HostHeapEarlyRoute

/-! A callee can take a shorter or cheaper arm than its advertised
    bound. Return to the saved caller using only elapsed ticks, the
    replies actually requested and the remaining supply of fresh names. -/
namespace Makoto.S1.HostReserve.StaticBox.Fork
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {st u z : Static.St} {code : Block}
  {a : Cost} {i site last : Nat} {loc ep : Span} {arg : Option Schema.Operand}
  {dst : Option Nat} {args : List Arg} {ghosts : List Spec} {done : Static.Out}

theorem invokeRoute
    (fn : p.fns[i]? = some g)
    (body : g.body = some code)
    (plain : g.intrinsic = none) (decl : Calls.declared p g = true)
    (quiet : Calls.gentle f (.Call dst (.Fn i) args ghosts) = true)
    (edge : Calls.callee StaticFlow.borrow p f st dst i args ghosts = some u)
    (block : Early.Reaches p g (Static.begin g) code [] a) :
    Runs p f st [⟨.Call dst (.Fn i) args ghosts,site,loc⟩] u a.nested := by
  intro obs s b fid x k saved tick rest caller standing live sync pos time depth stock o root
  simp only [Cost.nested] at time depth stock ⊢
  have closed := (Calls.declaredParts caller).2.1
  have space : 0 < s.host.calls.room := by
    have ⟨height,room,_⟩ := sync
    change saved.length = s.host.calls.saved.length at height
    simp only [Calls.State.depth] at room
    omega
  have ordinary : HostReserve.perform o p s (.Call dst (.Fn i) args ghosts) =
      HostBox.ordinary s (Machine.perform p ⟨s.host.calls,s.host.world,s.host.tape⟩
        (.Call dst (.Fn i) args ghosts)) := by
    simp [HostReserve.perform,HostReserve.marked,HostBox.perform,HostBox.marked,fn,plain]
  rcases StaticFlow.callStep fn body plain decl live closed standing quiet edge
    s.host.world s.host.tape with ⟨_,empty⟩ | enteredOk
  · omega
  obtain ⟨child,up,start,_,active,_,dest,frame,back,slot,parent,_,tickets,suspended,
    L,long,wait⟩ := enteredOk
  obtain ⟨y,found,after⟩ := Series.head pos
  let source := point fid x k saved tick
  let next := (point fid y k saved tick).live
  let initial := Raw.machine.start code
  let called := point i initial [] (next::saved) (tick+1)
  let childState := entered s child up
  have callStep : HostReserve.perform o p s (.Call dst (.Fn i) args ghosts) =
      .ok {data := childState} := by rw [ordinary,start]; rfl
  have beginCtrl : Raw.step machine p b {} source = ⟨.call,.running,called⟩ := by
    have low : ¬ source.saved.length + 1 ≥ b.depth := by change ¬ saved.length+1 ≥ b.depth; omega
    have now : source.ticks < b.steps := by change tick < b.steps; omega
    rw [Static.fetched' (c := source) (b := b) (k := k) rfl found now rfl,Calls.planCall rfl fn body]
    simp only [Raw.act,low,if_false]
    rfl
  have enterTrace : Across.Trace p root b o 1 source s called childState :=
    Across.single (k := k) rfl found callStep frame.shape beginCtrl (.inl rfl)
  have aligned : Calls.Synced b called childState.host.calls := by
    obtain ⟨height,room,_,clear⟩ := sync
    change saved.length = s.host.calls.saved.length at height
    simp only [Calls.State.depth] at room
    refine ⟨?_,?_,rfl,List.forall_mem_cons.mpr ⟨rfl,clear⟩⟩
    · exact congrArg Nat.succ height
    · change s.host.calls.room - 1 + (s.host.calls.saved.length + 1) + 1 = b.depth
      omega
  obtain ⟨endPc,cont,ids,inside,ticks,draws,moves,z,arg,last,ep,done,
    atEnd,exitQuiet,leave,tc,dc,mc,used,fixed,current,childTrace⟩ :=
    block (s := childState) (fid := i) (x := initial) (k := []) (saved := next :: saved)
      (tick := tick+1)
      decl active frame aligned (Raw.machine.init _) trivial (by omega) (by simp only [List.length_cons]; omega)
      stock o root
  simp only [List.length_nil,Nat.add_zero] at mc
  let finish := point i endPc cont (next::saved) (tick+1+ticks)
  let childOut := put childState draws ids inside
  have active' : Calls.Stands p g childOut.host.calls.live := ⟨active.fn,active.views,active.back⟩
  rw [← dest] at wait
  obtain ⟨out,restored,kept,home⟩ := StaticFlow.stackReturn (m := childOut.host.calls)
    (up := up) (rest := s.host.calls.saved) decl current active' rfl
    (long.fixed fixed) exitQuiet leave tickets wait parent closed s.host.world s.host.tape
  have identity : up.fid = s.host.calls.live.fid := by
    have notHost : Machine.marked p (.Call dst (.Fn i) args ghosts) = false := by
      simp [Machine.marked,fn,plain]
    simp only [Machine.perform,notHost,Bool.false_eq_true,if_false,
      Calls.performCall standing quiet] at start
    cases ran : Calls.reach p s.host.calls dst i args ghosts with
    | error e => rw [ran] at start; contradiction
    | ok d =>
      rw [ran] at start
      simp only [Calls.reach,fn,must,Bind.bind,Except.bind,Calls.opOf,body,Calls.output,Calls.readTarget,
        Option.isSome_some,Bool.true_or,if_true,Bool.false_eq_true,if_false] at ran
      simp only [Calls.call,bindOk,reqOk,mustOk,pureOk,Prod.exists] at ran
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := ran
      cases eq
      cases start
      rfl
  have restoredAct : {up with store := out} = {s.host.calls.live with store := out} := by
    simp [identity,parent.views,standing.views,back,slot]
  have capacity : s.host.calls.room-1+1 = s.host.calls.room := by omega
  have ret : HostReserve.perform o p childOut (.Return arg) =
      .ok {data := put s draws ids out} := by
    change HostBox.ordinary _ (Machine.perform p
      ⟨childOut.host.calls,s.host.world,s.host.tape⟩ (.Return arg)) = _
    rw [restored]
    simp only [childOut,put,commit,Machine.put,childState,entered,restoredAct,capacity]
    rfl
  have homeFrame : StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls out) := by
    simp only [childOut,put,commit,Machine.put,childState,entered,restoredAct,capacity] at home
    exact home
  obtain ⟨endNext,read,_⟩ := Series.head atEnd
  have move : Raw.step machine p b {} finish =
      ⟨.ret,.running,point fid y k saved (tick+(1+ticks+1))⟩ := by
    have now : finish.ticks < b.steps := by change tick+1+ticks < b.steps; omega
    rw [Static.fetched' (c := finish) (b := b) (k := cont) rfl read now rfl]
    rw [show tick + (1 + ticks + 1) = tick+1+ticks+1 by omega]
    rfl
  have retTrace : Across.Trace p root b o 1 finish childOut
      (point fid y k saved (tick+(1+ticks+1))) (put s draws ids out) :=
    Across.single (k := cont) rfl read ret homeFrame.shape move (.inl rfl)
  exact ⟨y,ids,out,1+ticks+1,draws,1+moves+1,after,by omega,dc,by omega,used,fun j d atJ slice =>
    (suspended j d atJ slice).trans (kept j d atJ slice),homeFrame,
    join (join enterTrace.live childTrace) retTrace.live⟩

theorem invoke
    (fn : p.fns[i]? = some g)
    (body : g.body = some (code ++ [⟨.Return arg,last,ep⟩]))
    (plain : g.intrinsic = none) (decl : Calls.declared p g = true)
    (quiet : Calls.gentle f (.Call dst (.Fn i) args ghosts) = true)
    (edge : Calls.callee StaticFlow.borrow p f st dst i args ghosts = some u)
    (block : Runs p g (Static.begin g) code z a)
    (exitQuiet : Calls.gentle g (.Return arg) = true)
    (leave : StaticFlow.action p g (fun _ => false) (.Return arg) z = some done) :
    Runs p f st [⟨.Call dst (.Fn i) args ghosts,site,loc⟩] u a.nested := by
  intro obs s b fid x k saved tick rest caller standing live sync pos time depth stock o root
  exact invokeRoute fn body plain decl quiet edge (Early.atEnd block exitQuiet leave)
    caller standing live sync pos time depth stock o root

#print axioms invokeRoute
#print axioms invoke

end Makoto.S1.HostReserve.StaticBox.Fork
