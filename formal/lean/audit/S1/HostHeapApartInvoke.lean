import HostHeapApartCall

/-! Spend a step on entering the actual callee and retain its suspended
    loans while the nested allocation trace runs. The caller restores
    the loans on return and need not keep the separation test live. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {xs ys rest : Block} {x : Window}
    {g : Func} {dst : Option Nat} {site : Nat} {loc : Span}
    {args : List Arg} {ghosts : List Spec}

theorem invokeAt {rule : Calls.Rule} {needs : Calls.Needs}
    (law : Calls.Lends rule needs) (fn : j.p.fns[i]? = some g) (plain : g.intrinsic = none)
    (quiet : Calls.gentle j.f (.Call dst (.Fn i) args ghosts) = true)
    (edge : Calls.callee rule j.p j.f st dst i args ghosts = some u)
    (ok : Function obs j.p g n) (duty : needs j.p j.f g s.host.calls.live.store args)
    (le : d ≤ n+1) (names : Named s) (ready : Ready j st s)
    (pos : machine.rest x = ⟨.Call dst (.Fn i) args ghosts,site,loc⟩::rest)
    (depth : j.saved.length + 1 + d ≤ j.b.depth) (room : Room j tick s d) :
    Reach j d tick (.block x::k) s
      (Keep j ⟨some u,[]⟩ k (Exits j (some u) k rest)) := by
  cases d
  · exact Reach.zero
  rename_i d
  obtain ⟨decl,code,body,block⟩ := ok
  simp only [Room] at room
  have closed := (Calls.declaredParts ready.declared).2.1
  have space : 0 < s.host.calls.room := by
    obtain ⟨height,amount,_⟩ := ready.aligned
    change j.saved.length = s.host.calls.saved.length at height
    simp only [Calls.State.depth] at amount
    omega
  have ordinary : HostReserve.perform j.oracle j.p s (.Call dst (.Fn i) args ghosts) =
      HostBox.ordinary s (Machine.perform j.p ⟨s.host.calls,s.host.world,s.host.tape⟩
        (.Call dst (.Fn i) args ghosts)) := by
    simp [HostReserve.perform,HostReserve.marked,HostBox.perform,HostBox.marked,fn,plain]
  rcases StaticFlow.callStepWith law fn body plain decl ready.frame closed ready.active quiet edge duty
    s.host.world s.host.tape with ⟨_,empty⟩ | enteredOk
  · omega
  obtain ⟨child,up,start,_,active,_,dest,frame,back,slot,parent,_,tickets,suspended,
    L,long,wait⟩ := enteredOk
  obtain ⟨identity,parentNames,childNames⟩ := beginCall names fn body plain ready.active quiet start
  obtain ⟨y,found,after⟩ := Series.head pos
  let source := j.cfg tick (.block x::k)
  let next := (j.cfg tick (.block y::k)).live
  let nested : Job obs := ⟨j.p,g,j.root,j.oracle,j.b,i,next::j.saved,L⟩
  let initial := machine.start code
  let called := nested.cfg (tick+1) [.block initial]
  let childState := entered s child up
  have callStep : HostReserve.perform j.oracle j.p s (.Call dst (.Fn i) args ghosts) =
      .ok {data := childState} := by rw [ordinary,start];rfl
  have beginCtrl : Raw.step machine j.p j.b {} source = ⟨.call,.running,called⟩ := by
    have low : ¬ source.saved.length + 1 ≥ j.b.depth := by
      change ¬ j.saved.length+1 ≥ j.b.depth;omega
    have now : source.ticks < j.b.steps := by change tick < j.b.steps;omega
    rw [Static.fetched' (c := source) (b := j.b) (k := k) rfl found now rfl,Calls.planCall rfl fn body]
    simp only [Raw.act,low,if_false]
    rfl
  have first : path j.p j.root j.b j.oracle 1 source s called childState :=
    (Across.single (k := k) rfl found callStep frame.shape beginCtrl (.inl rfl)).live
  have aligned : Calls.Synced j.b called childState.host.calls := by
    obtain ⟨height,amount,_,clear⟩ := ready.aligned
    change j.saved.length = s.host.calls.saved.length at height
    simp only [Calls.State.depth] at amount
    refine ⟨?_,?_,rfl,List.forall_mem_cons.mpr ⟨rfl,clear⟩⟩
    · exact congrArg Nat.succ height
    · change s.host.calls.room - 1 + (s.host.calls.saved.length + 1) + 1 = j.b.depth
      omega
  have live : Ready nested (Static.begin g) childState := ⟨decl,active,frame,long,aligned⟩
  have cap : nested.saved.length+1+d ≤ nested.b.depth := by
    simp only [nested,List.length_cons];omega
  have enough : Room nested (tick+1) childState d := by
    change tick+1+_ ≤ j.b.steps ∧ _ ≤ s.stock.length
    constructor <;> omega
  rcases completed (block nested rfl rfl) (by omega : d ≤ n) childNames live cap enough with
    ⟨m,target,t,longEnough,ran⟩|⟨m,clock,tail,t,lt,ran,kept,remaining,endAt⟩
  · exact .inl ⟨1+m,target,t,by omega,Fork.join first ran⟩
  obtain ⟨endNames,endPc,inner,z,arg,site',ep,rest',rfl,atEnd,current,exit⟩ := endAt
  change Across.exit j.p g z (.Return arg) = true at exit
  simp only [Across.exit,Bool.and_eq_true,Option.isSome_iff_exists] at exit
  obtain ⟨exitQuiet,_,leave⟩ := exit
  obtain ⟨inside,cursor,ids,rfl⟩ := kept.exact
  let childOut := commit childState ⟨inside,cursor,ids⟩
  let finish := nested.cfg clock (.block endPc::inner)
  rw [← dest] at wait
  obtain ⟨out,restored,preserved,home⟩ := StaticFlow.stackReturn (m := childOut.host.calls)
    (up := up) (rest := s.host.calls.saved) decl current.frame current.active rfl
    current.sized exitQuiet leave tickets wait parent closed s.host.world s.host.tape
  have valid := finishCall (m := childOut.host.calls) (up := up) (rest := s.host.calls.saved)
    rfl parentNames endNames restored
  have restoredAct : {up with store := out} = {s.host.calls.live with store := out} := by
    simp [identity,parent.views,ready.active.views,back,slot]
  have capacity : s.host.calls.room-1+1 = s.host.calls.room := by omega
  let result := commit s ⟨out,cursor,ids⟩
  have ret : HostReserve.perform j.oracle j.p childOut (.Return arg) =
      .ok {data := result} := by
    change HostBox.ordinary _ (Machine.perform j.p
      ⟨childOut.host.calls,s.host.world,s.host.tape⟩ (.Return arg)) = _
    rw [restored]
    simp only [childOut,commit,Machine.put,childState,entered,restoredAct,capacity]
    rfl
  have homeFrame : StaticSite.Frame j.p j.f (Calls.viewsOf j.f) u (Machine.put s.host.calls out) := by
    simp only [childOut,commit,Machine.put,childState,entered,restoredAct,capacity] at home
    exact home
  have fixed : Calls.Fixed j.p j.f s.host.calls.live.store out := fun q d found slice =>
    (suspended q d found slice).trans (preserved q d found slice)
  have awake : Ready j u result :=
    ⟨ready.declared,⟨ready.active.fn,ready.active.views,ready.active.back⟩,
      homeFrame,ready.sized.fixed fixed,ready.aligned⟩
  change clock + (d-m) ≤ j.b.steps ∧ d-m ≤ ids.length at remaining
  obtain ⟨_,read,_⟩ := Series.head atEnd
  have move : Raw.step machine j.p j.b {} finish =
      ⟨.ret,.running,j.cfg (clock+1) (.block y::k)⟩ := by
    have now : finish.ticks < j.b.steps := by change clock < j.b.steps;omega
    rw [Static.fetched' (c := finish) (b := j.b) (k := inner) rfl read now rfl]
    rfl
  have lastStep : path j.p j.root j.b j.oracle 1 finish childOut
      (j.cfg (clock+1) (.block y::k)) result :=
    (Across.single (k := inner) rfl read ret homeFrame.shape move (.inl rfl)).live
  refine Reach.done (Fork.join (Fork.join first ran) lastStep) rfl ?_ ⟨valid,.inr ⟨y,rfl,after,u,rfl,awake⟩⟩
  change clock+1+(d+1-(1+m+1)) ≤ j.b.steps ∧ d+1-(1+m+1) ≤ ids.length
  constructor <;> omega

#print axioms invokeAt
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
