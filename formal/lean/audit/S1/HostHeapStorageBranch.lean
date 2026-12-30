import HostHeapStorageStep

/-! Conditional reads and payload binding preserve the invariant
    independently of which oracle answers select the branch. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Static.Out} {xs ys rest : Block} {x : Window}

theorem test {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
    {cond : Schema.Operand} {yes no : Block} (names : Named s) (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (quiet : Calls.gentle f (.If cond yes no) = true)
    (check : Static.operand p f st cond = some (.Bool,u)) (o : Oracle) :
    ∃ out q, HostReserve.perform o p s (.If cond yes no) =
      .ok {data := put s 0 s.stock out,advice := {condition := q}} ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls out) ∧ Valid out := by
  obtain ⟨q,t,ran,model⟩ := Static.branchOk live.model check
  have free : ((Calls.touched (.If cond yes no)).all
      fun l => !s.host.calls.live.views.contains l) = true := by
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp quiet).1
  refine ⟨t,q,?_,?_,live.put closed model (live.tickets.branch ran),branched names ran⟩
  · change HostBox.ordinary s (Machine.ordinary s.host
      (Calls.perform p s.host.calls (.If cond yes no))) = _
    simp only [Calls.perform,live.active,free,Calls.inside,Full.perform,ran]
    rfl
  · intro j d decl slice
    exact Calls.insideStays (f := f) (k := .If cond [] []) (d := {data := t,advice := {condition := q}})
      (by simp [Calls.whole]) ran

theorem branch {cond : Schema.Operand} {site : Nat} {loc : Span}
    (quiet : Calls.gentle j.f (.If cond xs ys) = true)
    (tested : Static.operand j.p j.f st cond = some (.Bool,u))
    (left : Runs n j u xs a) (right : Runs n j u ys b) :
    Runs n j st [⟨.If cond xs ys,site,loc⟩] (merged [a,b]) := by
  intro s tick x k rest d le names ready pos depth room
  cases d
  · exact Early.Reach.zero
  rename_i d
  simp only [Room] at room
  obtain ⟨y,found,place⟩ := Series.head pos
  obtain ⟨store,q,ran,fixed,frame,valid⟩ := test names ready.frame
    (Calls.declaredParts ready.declared).2.1 quiet tested j.oracle
  let mid := put s 0 s.stock store
  have live : Ready j u mid := ready.write frame fixed 0 s.stock
  have start : j.path 1 tick (.block x::k) s (tick+1)
      (.block (machine.start (if q then xs else ys))::.block y::k) mid :=
    Fork.push found ran frame.shape rfl rfl (by omega)
  refine Early.Reach.one start rfl ?_
  cases q with
  | true =>
    have enough : Room j (tick+1) mid d :=
      ⟨by omega,by change _ ≤ s.stock.length;omega⟩
    refine Early.Reach.bind (close left (by omega : d ≤ n) valid live (by omega) enough (.block y::k)) ?_
    intro i z h r _ space post
    exact Early.Reach.here space ⟨post.1,joined (by simp) place post.2⟩
  | false =>
    have enough : Room j (tick+1) mid d :=
      ⟨by omega,by change _ ≤ s.stock.length;omega⟩
    refine Early.Reach.bind (close right (by omega : d ≤ n) valid live (by omega) enough (.block y::k)) ?_
    intro i z h r _ space post
    exact Early.Reach.here space ⟨post.1,joined (by simp) place post.2⟩

variable {visit : Unwind.Scan} {site : Nat} {loc : Span}
    {op : Schema.Operand} {choices : List SwitchArm}

theorem selection (sub : Sound n j visit)
    (ok : Unwind.switched j.p visit j.f st op choices = some a) :
    Runs n j st [⟨.Switch op choices,site,loc⟩] a := by
  intro s tick x k rest d le names ready pos depth room
  cases d
  · exact Early.Reach.zero
  rename_i d
  simp only [Unwind.switched,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,quiet,ty,w,read,_,total,all,checked,rfl⟩ := ok
  have live := ready.frame
  obtain ⟨i,pat,start,t,ran,atPattern,arrive,model⟩ :=
    Static.selectOk live.model read total fun i pat atPattern => by
      simp only [List.getElem?_map,Option.map_eq_some_iff] at atPattern
      obtain ⟨y,atArm,rfl⟩ := atPattern
      obtain ⟨v,_,known,_⟩ := Unwind.armAt checked i y atArm
      exact ⟨v,known⟩
  simp only [List.getElem?_map,Option.map_eq_some_iff] at atPattern
  obtain ⟨y,atArm,rfl⟩ := atPattern
  obtain ⟨_,z,known,body,inside⟩ := Unwind.armAt checked i y atArm
  rw [arrive] at known
  cases known
  have fixed : Calls.Fixed j.p j.f s.host.calls.live.store t := by
    intro l d decl slice
    refine Calls.insideStays (f := j.f) (d := {data := t,advice := {arm := i}})
      (k := .Switch op choices) ?_ ran
    intro boundSlot
    obtain ⟨arm,member,bound⟩ := List.mem_flatMap.mp boundSlot
    obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨_,_,allowed,_⟩ := Unwind.armAt checked j arm found
    rw [Calls.arrivedFlat allowed bound decl] at slice
    contradiction
  have free : ((Calls.touched (.Switch op choices)).all
      fun l => !s.host.calls.live.views.contains l) = true := by
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp quiet).1
  let mid := put s 0 s.stock t
  have frame := live.put (Calls.declaredParts ready.declared).2.1 model (live.tickets.selected ran)
  have typed : Ready j start mid := ready.write frame fixed 0 s.stock
  have exec : HostReserve.perform j.oracle j.p s (.Switch op choices) =
      .ok {data := mid,advice := {arm := i}} := by
    change HostBox.ordinary s (Machine.ordinary s.host
      (Calls.perform j.p s.host.calls (.Switch op choices))) = _
    simp only [Calls.perform,live.active,free,Calls.inside,Full.perform,ran]
    rfl
  obtain ⟨next,found,place⟩ := Series.head pos
  have enter : j.path 1 tick (.block x::k) s (tick+1)
      (.block (machine.start y.body)::.block next::k) mid :=
    Fork.push found exec frame.shape (by simp [Raw.plan,atArm]) rfl (by have := room.1;omega)
  have enough : Room j (tick+1) mid d := by
    obtain ⟨ticks,stock⟩ := room
    exact ⟨by omega,by change _ ≤ s.stock.length;omega⟩
  refine Early.Reach.one enter rfl (Early.Reach.bind
    (close (sub body) (by omega : d ≤ n) (switched names ran) typed (by omega) enough (.block next::k)) ?_)
  intro i z h t _ paid post
  exact Early.Reach.here paid ⟨post.1,joined inside place post.2⟩

#print axioms branch
#print axioms selection
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
