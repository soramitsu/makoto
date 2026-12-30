import HostTypedStatsCall
import EchoRecordShape
import DataGoalRun

/-! Identify the arguments and the actual exclusive return slot on a
    successful machine entry. Test the callee's classification in
    addition to the callback and recorder code. -/
namespace Makoto.S1.EchoLock.Record.RequestRun
open Schema Raw Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {fp gp : Spans} {s t : Store}
  {r x y : Int} {v : V} {b : Raw.Budget} {n ticks room : Nat}
  {obs : Machine.Obs} {a : HostBox.Request obs} {stock : List Nat}
  {c d : C} {u w : State} {adv : Raw.Advice}
  {up : Raw.Frame Raw.Block} {k : K} {caller : Calls.Act}

variable {z : Int} {vs : List Full.Value} {out : Answer Raw.Window (HostBox.Memory obs) Full.Value}

def accepted (p : Schema.Program) : Bool :=
  recognized p && LocalReplay.plain p callKind &&
  !HostReserve.marked p callKind && !HostBox.marked p callKind && !Machine.marked p callKind

theorem shapeOf (ok : accepted p = true) :
    ∃ f g fp gp, Shape p f g fp gp ∧ LocalOp p callKind := by
  simp only [accepted,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨pass,one⟩,two⟩,three⟩,four⟩ := ok
  obtain ⟨f,g,fp,gp,shape⟩ := structural pass
  exact ⟨f,g,fp,gp,shape,one,two,three,four⟩

theorem entry (h : Shape p f g fp gp) (ordinary : LocalOp p callKind)
    (idx : a.fid = 13) (args : a.args = [stats r z,word x,word y])
    (hr : Word r) (hs : Word z) (hx : Word x) (hy : Word y)
    (run : HostReserve.enter p a = .success out) :
    out.value = Full.unit ∧ out.memory.host.calls.live.store.locals[0]? = some (recValue r z x y) := by
  let c : Config Window := ⟨Raw.start Raw.machine 13 (closureCode fp),[],0⟩
  let m := HostBox.start a f (store (stats r z) x y)
  have start : beginAt Raw.machine p 13 = some c := by simp [beginAt,h.root,h.rootCode,c]
  have boot : m = wrap a m.stock (outer (stats r z) x y a.budget) := by
    simp only [m,HostBox.start,HostBox.initial,Calls.boot,Calls.viewsOf,Calls.loansOf,Calls.mutsOf,
      wrap,LocalReplay.liftState,idx,h.rootParams]
    rfl
  unfold HostReserve.enter at run
  split at run <;> try contradiction
  simp only [idx,args,h.root,start,startStore h hr hs hx hy] at run
  have sim := simulates (cur := Raw.machine) (m := HostReserve.engine obs a.oracle)
    (p := p) (f := f) (b := a.budget) a.fuel c m
  have same : erase Raw.machine c = ⟨Raw.start source 13 (closureCode fp),[],0⟩ := by
    simp [erase,c,eraseStart]
  change drive Raw.machine _ p f a.budget a.fuel c m = _ at run
  rw [run,same,boot] at sim
  simp only [project] at sim
  exact closure h ordinary hr hs hx hy _ _ sim.symm

theorem arguments (h : Shape p f g fp gp) (good : Static.Admissible p f vs) :
    ∃ r z x y, vs = [stats r z,word x,word y] ∧ Word r ∧ Word z ∧ Word x ∧ Word y := by
  have count : vs.length = 3 := by rw [good.count,h.rootParams]; rfl
  have typed (j : Nat) (v : V) (ty : Schema.Ty) (read : vs[j]? = some v)
      (hit : parameterTypes[j]? = some ty) : Static.Has p false ty v := by
    rw [← h.rootTypes,List.getElem?_map] at hit
    obtain ⟨d,loc,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact Static.fitsHas (good.typed j v d read loc)
  match vs with
  | [v,w,q] =>
    obtain ⟨r,z,rfl,hr,hs⟩ :=
      (StatsRefinement.typed_iff h.stats).mp (typed 0 v (.Refined 2) rfl rfl)
    cases typed 1 w (.Int .U64) rfl rfl with
    | gap bad => contradiction
    | number hx =>
      cases typed 2 q (.Int .U64) rfl rfl with
      | gap bad => contradiction
      | number hy => exact ⟨_,_,_,_,rfl,hr,hs,hx,hy⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at count

theorem callback (ok : accepted p = true) (idx : a.fid = 13) (fn : p.fns[a.fid]? = some f)
    (good : Static.Admissible p f a.args) (run : HostReserve.enter p a = .success out) :
    out.value = Full.unit ∧ StatsRefinement.Valid p 2 (Goal.slot out.memory.host.calls.live.store 0) ∧
    ∃ r z x y, a.args = [stats r z,word x,word y] ∧
      Goal.slot out.memory.host.calls.live.store 0 = recValue r z x y := by
  obtain ⟨q,g,fp,gp,h,ordinary⟩ := shapeOf ok
  rw [idx,h.root] at fn
  cases fn
  obtain ⟨r,z,x,y,args,hr,hs,hx,hy⟩ := arguments h good
  obtain ⟨unit,slot⟩ := entry h ordinary idx args hr hs hx hy run
  rw [Goal.slot,slot,Option.getD_some]
  exact ⟨unit,updated h.stats hr hs hx hy,r,z,x,y,args,rfl⟩

#print axioms shapeOf
#print axioms entry
#print axioms arguments
#print axioms callback
end Makoto.S1.EchoLock.Record.RequestRun
