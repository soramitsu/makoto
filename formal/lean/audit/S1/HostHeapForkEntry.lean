import HostHeapForkCheck

/-! Derive success for every stream of allocation replies. The actual
    history counts free arm exits. The bounds are independent of the
    branch choices, with exact conservation of issued names. -/
namespace Makoto.S1.HostReserve.StaticBox.Fork
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Across (Bound)

variable {obs : Obs} {a : HostBox.Request obs} {p : Schema.Program} {f : Func}
    {bytes : List UInt8} {n : Nat} {cost : Bound}

structure Success (p : Schema.Program) (f : Func) (a : HostBox.Request obs) (cost : Bound)
    (c : Config Window) (store : Store) (out : Answer Window (Memory obs) Full.Value) : Prop where
  initial : Raw.beginAt machine p a.fid = some c
  prepared : Calls.prepare p f a.args = some store
  simulation : Raw.Full.Correct machine (HostReserve.engine obs a.oracle) p f a.budget c
    (HostBox.start a f store) out
  ticks : out.state.ticks ≤ cost.ticks
  history : out.history.length + 1 ≤ 2*out.state.ticks
  cursor : a.next ≤ out.memory.next ∧ out.memory.next ≤ a.next + cost.draws
  world : out.memory.host.world = a.world
  tape : out.memory.host.tape = a.tape
  result : Static.Has p false f.ret out.value
  lengths : StaticFlow.Origin.lengths ⟨f,a.args⟩ p out.memory.host.calls
  intact : ∀ k ∈ Calls.mutsOf f, Calls.intact p f out.memory.host.calls.live.store k = true
  distinct : (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup
  issued : ∃ ids, (HostBox.start a f store).stock = ids ++ out.memory.stock ∧
    BoxOracle.grants a.oracle out.memory.next = BoxOracle.grants a.oracle a.next + ids.length ∧
    (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
      (Calls.seen (Calls.viewsOf f) 0 a.args ++ ids)
  initialShape : Calls.shape p (HostBox.start a f store).host.calls = true
  fresh : (Calls.engine.books (HostBox.start a f store).host.calls ++ (HostBox.start a f store).stock).Nodup
  before : ∃ z t, path p f a.budget a.oracle (out.history.length-1) c (HostBox.start a f store) z t ∧
    t.next = out.memory.next ∧ t.stock = out.memory.stock

def Supported (p : Schema.Program) (f : Func) (cost : Bound) :=
  ∃ r, Early.Ready p f r ∧ Across.total r = cost

theorem entryRoute (read : Raw.decodeAll bytes = some p) (index : p.fns[a.fid]? = some f)
    (ok : Supported p f cost) (args : Static.Admissible p f a.args)
    (time : cost.ticks ≤ a.budget.steps) (depth : cost.depth ≤ a.budget.depth)
    (fuel : 2*cost.ticks ≤ a.fuel+1) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∃ c store out, HostReserve.entry bytes a = .success out ∧ Success p f a cost c store out := by
  obtain ⟨r,⟨decl,bound,full,bodyFn,block⟩,rfl⟩ := ok
  simp only [Across.total] at time depth fuel
  let c := point a.fid (machine.start full) [] [] 0
  let store : Store := ⟨a.args ++ List.replicate (f.locals.length - a.args.length) Full.empty,[],[]⟩
  let s := HostBox.start a f store
  have initial : Raw.beginAt machine p a.fid = some c := by
    simp only [Raw.beginAt,index,bodyFn,Option.bind_eq_bind,Option.bind_some];rfl
  have prep : Calls.prepare p f a.args = some store := StaticFlow.initialized decl args
  obtain ⟨standing,frame,long,distinct⟩ := StaticFlow.preparedFrame decl index prep a.budget a.input
  have positive : 0 < a.budget.depth := by omega
  have sync : Calls.Synced a.budget c s.host.calls := Calls.bootSynced positive initial
  have stock : s.stock.length = a.fuel := List.length_range'
  have opening : HostReserve.entry bytes a =
      drive machine (HostReserve.engine obs a.oracle) p f a.budget a.fuel c s := by
    simp only [HostReserve.entry,read,HostReserve.enter,Nat.ne_of_gt positive,if_false,
      index,initial,prep]
    rfl
  obtain ⟨y,cont,ids,t,ticks,draws,moves,z,arg,site,loc,done,atEnd,quiet,leave,tc,dc,mc,_,fixed,current,trace⟩ := block
    (s := s) (x := machine.start full) (k := []) (saved := []) (tick := 0)
    decl standing frame sync (machine.init full) trivial
    (by omega) (by simp; omega) (by omega) a.oracle f
  simp only [List.length_nil,Nat.add_zero] at mc
  let before := point a.fid y cont [] (0+ticks)
  let state := put s draws ids t
  have active : Calls.Stands p f state.host.calls.live := ⟨standing.fn,standing.views,standing.back⟩
  obtain ⟨out,v,ret,shape,final,lengths⟩ := StaticFlow.declaredReturn (m := state.host.calls)
    (root := ⟨f,a.args⟩) rfl (long.fixed fixed) decl current active rfl quiet leave a.world a.tape
  let result := put s draws ids out
  have returns : HostReserve.perform a.oracle p state (.Return arg) =
      .ok {data := result,result := some v} := by
    change HostBox.ordinary _ (Machine.perform p ⟨state.host.calls,a.world,a.tape⟩ (.Return arg)) = _
    rw [ret]
    rfl
  have value : Static.Has p false f.ret v := by
    simp only [Calls.finish,Machine.put,active.fn,Bool.and_eq_true] at final
    exact Static.fitsHas final.2.1
  have intact (k : Nat) (lent : k ∈ Calls.mutsOf f) : Calls.intact p f out k = true := by
    rw [← active.back] at lent
    obtain ⟨⟨k,q⟩,member,rfl⟩ := List.mem_map.mp lent
    simp only [Calls.finish,Machine.put,active.fn,Bool.and_eq_true] at final
    exact List.all_eq_true.mp final.2.2 (k,q) member
  obtain ⟨next,found,_⟩ := Series.head atEnd
  have room : before.ticks < a.budget.steps := by change 0+ticks < _; omega
  have last := lastStep (c := before) (k := cont) (b := a.budget) rfl found room rfl returns
    shape final f (a.fuel-(moves+1))
  obtain ⟨hist,choices,size,ran⟩ := finish trace last
  rw [show moves + (a.fuel-(moves+1)+1) = a.fuel by omega] at ran
  have fresh : ((HostReserve.engine obs a.oracle).books s).Nodup :=
    HostBox.fresh distinct a.oracle a.next a.fuel
  obtain ⟨_,unique,issued,stock',count,perm⟩ := HostReserve.owners fresh ran
  refine ⟨Raw.uniqueAt read,_,_,_,opening.trans ran,initial,prep,HostReserve.correct fresh ran,
    ?_,?_,?_,rfl,rfl,value,lengths,intact,unique,⟨issued,stock',count,?_⟩,frame.shape,?_,?_⟩
  · change 0+ticks+1 ≤ r.ticks+1; omega
  · change (hist ++ [result]).length + 1 ≤ 2*(0+ticks+1)
    simp only [List.length_append,List.length_cons,List.length_nil,size]; omega
  · change a.next ≤ a.next + draws ∧ a.next + draws ≤ a.next + r.draws; omega
  · have start := Calls.bootFirst (fid := a.fid) (b := a.budget) (input := a.input) prep
    rw [← start.1]
    exact perm
  · rw [HostReserve.books] at fresh
    exact fresh
  · refine ⟨before,state,?_,rfl,rfl⟩
    change path p f a.budget a.oracle ((hist ++ [result]).length-1) c s before state
    simp only [List.length_append,List.length_cons,List.length_nil,size,Nat.add_sub_cancel]
    exact trace

theorem supported (ok : measure p f n = some cost) : Supported p f cost := by
  obtain ⟨r,pass,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨decl,bound,code,z,arg,site,loc,done,bodyFn,block,quiet,leave⟩ := body (scanned p n) pass
  exact ⟨r,⟨decl,bound,_,bodyFn,Early.atEnd block quiet leave⟩,rfl⟩

theorem fromBytes (read : Raw.decodeAll bytes = some p) (index : p.fns[a.fid]? = some f)
    (ok : measure p f n = some cost) (args : Static.Admissible p f a.args)
    (time : cost.ticks ≤ a.budget.steps) (depth : cost.depth ≤ a.budget.depth)
    (fuel : 2*cost.ticks ≤ a.fuel+1) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∃ c store out, HostReserve.entry bytes a = .success out ∧ Success p f a cost c store out := by
  exact entryRoute read index (supported ok) args time depth fuel

#print axioms entryRoute
#print axioms supported
#print axioms fromBytes

end Makoto.S1.HostReserve.StaticBox.Fork
