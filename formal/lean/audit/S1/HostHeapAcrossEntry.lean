import HostHeapAcrossCheck

/-! Start at canonical bytes and ordinary admissible arguments. The
    certificate includes the full pre-return trace, so each refusal
    can be located even inside a deeply nested activation. -/
namespace Makoto.S1.HostReserve.StaticBox.Across
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {obs : Obs} {a : HostBox.Request obs} {p : Schema.Program} {f : Func}
    {bytes : List UInt8} {n : Nat} {cost : Bound}

structure Success (p : Schema.Program) (f : Func) (a : HostBox.Request obs) (cost : Bound)
    (c : Config Window) (store : Store) (out : Answer Window (Memory obs) Full.Value) : Prop where
  initial : Raw.beginAt machine p a.fid = some c
  prepared : Calls.prepare p f a.args = some store
  simulation : Raw.Full.Correct machine (HostReserve.engine obs a.oracle) p f a.budget c
    (HostBox.start a f store) out
  ticks : out.state.ticks = cost.ticks
  history : out.history.length = cost.ticks
  cursor : out.memory.next = a.next + cost.draws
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
  before : ∃ z t, Trace p f a.budget a.oracle (cost.ticks-1) c (HostBox.start a f store) z t ∧
    t.next = out.memory.next ∧ t.stock = out.memory.stock

theorem fromBytes (read : Raw.decodeAll bytes = some p) (index : p.fns[a.fid]? = some f)
    (ok : measure p f n = some cost) (args : Static.Admissible p f a.args)
    (time : cost.ticks ≤ a.budget.steps) (depth : cost.depth ≤ a.budget.depth)
    (fuel : cost.ticks ≤ a.fuel) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∃ c store out, HostReserve.entry bytes a = .success out ∧ Success p f a cost c store out := by
  obtain ⟨r,pass,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨decl,bound,code,z,arg,site,loc,done,bodyFn,block,quiet,leave⟩ := body (scanned p n) pass
  simp only [total] at time depth fuel
  let full := code ++ [⟨.Return arg,site,loc⟩]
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
  obtain ⟨y,ids,t,atEnd,_,fixed,current,trace⟩ := block
    (s := s) (x := machine.start full) (k := []) (saved := []) (tick := 0)
    (rest := [⟨.Return arg,site,loc⟩]) decl standing frame sync (machine.init full)
    (by omega) (by simp; omega) (by omega) a.oracle f
  let before := point a.fid y [] [] (0+r.ticks)
  let state := put s r.draws ids t
  have active : Calls.Stands p f state.host.calls.live := ⟨standing.fn,standing.views,standing.back⟩
  obtain ⟨out,v,ret,shape,final,lengths⟩ := StaticFlow.declaredReturn (m := state.host.calls)
    (root := ⟨f,a.args⟩) rfl (long.fixed fixed) decl current active rfl quiet leave a.world a.tape
  let result := put s r.draws ids out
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
  have room : before.ticks < a.budget.steps := by change 0+r.ticks < _; omega
  have last := lastStep (c := before) (k := []) (b := a.budget) rfl found room rfl returns
    shape final f (a.fuel-(r.ticks+1))
  obtain ⟨hist,choices,size,ran⟩ := trace.extend last
  rw [show r.ticks + (a.fuel-(r.ticks+1)+1) = a.fuel by omega] at ran
  have fresh : ((HostReserve.engine obs a.oracle).books s).Nodup :=
    HostBox.fresh distinct a.oracle a.next a.fuel
  obtain ⟨_,unique,issued,stock',count,perm⟩ := HostReserve.owners fresh ran
  refine ⟨Raw.uniqueAt read,_,_,_,opening.trans ran,initial,prep,HostReserve.correct fresh ran,
    ?_,?_,rfl,rfl,rfl,value,lengths,intact,unique,⟨issued,stock',count,?_⟩,frame.shape,?_,?_⟩
  · change 0+r.ticks+1 = r.ticks+1; omega
  · change (hist ++ [result]).length = r.ticks+1
    simp [size]
  · have start := Calls.bootFirst (fid := a.fid) (b := a.budget) (input := a.input) prep
    rw [← start.1]
    exact perm
  · rw [HostReserve.books] at fresh
    exact fresh
  · exact ⟨before,state,trace,rfl,rfl⟩

#print axioms fromBytes

end Makoto.S1.HostReserve.StaticBox.Across
