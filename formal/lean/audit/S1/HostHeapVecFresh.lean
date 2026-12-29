import HostHeapVecNew

/-! The first three instructions of the caller can now run with only
    static checks, an available stock entry, and the usual frame facts.
    The storage invariant for the reserve input comes from vec_new. -/
namespace Makoto.S1.HostReserve.StaticVec
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
  {l i j src maker : Nat} {o : Schema.Operand} {st u z : Static.St}
  {b : Budget} {c : Config Window} {x y w next : Window} {k : Spine Window}
  {first second third : Nat} {sp sq sr : Span} {v : Static.St}

theorem driveFresh
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (synced : Calls.Synced b c s.host.calls)
    (stock : 0 < s.stock.length) (top : c.live.stack = .block x :: k)
    (one : machine.fetch x = some (⟨newOp src maker,first,sp⟩,y))
    (two : machine.fetch y = some (⟨moveOp src j,second,sq⟩,w))
    (three : machine.fetch w = some (⟨kind l i j o,third,sr⟩,next))
    (make : build p f st src maker = some u)
    (move : relocate p f u src j = some v)
    (ok : check p f v l i j o = some z) (quiet : Calls.gentle f (kind l i j o) = true)
    (time : c.ticks + 3 ≤ b.steps) (oracle : Oracle) (root : Func) (n : Nat) :
    ∃ r q a id ids, s.stock = id::ids ∧
      HostReserve.prepare p (Machine.put s.host.calls q) (kind l i j o) = some a ∧
      r.locals[src]? = some emptyVec ∧ q.locals[j]? = some emptyVec ∧
      a.old = none ∧ a.vector.elems = [] ∧ a.vector.cap = 0 ∧
      let d := choose a (oracle s.next)
      let t := HostReserve.apply oracle (update s q) a id ids
      drive machine (HostReserve.engine obs oracle) p root b (n+3) c s =
        (((drive machine (HostReserve.engine obs oracle) p root b n
          (Stack.resume c next k 3) t).before {data := t}).before {data := update s q}).before
          {data := update s r} ∧
      Calls.Synced b (Stack.resume c next k 3) t.host.calls ∧
      t.host.calls.saved = s.host.calls.saved ∧
      StaticSite.Frame p f (Calls.viewsOf f) z t.host.calls ∧
      Calls.Fixed p f s.host.calls.live.store t.host.calls.live.store ∧
      storage t.host.calls.live.store j = true ∧
      BoxOracle.Flow oracle (box (update s q)) (box t) ∧ s.stock.length ≤ t.stock.length+1 ∧
      Heap.run oracle s.next a.request = some (reply a d,t.next) ∧
      Heap.Post a.request (reply a d) ∧ t.next = s.next + Heap.draws a.request ∧
      t.host.calls.live.store.locals[l]? = some (bit d.ok) ∧
      t.host.calls.live.store.locals[j]? = some (a.value (name a d id) d.cap) := by
  obtain ⟨r,start,mid,fix1,placed,plan⟩ := buildStep closed live make oracle
  obtain ⟨q,pass,ready,fix2,got⟩ := moveStep (s := update s r) closed mid move oracle
  have here : q.locals[j]? = some emptyVec := got.trans placed
  have named : storage q j = true := by unfold storage; rw [here]; rfl
  have firstRun : Raw.step machine p b {} c = ⟨.next,.running,Stack.resume c y k 1⟩ := by
    rw [Static.fetched' top one (by omega) rfl,plan]
    rfl
  have nextTime : (Stack.resume c y k 1).ticks < b.steps := by dsimp [Stack.resume]; omega
  have nextRun : Raw.step machine p b {} (Stack.resume c y k 1) =
      ⟨.next,.running,Stack.resume c w k 2⟩ := by
    rw [Static.fetched' (k := k) rfl two nextTime rfl]
    rfl
  have lastTime : (Stack.resume c w k 2).ticks < b.steps := by dsimp [Stack.resume]; omega
  have still : Calls.Synced b (Stack.resume c w k 2) (update s q).host.calls :=
    ⟨synced.1,synced.2.1,synced.2.2.1,synced.2.2.2⟩
  obtain ⟨a,id,ids,names,prep,run,sync,saved,frame,fix3,storage,_,flow,cost,heap,
      post,draws,flag,vec⟩ :=
    driveReserve (s := update s q) (k := k) ready closed still stock rfl three ok quiet
      named lastTime oracle root n
  have old := (HostReserve.prepared prep).source
  obtain ⟨_,_,_,_,call,_⟩ := (HostReserve.prepared prep).caller
  simp only [kind,StmtKind.Call.injEq,Option.some.injEq,List.cons.injEq,Arg.Mut.injEq,
    Schema.Place.mk.injEq] at call
  have eq : j = a.root := call.2.2.1.1.1
  have value : some emptyVec = some (a.value a.old a.vector.cap) := by
    rw [← here,eq]
    exact old
  simp only [emptyVec,Site.value,Option.some.injEq,Full.Value.node.injEq,Kind.vec.injEq] at value
  refine ⟨r,q,a,id,ids,names,prep,placed,here,value.1.1.symm,value.2.symm,value.1.2.symm,
    ?_,sync,saved,frame,?_,storage,flow,cost,heap,post,draws,flag,vec⟩
  · rw [Stack.proceed top one (by omega) start mid.shape firstRun,
      Stack.proceed (k := k) rfl two nextTime pass ready.shape nextRun]
    exact congrArg (fun result =>
      (result.before {data := update s q}).before {data := update s r}) run
  · intro h d slot sliced
    exact (fix1 h d slot sliced).trans ((fix2 h d slot sliced).trans (fix3 h d slot sliced))

#print axioms driveFresh
end Makoto.S1.HostReserve.StaticVec
