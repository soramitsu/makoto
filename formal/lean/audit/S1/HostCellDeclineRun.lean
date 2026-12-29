import HostCellDeclinePath

/-! Refusal calls NetClose on descriptor one. Use the actual host tape, then issue
    the increment at the fetched instruction and write the previous
    counter to the real destination. Resume the loop without a worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decline
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

def fetch (q : Start) : Bool :=
  match q.ctrl.live.stack,q.aux 17 with
  | .block w :: _,some (.shared (.atomic 2)) =>
    (Raw.machine.fetch w).any fun pair => decide (EchoCounter.recognize pair.1 = some .failed)
  | _,_ => false

def prepare (p : Schema.Program) (f : Func) (parent : Start) : Option Start := do
  guard (closing p f parent)
  let q ← ordinary p f [61,62] parent
  guard (q.ctrl.ticks == 68 && q.data.host.world.history.length == 5 &&
    (store q).locals[41]? == some (number (reply parent).status .I64) &&
    fetch q && hole q 42 && !spent Raw.machine budget q.ctrl &&
    (Raw.step Raw.machine p budget {} q.ctrl).status == .running)
  let event := Raw.step Raw.machine p budget {} q.ctrl
  guard (event.state.ticks == 69 && spent Raw.machine root.budget event.state)
  return q

def save (p : Schema.Program) (q : Start) : EchoCounter.K Start :=
  WorkerTurn.save q (Raw.step Raw.machine p budget {} q.ctrl).state q.data.host

def resumed (p : Schema.Program) (q : Start) (x : Int) := save p q 42 (EchoCounter.word x)

def top (q : Start) : Bool :=
  match q.ctrl.live.stack with
  | [.loop l .top false,.block outer] => l.site == 32 && outer.pc == 22
  | _ => false

def finish (p : Schema.Program) (f : Func) (node : Start) : Option Start := do
  let t ← ordinary p f [64,0,0,32] node
  guard (t.ctrl.ticks == 70 && top t && poll t 1 && t.data.host.world.history.length == 5 &&
    (store t).locals[42]? == (store node).locals[42]? &&
    (store t).locals[43]? == (store node).locals[42]?)
  return t

variable {p : Schema.Program} {o : Heap.Oracle} {f : Func} {q t z parent : Start}
    {stop final : Post.Config} {x : Int}

structure Pending (p : Schema.Program) (f : Func) (o : Heap.Oracle) (parent q : Start) : Prop where
  net : effectAt Raw.machine (generic o) p f parent.data parent.ctrl.live.stack =
    .ok {data := closed parent}
  ran : RouteAt budget p f o [61,62] parent q
  position : q.ctrl.ticks = 68 ∧ q.data.host.world.history.length = 5
  status : (store q).locals[41]? = some (number (reply parent).status .I64)
  checked : ∃ w rest stmt next, q.ctrl.live.stack = .block w :: rest ∧
    Raw.machine.fetch w = some (stmt,next) ∧ q.aux 17 = some (.shared (.atomic 2)) ∧
    EchoCounter.recognize stmt = some .failed ∧
    EchoCounter.resolve (EchoCounter.refs .failed cells.mu cells.atom) 3 stmt = some (.failed,2)
  frame : q.aux = failed ∧ Separate q ∧ hole q 42 = true
  room : spent Raw.machine budget q.ctrl = false
  go : (Raw.step Raw.machine p budget {} q.ctrl).status = .running
  after : (Raw.step Raw.machine p budget {} q.ctrl).state.ticks = 69 ∧
    spent Raw.machine root.budget (Raw.step Raw.machine p budget {} q.ctrl).state = true

theorem prepared (path : Post.Path p none z.ctrl stop final) (fn : p.fns[10]? = some f)
    (free : Separate (Post.continued z none final))
    (ok : prepare p f (Post.continued z none final) = some q) (o : Heap.Oracle) :
    Pending p f o (Post.continued z none final) q := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,close,q,ran,_,⟨⟨⟨⟨⟨⟨time,len⟩,status⟩,site⟩,empty⟩,room⟩,go⟩,_,after,rfl⟩ := ok
  have actual := traced rfl free ran o
  refine ⟨closeAction path fn close,actual,⟨time,len⟩,status,?_,
    ⟨actual.result.2.2.1,actual.result.2.1,empty⟩,room,go,after⟩
  unfold fetch at site
  split at site <;> try contradiction
  rename_i w rest stack held
  simp only [Option.any_eq_true,Prod.exists,decide_eq_true_eq] at site
  obtain ⟨stmt,next,read,recognized⟩ := site
  exact ⟨w,rest,stmt,next,stack,read,held,recognized,
    EchoCounter.identified recognized cells.mu 3 (by decide : 0 < 2)⟩

theorem Pending.installed (pending : Pending p f o parent q) (x : Int) :
    let node := resumed p q x
    Raw.Full.assign (store q) ⟨42,[]⟩ (EchoCounter.word x) = some (store node) ∧
      (store node).locals[42]? = some (EchoCounter.word x) ∧
      node.aux = failed ∧ Separate node := by
  intro node
  have empty := pending.frame.2.2
  simp only [hole,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at empty
  have writable : EchoCounter.writable (store q) 42 := ⟨_,empty.1,by
    simp [Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩
  obtain ⟨saved,read,other⟩ := EchoCounter.installed writable (EchoCounter.wordLive x)
  refine ⟨saved,read,pending.frame.1,fun i live => ?_⟩
  have ne : i ≠ 42 := by
    rintro rfl
    change (q.aux 42).isSome = true at live
    rw [empty.2] at live
    contradiction
  exact (other i ne).trans (pending.frame.2.1 i live)

structure Returned (p : Schema.Program) (f : Func) (o : Heap.Oracle) (q t : Start) (x : Int) : Prop where
  stored : Raw.Full.assign (store q) ⟨42,[]⟩ (EchoCounter.word x) = some (store (resumed p q x))
  ran : RouteAt budget p f o [64,0,0,32] (resumed p q x) t
  position : t.ctrl.ticks = 70 ∧ ∃ l code, t.ctrl.live.stack =
    [.loop l .top false,.block ⟨code,22⟩] ∧ l.site = 32
  poll : EchoParent.Poll (store t) 1 0 0 1
  events : t.data.host.world.history.length = 5
  old : (store t).locals[42]? = some (EchoCounter.word x) ∧
    (store t).locals[43]? = some (EchoCounter.word x)
  frame : t.aux = failed ∧ Separate t ∧ t.data.next = q.data.next ∧ t.data.stock = q.data.stock

theorem returned (pending : Pending p f o parent q)
    (ok : finish p f (resumed p q x) = some t) : Returned p f o q t x := by
  simp only [finish,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨t,run,_,⟨⟨⟨⟨⟨time,pos⟩,test⟩,events⟩,left⟩,right⟩,rfl⟩ := ok
  obtain ⟨stored,read,frame,sep⟩ := pending.installed x
  have ran := traced frame sep run o
  obtain ⟨_,free,same,cursor,stock⟩ := ran.result
  refine ⟨stored,ran,⟨time,?_⟩,(polling test (by decide)).1,events,
    ⟨left.trans read,right.trans read⟩,same.trans frame,free,cursor,stock⟩
  unfold top at pos
  split at pos <;> try contradiction
  rename_i l outer stack
  simp only [Bool.and_eq_true,beq_iff_eq] at pos
  exact ⟨l,outer.body,by rw [stack,← pos.2],pos.1⟩

theorem suffix (pending : Pending p f o parent q) (done : Returned p f o q t x) :
    ∃ ys : Fuel.Tape, ys.length = 7 ∧ Raw.run Raw.machine p budget parent.ctrl ys =
      (.running,t.ctrl) := by
  obtain ⟨xs,len,front⟩ := Again.effects pending.ran.result.1
  obtain ⟨ys,size,back⟩ := Again.effects done.ran.result.1
  refine ⟨xs ++ ({} : Raw.Advice)::ys,by simp only [List.length_append,len,List.length_cons,size]; rfl,?_⟩
  rw [Raw.splice,front]
  simp only [Raw.run,pending.go,Raw.continuing,if_true]
  exact back

#print axioms prepared
#print axioms Pending.installed
#print axioms returned
#print axioms suffix
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decline
