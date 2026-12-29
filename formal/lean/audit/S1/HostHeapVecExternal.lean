import HostHeapVecArguments
import HostHeapCallEnd
import HostFlowEntry

/-! External vector arguments to a two-instruction reservation helper.
    With the aggregate name check and ordinary entry validation, both
    possible allocation answers return the Boolean in the prescribed
    destination, preserving the vector elements and all nested names. -/
namespace Makoto.S1.HostReserve.StaticVec
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {obs : Obs} {p : Schema.Program} {f : Func} {args : List Full.Value} {s : Store}
  {fid l i j : Nat} {o : Schema.Operand} {st z : Static.St} {done : Static.Out}
  {b : Budget} {first last : Nat} {sp ep : Span}

def ret (l : Nat) : StmtKind := .Return (some (.Copy l))

def accepts (p : Schema.Program) (f : Func) : Bool :=
  Calls.declared p f && match f.body with
    | some [⟨.Call (some l) (.Fn i) [.Mut ⟨j,[]⟩,.Value o] [],_,_⟩,
        ⟨.Return (some (.Copy t)),_,_⟩] =>
      l == t && Calls.gentle f (kind l i j o) &&
      (check p f (Static.begin f) l i j o).any fun z =>
        (StaticFlow.action p f (fun _ => false) (ret l) z).isSome
    | _ => false

theorem accepted (ok : accepts p f = true) :
    Calls.declared p f = true ∧
    ∃ l i j o first last sp ep z done,
      f.body = some [⟨kind l i j o,first,sp⟩,⟨ret l,last,ep⟩] ∧
      Calls.gentle f (kind l i j o) = true ∧
      check p f (Static.begin f) l i j o = some z ∧
      StaticFlow.action p f (fun _ => false) (ret l) z = some done := by
  unfold accepts at ok
  split at ok <;> simp only [Bool.and_eq_true,Bool.false_eq_true,and_false] at ok
  · rename_i shape
    simp only [beq_iff_eq,Option.any_eq_true,Option.isSome_iff_exists] at ok
    obtain ⟨decl,⟨rfl,quiet⟩,z,checked,done,leave⟩ := ok
    exact ⟨decl,_,_,_,_,_,_,_,_,z,done,shape,quiet,checked,leave⟩

private theorem answer {m : Calls.State} {yes : Bool}
    (active : p.fns[m.live.fid]? = some f) (root : m.saved = [])
    (stored : m.live.store.locals[l]? = some (Full.bit yes))
    (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨m,w,rs⟩ (ret l) =
      .ok {data := ⟨m,w,rs⟩,result := some (Full.bit yes)} := by
  have read : readOperand m.live.store (.Copy l) = some (Full.bit yes,m.live.store) := by
    simp [readOperand,load,locate,stored,resolve,Full.get,Full.bit,Full.Value.every,filled,
      Full.Value.owners,Kind.owns,guard]
  simp only [Machine.perform,ret,Machine.marked,Bool.false_eq_true,ite_false,Calls.perform,
    active,Calls.touched,Calls.moved,List.all_nil,must,require,ite_true,bind,Except.bind,
    read,Calls.answer,root]
  rw [← root]
  rfl

def boot (f : Func) (fid : Nat) (s : Store) (b : Budget) (stream : Calls.Oracle)
    (w : Effects.World) (rs : Machine.Tape obs) (start : Nat) (stock : List Nat) : Memory obs :=
  ⟨⟨Calls.boot f fid s b stream,w,rs⟩,start,stock⟩

theorem external (index : p.fns[fid]? = some f) (ok : accepts p f = true)
    (input : arguments p f args = some s)
    (depth : 0 < b.depth) (time : 2 ≤ b.steps)
    (stream : Calls.Oracle) (w : Effects.World) (rs : Machine.Tape obs)
    (start id : Nat) (ids : List Nat) (oracle : Oracle) (n : Nat) :
    let v := boot f fid s b stream w rs start (id::ids)
    ∃ code l i j o first last sp ep a,
      code = [⟨kind l i j o,first,sp⟩,⟨ret l,last,ep⟩] ∧
      beginAt machine p fid = some ⟨Raw.start machine fid code,[],0⟩ ∧
      HostReserve.prepare p v.host.calls (kind l i j o) = some a ∧
      let d := choose a (oracle start)
      let t := HostReserve.apply oracle v a id ids
      drive machine (HostReserve.engine obs oracle) p f b (n+2)
        ⟨Raw.start machine fid code,[],0⟩ v =
        .success ⟨⟨⟨fid,[.block ⟨code,2⟩],false,false⟩,[],2⟩,t,Full.bit d.ok,[{},{}],[t,t]⟩ ∧
      t.host.calls.live.store.every label = true ∧
      t.host.calls.live.store.locals[j]? = some (a.value (name a d id) d.cap) ∧
      Heap.run oracle start a.request = some (reply a d,t.next) ∧
      Heap.Post a.request (reply a d) ∧ t.next = start + Heap.draws a.request ∧
      Calls.finish p t.host.calls (Full.bit d.ok) = true ∧
      StaticFlow.Origin.lengths ⟨f,args⟩ p t.host.calls := by
  intro v
  obtain ⟨decl,l,i,j,o,first,last,sp,ep,z,done,body,quiet,checked,leave⟩ := accepted ok
  let code : Block := [⟨kind l i j o,first,sp⟩,⟨ret l,last,ep⟩]
  let c : Config Window := ⟨Raw.start machine fid code,[],0⟩
  have beginRun : beginAt machine p fid = some c := by simp [beginAt,index,body,c,code]
  obtain ⟨prep,names⟩ := unpack input
  obtain ⟨standing,live,long,_⟩ := StaticFlow.preparedFrame decl index prep b stream
  have sync : Calls.Synced b c v.host.calls := Calls.bootSynced depth beginRun
  have one : machine.fetch ⟨code,0⟩ = some (⟨kind l i j o,first,sp⟩,⟨code,1⟩) := rfl
  have two : machine.fetch ⟨code,1⟩ = some (⟨ret l,last,ep⟩,⟨code,2⟩) := rfl
  have plenty : 0 < v.stock.length := Nat.succ_pos _
  have begun : c.ticks < b.steps := by change 0 < _; omega
  obtain ⟨a,fresh,rest,stock,site,ran,_,_,frame,fixed,_,_,_,_,heap,post,draws,flag,vec⟩ :=
    driveReserve (s := v) (k := []) live (Calls.declaredParts decl).2.1 sync plenty rfl one
      checked quiet (whole names j) begun oracle f (n+1)
  change id::ids = fresh::rest at stock
  cases stock
  let t := HostReserve.apply oracle v a id ids
  have stands : Calls.Stands p f t.host.calls.live :=
    ⟨standing.fn,standing.views,standing.back⟩
  obtain ⟨out,val,run,shape,finish,lengths⟩ := StaticFlow.declaredReturn
    (root := ⟨f,args⟩) (m := t.host.calls) rfl (long.fixed fixed) decl frame stands rfl
      (by rfl) leave t.host.world t.host.tape
  have copy := answer (m := t.host.calls) frame.active rfl flag t.host.world t.host.tape
  change Machine.perform p _ (ret l) = _ at run
  rw [copy] at run
  have eq : t.host.calls.live.store = out :=
    congrArg (fun d : Machine.Change obs => d.data.calls.live.store) (Except.ok.inj run)
  have value : some (Full.bit (choose a (oracle start)).ok) = some val :=
    congrArg (fun d : Machine.Change obs => d.result) (Except.ok.inj run)
  subst out
  cases value
  have retStep : HostReserve.perform oracle p t (ret l) =
      .ok {data := t,result := some (Full.bit (choose a (oracle start)).ok)} := by
    change HostBox.ordinary t (Machine.perform p ⟨t.host.calls,t.host.world,t.host.tape⟩ (ret l)) = _
    rw [copy]
    rfl
  have enough : (Stack.resume c ⟨code,1⟩ [] 1).ticks < b.steps := by change 1 < _; omega
  refine ⟨code,l,i,j,o,first,last,sp,ep,a,rfl,beginRun,site,?_,
    reserveEvery names (HostReserve.prepared site) _ _,vec,heap,post,draws,finish,lengths⟩
  have tail := StaticBox.lastStep (k := []) rfl two enough rfl retStep frame.shape finish f n
  rw [ran,tail]
  rfl

#print axioms external
end Makoto.S1.HostReserve.StaticVec
