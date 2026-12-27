import HostHeapCallEnd
import HostFlowEntry

/-! A class of whole entries. The caller runs a checked helper,
    allocates again and returns. The static check inspects both bodies.
    No premise fixes either oracle answer or assumes a successful run. -/
namespace Makoto.S1.HostReserve.StaticBox
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def accepts (p : Schema.Program) (f : Func) : Bool :=
  Calls.declared p f && match f.body with
  | some (edge :: rest) =>
    match check p f (Static.begin f) edge.kind with
    | none => false
    | some u => tail p f u rest
  | _ => false

variable {obs : Obs} {p : Schema.Program} {f : Func} {a : Request obs} {bytes : List UInt8}

theorem total (read : Raw.decodeAll bytes = some p) (index : p.fns[a.fid]? = some f)
    (ok : accepts p f = true) (args : Static.Admissible p f a.args)
    (time : 5 ≤ a.budget.steps) (depth : 2 ≤ a.budget.depth) (fuel : 5 ≤ a.fuel) :
    ∃ out, HostReserve.entry bytes a = .success out ∧ out.state.ticks = 5 ∧
      out.history.length = 5 ∧ out.memory.next = a.next + 2 ∧
      out.memory.host.world = a.world ∧ out.memory.host.tape = a.tape ∧
      StaticFlow.Origin.lengths ⟨f,a.args⟩ p out.memory.host.calls := by
  obtain ⟨decl,ok⟩ := Bool.and_eq_true_iff.mp ok
  split at ok <;> try contradiction
  rename_i edge rest body
  split at ok <;> try contradiction
  rename_i st callOk
  obtain ⟨l,i,o,q,sp,arg,r,ep,_,_,rfl,_⟩ := tailChecked ok
  obtain ⟨op,site,loc⟩ := edge
  let edge : Stmt := ⟨op,site,loc⟩
  let first : Stmt := ⟨call l i o,q,sp⟩
  let last : Stmt := ⟨.Return arg,r,ep⟩
  let code := [edge,first,last]
  let c : Config Window := ⟨Raw.start machine a.fid code,[],0⟩
  let store : Store := ⟨a.args ++ List.replicate (f.locals.length - a.args.length) empty,[],[]⟩
  let s := HostBox.start a f store
  have initial : Raw.beginAt machine p a.fid = some c := by
    simp [Raw.beginAt,index,body,c,code,first,last,edge]
  have prep : Calls.prepare p f a.args = some store := StaticFlow.initialized decl args
  obtain ⟨standing,frame,long,_⟩ := StaticFlow.preparedFrame decl index prep a.budget a.input
  have positive : 0 < a.budget.depth := by omega
  have sync : Calls.Synced a.budget c s.host.calls := Calls.bootSynced positive initial
  have stock : s.stock.length = a.fuel := List.length_range'
  obtain ⟨n,count⟩ := Nat.exists_eq_add_of_le fuel
  have size : a.fuel = n+2+3 := by omega
  have opening : HostReserve.entry bytes a =
      drive machine (HostReserve.engine obs a.oracle) p f a.budget (n+2+3) c s := by
    simp only [HostReserve.entry,read,HostReserve.enter,Nat.ne_of_gt positive,if_false,
      index,initial,prep,← size]
    rfl
  have found : machine.fetch ⟨code,0⟩ = some (⟨op,site,loc⟩,⟨code,1⟩) := rfl
  obtain ⟨child,up,t,mid,_,_,ran,answer,fixed,frame'⟩ :=
    driveCall (s := s) (k := []) frame (Calls.declaredParts decl).2.1 standing sync
      (by omega) rfl found callOk (show 0+3 ≤ a.budget.steps by omega)
      (show 0+1 < a.budget.depth by omega) a.oracle f (n+2)
  let u := returned s t mid
  have active : Calls.Stands p f u.host.calls.live := ⟨standing.fn,standing.views,standing.back⟩
  have enough : 0 < u.stock.length := by
    have bound : s.stock.length ≤ t.stock.length + 1 := BoxOracle.enough answer
    change 0 < t.stock.length
    omega
  have one : machine.fetch ⟨code,1⟩ = some (first,⟨code,2⟩) := rfl
  have two : machine.fetch ⟨code,2⟩ = some (last,⟨code,3⟩) := rfl
  obtain ⟨w,out,v,_,_,done,second,lengths⟩ := finishTail
    (s := u) (c := Stack.resume c ⟨code,1⟩ [] 3) (k := []) (b := a.budget)
    decl active frame' (long.fixed fixed) rfl rfl rfl one two ok time enough a.oracle n
  rw [opening,ran,done]
  have cursor : t.next = a.next+1 := answer.1
  have cursor' : w.next = t.next+1 := second.1
  refine ⟨_,rfl,rfl,rfl,?_,rfl,rfl,lengths⟩
  change w.next = a.next+2
  omega

/-- Include control simulation, unique owners, exact grant accounting
    and the original argument lengths in the same successful run. -/
theorem certified (read : Raw.decodeAll bytes = some p) (index : p.fns[a.fid]? = some f)
    (ok : accepts p f = true) (args : Static.Admissible p f a.args)
    (time : 5 ≤ a.budget.steps) (depth : 2 ≤ a.budget.depth) (fuel : 5 ≤ a.fuel) :
    ∃ out c store, HostReserve.entry bytes a = .success out ∧ out.state.ticks = 5 ∧
      out.history.length = 5 ∧ out.memory.next = a.next + 2 ∧
      out.memory.host.world = a.world ∧ out.memory.host.tape = a.tape ∧
      StaticFlow.Origin.lengths ⟨f,a.args⟩ p out.memory.host.calls ∧
      Raw.beginAt machine p a.fid = some c ∧ Calls.prepare p f a.args = some store ∧
      Raw.Full.Correct machine (HostReserve.engine obs a.oracle) p f a.budget c (HostBox.start a f store) out ∧
      (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
      ∃ issued, (HostBox.start a f store).stock = issued ++ out.memory.stock ∧
        BoxOracle.grants a.oracle out.memory.next = BoxOracle.grants a.oracle a.next + issued.length ∧
        (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
          (Calls.seen (Calls.viewsOf f) 0 a.args ++ issued) := by
  obtain ⟨out,ran,ticks,hist,cursor,world,tape,long⟩ := total read index ok args time depth fuel
  obtain ⟨p',f',c,store,same,fn,start,prep,correct,_,unique,counts⟩ := HostReserve.fromBytes ran
  rw [read] at same
  cases same
  rw [index] at fn
  cases fn
  exact ⟨out,c,store,ran,ticks,hist,cursor,world,tape,long,start,prep,correct,unique,counts⟩

end Makoto.S1.HostReserve.StaticBox
