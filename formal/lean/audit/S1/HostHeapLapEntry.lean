import HostHeapLapFinish

/-! Derive a real run from decoded Core, without assuming that the
    guard eventually becomes false. A pending result is a path of at
    least the requested length to a typed header, never a success. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {req : HostBox.Request obs} {p : Schema.Program} {f : Func}
    {a : Plan} {l : Raw.Loop} {depth patience n : Nat} {bytes : List UInt8}

structure Budgeted (req : HostBox.Request obs) (a : Plan) (visits : Nat) : Prop where
  time : 2 + visits * a.ticks ≤ req.budget.steps
  depth : 1 + a.depth ≤ req.budget.depth
  fuel : 2 + visits * a.moves ≤ req.fuel

def Prefix (p : Schema.Program) (f : Func) (req : HostBox.Request obs) (l : Raw.Loop)
    (a : Plan) (visits : Nat) (c : Config Window) (s : Memory obs) : Prop :=
  ∃ (t : Memory obs) (tick moves : Nat) (x : Window),
    visits + 1 ≤ tick ∧ tick ≤ 1 + visits * a.ticks ∧ moves ≤ 1 + visits * a.moves ∧
    t.next ≤ req.next + visits * a.draws ∧ Ready (job p f req) a.start t ∧
    Across.path p f req.budget req.oracle moves c s
      ((job p f req).cfg tick [.loop l .top false,.block x]) t ∧
    (Calls.engine.books t.host.calls).Nodup ∧
    ∃ issued, s.stock = issued ++ t.stock ∧
      BoxOracle.grants req.oracle t.next = BoxOracle.grants req.oracle req.next + issued.length ∧
      (Calls.engine.books t.host.calls).Perm (Calls.engine.books s.host.calls ++ issued)

def Returned (bytes : List UInt8) (p : Schema.Program) (f : Func) (req : HostBox.Request obs)
    (a : Plan) (visits : Nat) (c : Config Window) (s : Memory obs) : Prop :=
  ∃ out, HostReserve.entry bytes req = .success out ∧
    Raw.Full.Correct machine (HostReserve.engine obs req.oracle) p f req.budget c s out ∧
    out.state.ticks ≤ 2 + visits * a.ticks ∧ out.history.length ≤ 2 + visits * a.moves ∧
    out.memory.next ≤ req.next + visits * a.draws ∧ Static.Has p false f.ret out.value ∧
    (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
    ∃ issued, s.stock = issued ++ out.memory.stock ∧
      BoxOracle.grants req.oracle out.memory.next = BoxOracle.grants req.oracle req.next + issued.length ∧
      (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
        (Calls.engine.books s.host.calls ++ issued)

theorem fromBytes (read : Raw.decodeAll bytes = some p) (index : p.fns[req.fid]? = some f)
    (ok : check p f depth patience = some (l,a)) (args : Static.Admissible p f req.args)
    (resources : Budgeted req a (n+1)) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∃ c store, Raw.beginAt machine p req.fid = some c ∧ Calls.prepare p f req.args = some store ∧
      (Returned bytes p f req a (n+1) c (HostBox.start req f store) ∨
       Prefix p f req l a (n+1) c (HostBox.start req f store)) := by
  obtain ⟨decl,sub,good,closed,flag,src,arg,site,loc,body,exit⟩ := checked ok
  obtain ⟨time,depth',fuel⟩ := resources
  let code := [instruction l flag src,⟨.Return arg,site,loc⟩]
  let j := job p f req
  let c := j.cfg 0 [.block (machine.start code)]
  let store : Store := ⟨req.args ++ List.replicate (f.locals.length - req.args.length) Full.empty,[],[]⟩
  let s := HostBox.start req f store
  have init : Raw.beginAt machine p req.fid = some c := by
    simp only [Raw.beginAt,index,body,Option.bind_eq_bind,Option.bind_some];rfl
  have prep : Calls.prepare p f req.args = some store := StaticFlow.initialized decl args
  obtain ⟨active,frame,long,distinct⟩ := StaticFlow.preparedFrame decl index prep req.budget req.input
  have positive : 0 < req.budget.depth := by omega
  have sync : Calls.Synced req.budget c s.host.calls := Calls.bootSynced positive init
  have ready : Ready j (Static.begin f) s := ⟨decl,active,frame,long,sync⟩
  have fresh : ((HostReserve.engine obs req.oracle).books s).Nodup :=
    HostBox.fresh distinct req.oracle req.next req.fuel
  obtain ⟨x,found,last⟩ := Series.head (machine.init code)
  have start := enter (j := j) (tick := 0) (k := []) found ready
    (by change 0 < req.budget.steps;omega)
  have enough : (n+1) * a.draws ≤ s.stock.length := by
    have cost : a.draws ≤ a.moves := by
      have := price (j := j) good
      simp only [Plan.moves];omega
    have stock : s.stock.length = req.fuel := List.length_range'
    have := Nat.mul_le_mul_left (n+1) cost
    omega
  obtain ⟨t,d,m,again,progress,tc,mc,cursor,_,post,rest⟩ := visits (j := j) (n := n)
    (tick := 1) good closed (ready.weaken sub) (by change 1 + _ ≤ req.budget.steps;omega)
    depth' enough true [.block x]
  have trace := join start rest
  change t.next ≤ req.next + (n+1) * a.draws at cursor
  refine ⟨Raw.uniqueAt read,c,store,init,prep,?_⟩
  cases again with
  | true =>
    right
    have unique : (Calls.engine.books s.host.calls ++ s.stock).Nodup := by
      rw [HostReserve.books] at fresh
      exact fresh
    obtain ⟨_,no,paid⟩ := owners trace ready unique
    have := progress rfl
    exact ⟨t,1+d,1+m,x,by omega,by omega,by omega,cursor,post,trace,no,paid⟩
  | false =>
    left
    have opening : HostReserve.entry bytes req =
        drive machine (HostReserve.engine obs req.oracle) p f req.budget req.fuel c s := by
      simp only [HostReserve.entry,read,HostReserve.enter,Nat.ne_of_gt positive,if_false,
        index,init,prep]
      rfl
    obtain ⟨ans,returned,ticks,length,next,value⟩ :=
      finish (tick := 1+d) post exit last (by omega) (req.fuel-(1+m+1))
    obtain ⟨hist,choices,size,ran⟩ := Fork.finish trace returned
    rw [show 1+m+(req.fuel-(1+m+1)+1) = req.fuel by omega] at ran
    obtain ⟨_,unique,issued⟩ := HostReserve.owners fresh ran
    refine ⟨_,opening.trans ran,HostReserve.correct fresh ran,?_,?_,?_,value,unique,issued⟩
    · change ans.state.ticks ≤ _;omega
    · change (hist ++ ans.history).length ≤ _
      rw [List.length_append];omega
    · change ans.memory.next ≤ _;omega

#print axioms fromBytes
end Makoto.S1.HostReserve.StaticBox.Lap
