import HostHeapSeriesRun

/-! Static progress at the byte entry for every accepted sequence and
    all admissible inputs, with the exact step and identity accounting. -/
namespace Makoto.S1.HostReserve.StaticBox.Series
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def measure (p : Schema.Program) (f : Func) : Option Nat := do
  guard (Calls.declared p f = true)
  let code ← f.body
  scan p f (Static.begin f) code

variable {obs : Obs} {p : Schema.Program} {f : Func} {a : Request obs} {bytes : List UInt8}
  {cost : Nat}

theorem total (read : Raw.decodeAll bytes = some p) (index : p.fns[a.fid]? = some f)
    (ok : measure p f = some cost) (args : Static.Admissible p f a.args)
    (time : cost ≤ a.budget.steps) (depth : 2 ≤ a.budget.depth) (fuel : cost ≤ a.fuel) :
    ∃ code out, f.body = some code ∧ HostReserve.entry bytes a = .success out ∧
      out.state.ticks = cost ∧ out.history.length = cost ∧
      out.memory.next + 1 = a.next + code.length ∧
      out.memory.host.world = a.world ∧ out.memory.host.tape = a.tape ∧
      StaticFlow.Origin.lengths ⟨f,a.args⟩ p out.memory.host.calls := by
  simp only [measure,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,decl,code,body,scanOk⟩ := ok
  let c : Config Window := ⟨Raw.start machine a.fid code,[],0⟩
  let store : Store := ⟨a.args ++ List.replicate (f.locals.length - a.args.length) empty,[],[]⟩
  let s := HostBox.start a f store
  have initial : Raw.beginAt machine p a.fid = some c := by simp [Raw.beginAt,index,body,c]
  have prep : Calls.prepare p f a.args = some store := StaticFlow.initialized decl args
  obtain ⟨standing,frame,long,_⟩ := StaticFlow.preparedFrame decl index prep a.budget a.input
  have positive : 0 < a.budget.depth := by omega
  have sync : Calls.Synced a.budget c s.host.calls := Calls.bootSynced positive initial
  have stock : s.stock.length = a.fuel := List.length_range'
  have opening : HostReserve.entry bytes a =
      drive machine (HostReserve.engine obs a.oracle) p f a.budget a.fuel c s := by
    simp only [HostReserve.entry,read,HostReserve.enter,Nat.ne_of_gt positive,if_false,
      index,initial,prep]
    rfl
  have room : c.ticks+cost ≤ a.budget.steps := by simpa [c] using time
  obtain ⟨out,ok,ticks,hist,draws,world,tape,lengths⟩ :=
    run (s := s) decl standing frame long sync rfl rfl (machine.init code)
      scanOk room depth fuel (Nat.le_of_eq stock.symm) a.oracle
  exact ⟨code,out,body,opening.trans ok,by simpa [c] using ticks,hist,draws,world,tape,lengths⟩

theorem certified (read : Raw.decodeAll bytes = some p) (index : p.fns[a.fid]? = some f)
    (ok : measure p f = some cost) (args : Static.Admissible p f a.args)
    (time : cost ≤ a.budget.steps) (depth : 2 ≤ a.budget.depth) (fuel : cost ≤ a.fuel) :
    ∃ code out c store, f.body = some code ∧ HostReserve.entry bytes a = .success out ∧
      out.state.ticks = cost ∧ out.history.length = cost ∧ out.memory.next + 1 = a.next + code.length ∧
      out.memory.host.world = a.world ∧ out.memory.host.tape = a.tape ∧
      StaticFlow.Origin.lengths ⟨f,a.args⟩ p out.memory.host.calls ∧
      Raw.beginAt machine p a.fid = some c ∧ Calls.prepare p f a.args = some store ∧
      Raw.Full.Correct machine (HostReserve.engine obs a.oracle) p f a.budget c (HostBox.start a f store) out ∧
      (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
      ∃ issued, (HostBox.start a f store).stock = issued ++ out.memory.stock ∧
        BoxOracle.grants a.oracle out.memory.next = BoxOracle.grants a.oracle a.next + issued.length ∧
        (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
          (Calls.seen (Calls.viewsOf f) 0 a.args ++ issued) := by
  obtain ⟨code,out,body,ran,ticks,hist,cursor,world,tape,long⟩ := total read index ok args time depth fuel
  obtain ⟨p',f',c,store,same,fn,start,prep,correct,_,unique,counts⟩ := HostReserve.fromBytes ran
  rw [read] at same
  cases same
  rw [index] at fn
  cases fn
  exact ⟨code,out,c,store,body,ran,ticks,hist,cursor,world,tape,long,start,prep,correct,unique,counts⟩

end Makoto.S1.HostReserve.StaticBox.Series
