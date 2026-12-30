import HostTaskVariableMeter

/-! The path, the single accepted event and the stored
    reply suffice to reproduce the read. There is no need to
    assume successful discovery or replay as an extra premise. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full
open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels.Coverage (Clock.replayAt)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Relay.Entry.Suffix (seen asked)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Discovery

variable {p : Schema.Program} {f : Func} {b u : Raw.Budget}
    {q v w : Start} {xs : List Nat} {i n : Nat} {x : Int} {flag : Bool}

structure Witness (p : Schema.Program) (b : Raw.Budget) (q : Start) (flag : Bool)
    (v : Start) (x : Int) : Prop where
  valid : eligible q = true
  steps : ∃ f xs, p.fns[10]? = some f ∧ xs.length ≤ 48 ∧ Path p b f xs q v ∧
    ∃ a r, seen b p f xs q = [(a,r)] ∧ a.call.op = .accept ∧ r.status = x
  reply : result flag v = some x
  retry : header v = flag
  events : v.data.host.world.history.length = q.data.host.world.history.length + 1
  time : q.ctrl.ticks < v.ctrl.ticks ∧ v.ctrl.ticks ≤ b.steps

theorem witness : receive p b q = some (flag,v,x) ↔ Witness p b q flag v x := by
  constructor
  · intro hit
    simp only [receive,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at hit
    obtain ⟨_,valid,f,slot,xs,found,ok⟩ := hit
    obtain ⟨len,w,path⟩ := scanned found
    simp only [checkRead,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
    obtain ⟨_,_,g,idx,u,ran,ok⟩ := ok
    cases Option.some.inj (idx.symm.trans slot)
    cases Option.some.inj (ran.symm.trans path.replay)
    split at ok <;> try contradiction
    rename_i a r log
    simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨z,status,_,⟨⟨⟨op,eq⟩,events⟩,time⟩,rfl,rfl,rfl⟩ := ok
    exact ⟨valid,⟨_,_,slot,len,path,a,r,log,op,eq⟩,status,rfl,events,time⟩
  intro h
  obtain ⟨f,xs,slot,len,path,a,r,log,op,status⟩ := h.steps
  simp only [receive,checkRead,h.valid,slot,path.found len,path.replay,log,h.retry,h.reply,
    op,status,h.events,h.time.1,h.time.2,beq_self_eq_true,Bool.and_self,guard,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,ite_true,decide_true,and_self]

theorem Witness.paid (witness : Witness p b q flag v x)
    (depth : u.depth = b.depth) (paid : v.ctrl.ticks ≤ u.steps) :
    Witness p u q flag v x := by
  refine ⟨witness.valid,?_,witness.reply,witness.retry,witness.events,witness.time.1,paid⟩
  obtain ⟨f,xs,slot,len,path,a,r,log,op,status⟩ := witness.steps
  obtain ⟨trace,same⟩ := path.paid depth paid
  exact ⟨f,xs,slot,len,trace,a,r,same.trans log,op,status⟩

theorem Witness.bound (witness : Witness p b q flag v x) : v.ctrl.ticks ≤ q.ctrl.ticks+48 := by
  obtain ⟨_,_,_,len,path,_⟩ := witness.steps
  exact Nat.le_trans path.cost.2 (Nat.add_le_add_left len _)

#print axioms witness
#print axioms Witness.paid
#print axioms Witness.bound
end Discovery
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
