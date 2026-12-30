import HostMixedShutdownAnswer

/-! Execute break, the two drops and return on the final four ticks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
open Mutex.Accept
open Listener.Positive
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {p : Schema.Program} {f : Schema.Func} {body : Raw.Block} {fd x : Int}
    {cap total n i : Nat} {b : Raw.Budget} {s : Store} {v w a : Mutex.Start}

variable {z : Spans}

theorem leaving (p : Schema.Program) (body : Raw.Block) (z : Spans) (paid : n < b.steps) :
    Raw.step Raw.machine p b {} (branchAt body z true n) =
      ⟨.brk,.running,cursor body 25 [] (n+1)⟩ := by
  have fetch : Raw.machine.fetch ⟨leave z,0⟩ =
      some (⟨.Break 0,71,z.leave⟩,⟨leave z,1⟩) := rfl
  simp only [Raw.step,branchAt,cursor,Raw.dispatch,fetch,Raw.fetch,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,ite_true,show ¬ n+1 > b.steps by omega]
  rfl

theorem dropStep {index site : Nat} {loc : Span} (p : Schema.Program)
    (read : body[i]? = some ⟨.Drop ⟨index,[]⟩,site,loc⟩) (paid : n < b.steps) :
    dropping (cursor body i [] n) site index = true ∧
    Raw.step Raw.machine p b {} (cursor body i [] n) =
      ⟨.next,.running,cursor body (i+1) [] (n+1)⟩ := by
  have fetch : Raw.machine.fetch ⟨body,i⟩ =
      some (⟨.Drop ⟨index,[]⟩,site,loc⟩,⟨body,i+1⟩) := by
    simp [Raw.machine,Raw.advance,read]
  simp only [dropping,Raw.step,cursor,Raw.dispatch,fetch,Raw.fetch,Raw.locking,beq_self_eq_true,
    Bool.false_and,Bool.false_eq_true,ite_false,show ¬ n+1 > b.steps by omega]
  exact ⟨rfl,rfl⟩

theorem returnStep {loc : Span} (p : Schema.Program)
    (read : body[27]? = some ⟨.Return (some (.Const (.Int "0" .U8))),76,loc⟩)
    (paid : n < b.steps) :
    returning (cursor body 27 [] n) = true ∧
    Raw.step Raw.machine p b {} (cursor body 27 [] n) =
      ⟨.ret,.returned,cursor body 28 [] (n+1)⟩ := by
  have fetch : Raw.machine.fetch ⟨body,27⟩ =
      some (⟨.Return (some (.Const (.Int "0" .U8))),76,loc⟩,⟨body,28⟩) := by
    simp [Raw.machine,Raw.advance,read]
  simp only [returning,Raw.step,cursor,Raw.dispatch,fetch,Raw.fetch,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,show ¬ n+1 > b.steps by omega]
  exact ⟨trivial,rfl⟩

theorem Choice.endAt (h : Choice p f body z v fd cap total true) (src : Layout p f body z)
    (time : v.ctrl.ticks + 4 ≤ b.steps) :
    Listener.Positive.endAt p b v = some (cursor body 28 [] (v.ctrl.ticks+4),droppedSlots v) := by
  obtain ⟨_,_,_,one,two,last⟩ := src.drops
  have first : Raw.step Raw.machine p b {} v.ctrl =
      ⟨.brk,.running,cursor body 25 [] (v.ctrl.ticks+1)⟩ := by
    rw [h.ctrl]
    exact leaving p body z (by omega : v.ctrl.ticks < b.steps)
  have atomic := dropStep p one (by omega : v.ctrl.ticks+1 < b.steps)
  have mu := dropStep p two (by omega : v.ctrl.ticks+1+1 < b.steps)
  have ret := returnStep p last (by omega : v.ctrl.ticks+1+1+1 < b.steps)
  change _ ∧ Raw.step Raw.machine p b {} _ =
      ⟨.next,.running,cursor body 26 [] (v.ctrl.ticks+1+1)⟩ at atomic
  change _ ∧ Raw.step Raw.machine p b {} _ =
      ⟨.next,.running,cursor body 27 [] (v.ctrl.ticks+1+1+1)⟩ at mu
  simp only [Listener.Positive.endAt,h.selected,h.base.caller.fn,first,atomic.1,atomic.2,
    mu.1,mu.2,h.released src,ret.1,ret.2,h.answer src.output,beq_self_eq_true,
    Option.isSome_some,Bool.and_true,guard,ite_true,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]
  simp only [cursor,show v.ctrl.ticks+1+1+1+1 = v.ctrl.ticks+4 by omega,
    beq_self_eq_true,Bool.and_true,ite_true,Option.bind_some]

theorem Choice.finish (h : Choice p f body z v fd cap total true) (src : Layout p f body z)
    (time : v.ctrl.ticks + 4 ≤ b.steps) :
    Listener.Positive.finish p b v = some (.ret (number 0 .U8)) := by
  rw [Listener.Positive.finish,h.endAt src time]
  rfl

#print axioms Choice.endAt
#print axioms Choice.finish
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
