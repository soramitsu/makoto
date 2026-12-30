import HostMixedShutdownChoice

/-! The return value, owner check and both shared handle drops. -/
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

private theorem noSaved (p : Schema.Program) (m : Calls.State) (saved : m.saved = []) :
    Calls.answer p m m.live.store (number 0 .U8) =
      .ok {data := m,result := some (number 0 .U8)} := by
  cases m
  cases saved
  rfl

theorem Live.answer (h : Live p f v fd cap total) (out : f.ret = .Int .U8) :
    Listener.Positive.answered p v = true := by
  have fid : v.data.host.calls.live.fid = 10 := h.base.caller.active
  have saved : v.data.host.calls.saved = [] := h.base.saved
  have views : v.data.host.calls.live.views = [] := h.base.caller.views
  have back : v.data.host.calls.live.back = [] := h.base.back
  have answer : Machine.perform p v.data.host (.Return (some (.Const (.Int "0" .U8)))) =
      .ok {data := v.data.host,result := some (number 0 .U8)} := by
    have read : Raw.Full.readOperand (store v) (.Const (.Int "0" .U8)) =
        some (number 0 .U8,store v) := by cbv
    change Raw.Full.readOperand v.data.host.calls.live.store _ = _ at read
    have lookup : p.fns[v.data.host.calls.live.fid]? = some f := by
      rw [fid,h.base.caller.fn]
    have top : Calls.answer p v.data.host.calls (store v) (number 0 .U8) =
        .ok {data := v.data.host.calls,result := some (number 0 .U8)} :=
      noSaved p v.data.host.calls saved
    simp only [Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Calls.perform,
      lookup,must,_root_.Bind.bind,Except.bind,require,
      Calls.touched,read,top,Machine.ordinary]
    rfl
  have free : Calls.seen [] 0 v.data.host.calls.live.store.locals = [] :=
    Decision.noOwners h.data.toClean
  simp only [Listener.Positive.answered,answer,beq_self_eq_true,Calls.finish,saved,views,back,
    List.map_nil,List.append_nil,free,List.isEmpty_nil,fid,h.base.caller.fn,out,numberLive]
  rfl

def droppedSlots (v : Mutex.Start) :=
  FixedSlots.update (FixedSlots.update v.aux (some 17)) (some 12)

theorem Live.released (h : Live p f v fd cap total) (src : Layout p f body z) :
    Listener.Positive.dropBoth f v.aux = some (droppedSlots v) := by
  have atom : v.aux 17 = some (.shared (.atomic 2)) := by
    rcases h.held with eq|eq <;> rw [eq] <;> rfl
  have mu : FixedSlots.update v.aux (some 17) 12 = some (.shared (.mutex 1)) := by
    rcases h.held with eq|eq <;> rw [eq] <;> rfl
  simp only [Listener.Positive.dropBoth,atom,src.atomic,src.mutex,mu,beq_self_eq_true,guard,
    ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

theorem Live.cleared (h : Live p f v fd cap total) :
    droppedSlots v = Mutex.prior ∨
    droppedSlots v = setSlot Mutex.prior 38 (some (.record 3 [])) := by
  rcases h.held with eq|eq
  · left
    funext i
    by_cases atom : i = 17
    · subst i; rfl
    by_cases mutex : i = 12
    · subst i; rfl
    simp [droppedSlots,FixedSlots.update,eq,Mutex.Accept.fixed,EchoShared.install,setSlot,
      atom,mutex]
  · right
    funext i
    by_cases atom : i = 17
    · subst i; rfl
    by_cases mutex : i = 12
    · subst i; rfl
    simp [droppedSlots,FixedSlots.update,eq,Mutex.Accept.fixed,EchoShared.install,setSlot,
      atom,mutex]

#print axioms Live.answer
#print axioms Live.released
#print axioms Live.cleared
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
