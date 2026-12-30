import HostMixedShutdownCompare

/-! Select break or park according to the actual count in slot 22. -/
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

theorem readWord (here : (store v).locals[46]? = some (EchoCounter.word x))
    (range : 0 ≤ x ∧ x < 2^64) : loadedAt v = some x := by
  simp only [loadedAt,here,EchoCounter.word,number,decide_eq_true range]
  rfl

structure Choice (p : Schema.Program) (f : Func) (body : Raw.Block) (z : Spans)
    (v : Mutex.Start) (fd : Int) (cap total : Nat) (done : Bool) : Prop
    extends Live p f v fd cap total where
  ctrl : v.ctrl = branchAt body z done v.ctrl.ticks
  flag : (store v).locals[47]? = some (bit done)
  selected : Listener.Positive.branch v done = some ⟨cap,total,fd⟩

theorem Loaded.compare (h : Loaded p f body z v fd cap total x) (src : Layout p f body z)
    (time : v.ctrl.ticks + 2 ≤ b.steps) :
    let done := decide (x ≥ (total : Int))
    ∃ w, Listener.Positive.compareAt p b v = some (done,w) ∧
      Choice p f body z w fd cap total done ∧
      w.ctrl.ticks = v.ctrl.ticks + 2 ∧ w.aux = v.aux := by
  let done := decide (x ≥ (total : Int))
  let w := Mutex.movedTo v (branchAt body z done (v.ctrl.ticks+2)) (flagged (store v) done)
  have timeAt : w.ctrl.ticks = v.ctrl.ticks + 2 := by
    change (branchAt body z done (v.ctrl.ticks+2)).ticks = _
    cases done <;> rfl
  have data : Count p f (flagged (store v) done) fd cap total :=
    h.data.flag (by decide) (by decide) src.flag done
  have live : Live p f w fd cap total := h.moved data _
  have held : (store w).locals[46]? = some (EchoCounter.word x) :=
    (putOther (by decide : 47 ≠ 46)).trans h.word
  have flag : (store w).locals[47]? = some (bit done) :=
    (EchoCounter.installed (room h.data src.flag) (bitLive done)).2.1
  have ctrl : w.ctrl = branchAt body z done (v.ctrl.ticks+2) := rfl
  have on : Listener.Positive.active w = true := by
    unfold branchAt at ctrl
    split at ctrl <;> exact live.running ctrl
  have block : Listener.Positive.blocked w done = true := by rw [Listener.Positive.blocked,ctrl]; cases done <;> rfl
  have path : Listener.Positive.steps b p f (checkSites done) v = some w := by
    have seq := checked h.base src h.data h.word time
    have reset : Mutex.movedTo (fixedAt v) (atPC body z 1 v.ctrl.ticks) (store v) = fixedAt v :=
      congrArg (fun c => Mutex.movedTo (fixedAt v) c (store v)) h.ctrl.symm
    change Listener.Positive.steps b p f (checkSites done)
      (Mutex.movedTo (fixedAt v) (atPC body z 1 v.ctrl.ticks) (store v)) = _ at seq
    rw [reset] at seq
    exact carrySteps seq v.aux
  have site : place Raw.machine v.ctrl.live.stack = 69 := by rw [h.ctrl]; rfl
  have decision : decide (x ≥ (total : Int)) = done := rfl
  have branch : Listener.Positive.branch w done = some ⟨cap,total,fd⟩ := by
    simp [Listener.Positive.branch,on,block,live.atLimit,readWord held h.range,guard,flag,decision]
  refine ⟨w,?_,⟨live,ctrl.trans (congrArg _ timeAt.symm),flag,branch⟩,timeAt,rfl⟩
  simp [Listener.Positive.compareAt,h.running h.ctrl,site,h.atLimit,readWord h.word h.range,
    h.base.caller.fn,path,on,live.sameValues,timeAt,held,flag,block,guard,decision]

#print axioms Loaded.compare
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
