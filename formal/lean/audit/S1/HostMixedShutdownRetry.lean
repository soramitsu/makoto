import HostMixedShutdownPark

/-! Both wake results are delivered and copied before the next atomic request. -/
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

def replies (s : Store) (x : Int) :=
  EchoReceive.put (EchoReceive.put s 48 (number x .I64)) 49 (number x .I64)

theorem copied (base : Frame p f a) (src : Layout p f body z)
    (data : Count p f s fd cap total) (fits : Raw.Data.inRange .I64 x = true)
    (paid : n+2 ≤ b.steps) :
    let t := replies s x
    Count p f t fd cap total ∧ t.locals[48]? = some (number x .I64) ∧
    t.locals[49]? = some (number x .I64) ∧ t.locals[47]? = s.locals[47]? ∧
    Listener.Positive.steps b p f retrySites
      (Mutex.movedTo a (atPC body z 4 n) (EchoReceive.put s 48 (number x .I64))) =
      some (Mutex.movedTo a (atPC body z 0 (n+2)) t) := by
  let u := EchoReceive.put s 48 (number x .I64)
  have live : Count p f u fd cap total := data.status (by decide) src.result x fits
  have final : Count p f (replies s x) fd cap total := live.status (by decide) src.copy x fits
  have slot : u.locals[48]? = some (number x .I64) :=
    (EchoCounter.installed (room data src.result) (numberLive ..)).2.1
  have save : (replies s x).locals[49]? = some (number x .I64) :=
    (EchoCounter.installed (room live src.copy) (numberLive ..)).2.1
  have hold : (replies s x).locals[47]? = s.locals[47]? :=
    (putOther (by decide : 49 ≠ 47)).trans (putOther (by decide : 48 ≠ 47))
  refine ⟨final,(putOther (by decide : 49 ≠ 48)).trans slot,save,hold,?_⟩
  have read : (code z)[4]? = some ⟨.Let 49 (.Use (.Copy 48)),73,z.copy⟩ := rfl
  have eval : Raw.Full.compute u (.Use (.Copy 48)) = .ok (number x .I64,u) := by
    rw [Raw.Full.compute,EchoCounter.copied slot (numberLive ..) (EchoReceive.numberFree ..)]
    rfl
  have step := Capacity.bind (n := n) (b := b) (tail := rest body z) (xs := [0,67,67,0,67])
    (s := u) base final.toLocal read (by omega)
    (putStep base.caller (room live src.copy) eval (numberLive ..))
  exact step.trans (repeatSteps base final body z (by omega : n+1 < b.steps))

theorem Choice.retry (h : Choice p f body z v fd cap total false) (src : Layout p f body z)
    (time : v.ctrl.ticks + 3 ≤ b.steps) (code : x = 0 ∨ x = -125) :
    let value := number x .I64
    ∃ w, Listener.Positive.awake p b v value = some w ∧ Ready p f body z w fd cap total ∧
      w.ctrl.ticks = v.ctrl.ticks + 3 ∧ w.aux = v.aux := by
  have fits : Raw.Data.inRange .I64 x = true := by rcases code with rfl|rfl <;> decide
  have answer : (number x .I64 == codes.ok || number x .I64 == codes.cancelled) = true := by
    rcases code with rfl|rfl <;> decide
  obtain ⟨data,result,save,hold,seq⟩ := copied h.base src h.data fits
    (by omega : v.ctrl.ticks+1+2 ≤ b.steps)
  let w := Mutex.movedTo v (atPC body z 0 (v.ctrl.ticks+3)) (replies (store v) x)
  let c := atPC body z 4 (v.ctrl.ticks+1)
  have path : Listener.Positive.steps b p f retrySites
      (deliver v c (number x .I64)) = some w := carrySteps seq v.aux
  have ready : Ready p f body z w fd cap total := ⟨h.moved data _,rfl⟩
  have whereAt : place Raw.machine w.ctrl.live.stack = 68 := rfl
  have seen : w.aux 17 = some (.shared (.atomic 2)) := by
    rcases ready.held with eq|eq <;> rw [eq] <;> rfl
  have poll : pollSite w = true := by rw [pollSite,seen]; rfl
  have tick : w.ctrl.ticks = v.ctrl.ticks + 3 := rfl
  change (store w).locals[48]? = _ at result
  change (store w).locals[49]? = _ at save
  have flag : (store w).locals[47]? = some (bit false) := hold.trans h.flag
  refine ⟨w,?_,ready,tick,rfl⟩
  have park : Listener.Positive.park p b v = some c := h.park src (by omega)
  simp only [Listener.Positive.awake,answer,park,h.atLimit,h.base.caller.fn,path,whereAt,poll,
    ready.running ready.ctrl,ready.sameValues,result,save,flag,tick,guard,beq_self_eq_true,
    Bool.and_true,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

#print axioms copied
#print axioms Choice.retry
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
