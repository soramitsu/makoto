import HostWorkerSharedReturn
import HostWorkerSignal

/-! Read the actual old value returned by fetch-add, run the worker's
    comparison and check the source operand for the notifying arm. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (perform runs matchesAdvice Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {obs : Machine.Obs}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}

variable {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

variable {loc : Nat → Span} {counter : EchoCounter.Site → Stmt} {t : Store}

variable {old : Int}

def test (p : Schema.Program) (q : Start) : Option (Mem × Bool) := do
  let m ← perform p WorkerTurn.scalarOps q.data.host
  let .ok ⟨v,a,none⟩ := eng.branch m (.Copy 37) | none
  guard (matchesAdvice a {condition := a.condition})
  return (v,a.condition)

def resumed (w : Start) (body : EchoStart.Body) (x : Int) (t : Store) (old : Int) :=
  resume w body x t 35 (EchoCounter.word old)

theorem tested [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x y)
    (range : Raw.Data.inRange .U64 old = true) :
    let k := resumed w body x t old
    let m := returned w t x y old
    Raw.Full.assign (closed w x t).calls.live.store ⟨35,[]⟩ (EchoCounter.word old) =
      some k.data.host.calls.live.store ∧
    test p k = some (m,decide (y ≠ 0)) ∧
    readOperand m.calls.live.store (.Copy 3) = some (EchoCounter.word y,m.calls.live.store) := by
  intro k m
  have d := call.carried
  have who : EchoReceive.Caller p g w.data.host.calls :=
    ⟨sites.worker,by rw [d.service],by rw [d.service],worker.receive.types⟩
  have ops := live.steps (w := (after w x t).world) sites.shape
    (w.data.host.tape 1 (EchoClose.net x)).property range
  refine ⟨ops.storeOld,?_,ops.supplied⟩
  have localOps : perform p WorkerTurn.scalarOps k.data.host = some m :=
    runs (.step (EchoReceive.ordinary (m := w.data.host.calls) who rfl ops.copyOld)
      (.step (EchoReceive.ordinary (m := w.data.host.calls) who rfl ops.compare) (.done _)))
  have branch : Raw.Full.branch (finalStore w t x y old) (.Copy 37) =
      .ok {data := finalStore w t x y old,advice := {condition := decide (y ≠ 0)}} := ops.condition
  simp only [test,localOps,Option.bind_some,m,returned,eng,
    HostLive.Machine.engine,HostLive.Machine.put,Calls.branch,Calls.moved,require,
    bind,Except.bind,branch,HostLive.Machine.ordinary]
  simp [guard,matchesAdvice]
  <;> rfl

theorem recipient (h : readOperand (returned w t x 1 old).calls.live.store (.Copy 3) =
    some (EchoCounter.word 1,(returned w t x 1 old).calls.live.store)) :
    Signal.recipient (returned w t x 1 old) = true := by
  rw [Signal.recipient,h]
  rfl

#print axioms tested
#print axioms recipient
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
