import HostWorkerSharedActivate
import HostCellWorkerReceive

/-! Start at the original shared closure, recheck its actual arguments
    and worker budget, and run the decoded worker through its first loop
    guard. The saved closure, both handles and the caller tape stay live. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (perform install origin runs matchesAdvice Mem)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {obs : Machine.Obs}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}

def begin (p : Schema.Program) (b : Raw.Budget) (q : Start) :
    Option (Start × Int × EchoStart.Body × Span) := do
  let (x,_) ← capture q
  let w ← activate p b q
  let (body,sp) ← origin w.ctrl
  let m ← perform p (EchoStart.initOps body.loop) w.data.host
  let c ← EchoStart.run p b [{},{},{},{}] w.ctrl
  let .ok ⟨t,a,none⟩ := HostLive.Machine.perform p m (.Let 7 EchoStart.check) | none
  let .ok ⟨u,d,none⟩ := (HostLive.Machine.engine emptyObs).branch t (.Copy 7) | none
  guard (matchesAdvice a {} && matchesAdvice d {condition := true})
  let e ← EchoStart.run p b (EchoStart.headChoices true) c
  let h ← EchoStart.run p b (EchoStart.bodyChoices false) e
  return (install w h u,x,body,sp)

def prior (w : Start) (body : EchoStart.Body) (x y : Int) : Start :=
  install w (EchoStart.cursor w.ctrl.saved 11 (body.inside 4))
    ⟨HostLive.Machine.put w.data.host.calls (EchoStart.guarded (EchoStart.initialized x y) 0),
      w.data.host.world,w.data.host.tape⟩

theorem originAt [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp) : origin w.ctrl = some (body,sp) := by
  obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := call.carried.controls
  rw [ctrl]
  change (do
    let loc ← WorkerTurn.spanAt ((body.loop.tail.take 9).map fun (x : Schema.Stmt) => (x.site,x.kind))
    return (body,loc)) = _
  rw [worker.continuation]
  rfl

theorem enter [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp) (pos : 0 < x) (waiter : y = 0 ∨ y = 1)
    (room : 11 ≤ b.steps) :
    begin p b q = some (prior w body x y,x,body,sp) ∧
      EchoStart.Round (EchoStart.initialized x y) x (EchoStart.bytes 4096) 0 0 := by
  obtain ⟨read,launch⟩ := accepts call worker pos waiter
  have top := originAt call worker
  obtain ⟨init,control,visit⟩ := call.carried.begin worker room
  rw [← call.carried.stable.2.1,← call.carried.stable.2.2.1] at visit init
  have branch := visit.guardControl
  have loop := (visit.body (by decide)).1
  simp only [show decide (0 < 1000000 : Prop) = true from rfl,
    show decide (0 = (4096 : Nat)) = false from rfl, if_pos (by decide : 0 < (1000000 : Nat)),
    if_neg (by decide : 0 ≠ (4096 : Nat))] at branch loop
  refine ⟨?_,visit.input⟩
  simp only [begin,read,launch,Option.bind_eq_bind,Option.bind_some,top,runs init,control,
    visit.guardRun,visit.decision,branch,loop]
  rfl

#print axioms originAt
#print axioms enter
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
