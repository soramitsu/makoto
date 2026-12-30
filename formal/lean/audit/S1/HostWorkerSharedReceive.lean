import HostWorkerSharedBegin

/-! Execute the first receive for the captured descriptor. The program
    decides the branch using its own reply. Advance the original tape by
    one, charge the host effect, and keep the closure below the worker. -/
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

variable {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

def request (x : Int) := EchoReceive.site x (EchoStart.bytes 4096) 0
def reply (w : Start) (x : Int) := (w.data.host.tape 0 (request x)).val

def receive (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option (Bool × Start) := do
  let (u,x,body,sp) ← begin p b q
  let done := decide ((reply u x).status ≤ 0)
  let trace := if done then EchoReceive.path sp true else EchoHandoff.path sp
  let m ← perform p (EchoStart.roundOps body.loop.breakSpan 0 ++ trace) u.data.host
  let choices := if done then (EchoReceive.path sp true).map fun (x : Nat × StmtKind × Raw.Advice) => x.2.2
    else EchoHandoff.choices sp
  let c ← EchoStart.run p b choices u.ctrl
  return (done,install u c m)

def after (w : Start) (x : Int) (s : Store) : Mem :=
  ⟨HostLive.Machine.put w.data.host.calls s,Host.charge (request x).call.op w.data.host.world,
    HostLive.Machine.tail w.data.host.tape⟩

def opened (w : Start) (body : EchoStart.Body) (x : Int) (s : Store) :=
  install w (EchoStart.cursor w.ctrl.saved 22 (body.inside 15)) (after w x s)

def closing (w : Start) (body : EchoStart.Body) (x : Int) (s : Store) :=
  install w (EchoStart.cursor w.ctrl.saved 17 body.outside) (after w x s)

theorem positive [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (room : 22 ≤ b.steps)
    (yes : 0 < (reply w x).status) :
    ∃ t, receive p b q = some (false,opened w body x t) ∧
      EchoHandoff.Opened (EchoStart.initialized x y) t x (EchoStart.bytes 4096) 0 1
        (reply w x) := by
  obtain ⟨ready,input⟩ := enter call point.worker pos waiter (by omega)
  have id : w.data.host.calls.live.fid = 7 := by rw [call.carried.service]
  have views : w.data.host.calls.live.views = [] := by rw [call.carried.service]
  obtain ⟨_,_,t,trace,h⟩ := point.round id views input (by change 32 < 38; decide) (by decide)
    (by decide) w.data.host.world w.data.host.tape yes
  refine ⟨t,?_,h⟩
  have control := point.control (fuel := b) (ticks := 11) w.ctrl.saved room
  have done : decide ((reply (prior w body x y) x).status ≤ 0) = false :=
    decide_eq_false (Int.not_le.mpr yes)
  have actual : perform p _ (prior w body x y).data.host = some (after w x t) := runs trace
  simp only [receive,ready,Option.bind_eq_bind,Option.bind_some,done,Bool.false_eq_true,if_false,actual]
  change (do
    let c ← EchoStart.run p b (List.replicate 12 {}) (EchoStart.cursor w.ctrl.saved 11 (body.inside 4))
    return (false,install (prior w body x y) c (after w x t))) = _
  rw [control]
  rfl

theorem nonpositive [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (room : 17 ≤ b.steps)
    (no : (reply w x).status ≤ 0) :
    ∃ t, receive p b q = some (true,closing w body x t) ∧
      EchoReceive.Result x (EchoStart.bytes 4096) 0 (reply w x) t ∧
      EchoHandoff.Closing (EchoStart.initialized x y) t ∧ EchoClose.Live t x y := by
  obtain ⟨ready,input⟩ := enter call point.worker pos waiter (by omega)
  have id : w.data.host.calls.live.fid = 7 := by rw [call.carried.service]
  have views : w.data.host.calls.live.views = [] := by rw [call.carried.service]
  obtain ⟨_,_,t,trace,h,close⟩ := point.nonpositive id views input (by rfl) (by rfl)
    (by decide) (by decide) w.data.host.world w.data.host.tape no
  refine ⟨t,?_,h,close,close.socket.trans input.socket,input.signed,close.parent.trans rfl,
    close.open33,close.tickets,by rw [close.width]; exact Nat.lt_succ_self 37,close.free.owners⟩
  have control := point.exitControl (fuel := b) (ticks := 11) w.ctrl.saved room
  have done : decide ((reply (prior w body x y) x).status ≤ 0) = true := decide_eq_true no
  have actual : perform p _ (prior w body x y).data.host = some (after w x t) := runs trace
  simp only [receive,ready,Option.bind_eq_bind,Option.bind_some,done,if_true,actual]
  change (do
    let c ← EchoStart.run p b ((EchoReceive.path sp true).map fun (x : Nat × StmtKind × Raw.Advice) => x.2.2)
      (EchoStart.cursor w.ctrl.saved 11 (body.inside 4))
    return (true,install (prior w body x y) c (after w x t))) = _
  rw [control]
  rfl

#print axioms positive
#print axioms nonpositive
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
