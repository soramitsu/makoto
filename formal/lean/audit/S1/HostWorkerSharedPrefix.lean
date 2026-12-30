import HostWorkerSharedClose

/-! Read exactly one reply in the live worker. A positive result
    hands off a nonempty buffer to the frame loop. A nonpositive
    one issues close followed by the scheduler's fetch-add. -/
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

variable {loc : Nat → Span} {counter : EchoCounter.Site → Stmt} {t : Store}

structure Prefix (p : Schema.Program) (f g : Func) (decl : Out)
    (body : EchoStart.Body) (b : Raw.Budget) (x y : Int)
    (z q w : Start) [Meaning] : Prop where
  transferred : Transfer p f g decl body b duo x y z q w
  captured : capture q = some (x,y)
  active : activate p b q = some w
  verified : Activated p b q w
  requested : reply w x = (z.data.host.tape 0 (request x)).val
  ran : ∃ t, if 0 < (reply w x).status then
      receive p b q = some (false,opened w body x t) ∧
        EchoHandoff.Opened (EchoStart.initialized x y) t x (EchoStart.bytes 4096) 0 1 (reply w x)
    else
      receive p b q = some (true,closing w body x t) ∧
        EchoReceive.Result x (EchoStart.bytes 4096) 0 (reply w x) t ∧
        EchoHandoff.Closing (EchoStart.initialized x y) t ∧
        EchoClose.Live t x y ∧ WorkerTurn.finishAt b p (closing w body x t) =
          some (.atomic 2 3 (EchoCounter.op .service (resume w body x t)))

theorem first [Meaning] (entry : Launch.inspect p = some (f,decl))
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (closed : EchoClose.Bundle p g loc body.code counter)
    (accepted : EchoClose.accepts p = true)
    (pos : 0 < x) (signed : Raw.Data.inRange .I64 x = true) (waiter : y = 0 ∨ y = 1)
    (z : Start) (room : 22 ≤ b.steps) (depth : 1 < b.depth) :
    ∃ q w, Prefix p f g decl body b x y z q w := by
  obtain ⟨q,w,call,snap,active,valid,_⟩ :=
    starts entry point.worker pos signed waiter z (by omega : 0 < b.steps) depth
  refine ⟨q,w,call,snap,active,valid,?_,?_⟩
  · unfold reply
    rw [call.carried.stable.2.2.1]
  by_cases yes : 0 < (reply w x).status
  · obtain ⟨t,run,h⟩ := positive call point pos waiter room yes
    exact ⟨t,by rw [if_pos yes]; exact ⟨run,h⟩⟩
  obtain ⟨t,run,h,kept,live⟩ := nonpositive call point pos waiter (by omega) (by omega)
  refine ⟨t,?_⟩
  rw [if_neg yes]
  exact ⟨run,h,kept,live,issued call point.worker closed live accepted (by omega)⟩

/-- The first cut is a real execution with the same resources even
    when the worker's subsequent host and lock choices are unknown. -/
theorem Prefix.kept [Meaning] (h : Prefix p f g decl body b x y z q w) :
    ∃ done v, receive p b q = some (done,v) ∧
      v.ctrl.ticks = (if done then 17 else 22) ∧
      v.ctrl.live.fid = 7 ∧ v.ctrl.saved = w.ctrl.saved ∧
      v.aux = Child.rights duo.mu duo.atom ∧
      (store v).locals[0]? = some (number x .I64) ∧ (store v).locals[3]? = some (number y .U64) ∧
      v.data.host.tape = HostLive.Machine.tail z.data.host.tape ∧
      v.data.host.world = Host.charge (request x).call.op z.data.host.world ∧
      v.data.next = z.data.next ∧ v.data.stock = z.data.stock := by
  have d := h.transferred.carried
  obtain ⟨t,run⟩ := h.ran
  split at run
  · obtain ⟨ok,window⟩ := run
    exact ⟨false,opened w body x t,ok,rfl,rfl,rfl,d.held.2,window.args 0 (by decide),
      window.args 3 (by decide),congrArg HostLive.Machine.tail d.stable.2.2.1,
      congrArg (Host.charge (request x).call.op) d.stable.2.1,d.stable.2.2.2⟩
  obtain ⟨ok,_,close,_⟩ := run
  exact ⟨true,closing w body x t,ok,rfl,rfl,rfl,d.held.2,close.socket,close.parent,
    congrArg HostLive.Machine.tail d.stable.2.2.1,congrArg (Host.charge (request x).call.op) d.stable.2.1,
    d.stable.2.2.2⟩

#print axioms first
#print axioms Prefix.kept
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
