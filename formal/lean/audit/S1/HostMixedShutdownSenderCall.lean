import HostMixedShutdownSenderContext

/-! The actual worker call is after the framing branches. Charge
    one instruction and suspend after the call, with the closure
    and all other saved frames left untouched. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Worker (IOState)
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n sent acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {code : Raw.Block}
    {frame : Func} {sp : Span} {sites : EchoFrameCall.Spans}

theorem call (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (room : 0 < h.room)
    (input : EchoFrameCall.Start s conn xs n acc) (choice : EchoFrameCall.Decision s t xs n k)
    (positive : 0 < k) (inside : k ≤ n)
    (ready : alignedService p g worker (cursor saved body inner j) (data h t w) = true)
    (fn : sender.body = some code) (time : j < worker.steps) :
    let first := cursor saved body inner j
    let start := entered (context saved body inner j h t) code
    Segment p g worker 1 first (data h t w) start (sending h sender t conn xs k w) ∧
      1 + Raw.rank worker start ≤ Raw.rank worker first := by
  obtain ⟨_,op⟩ := Scan.indexed (j := 35) (kind := EchoFrameCall.sendOp)
    point (by decide : 8 < 9) rfl
  have active := Continuous.active (Bool.and_eq_true_iff.mp ready).1
  have length : saved.length = h.saved.length := active.sync.1
  have depth : h.room + h.saved.length + 1 = worker.depth := active.sync.2.1
  have fits := input.ready.fits
  intro first start
  have go : (Raw.step Raw.machine p worker {} first).status = .running ∧
      (Raw.step Raw.machine p worker {} first).state = start := by
    simp only [first,cursor,EchoStart.cursor,Scan.waiting,Raw.step,Raw.dispatch,Raw.machine,
      Raw.advance,op,Option.map_some,Raw.fetch,Bool.and_false,Bool.false_eq_true,ite_false,
      Raw.plan,EchoFrameCall.sendOp,Raw.invoke,point.call.access.sendFn,fn,Raw.act,
      show ¬ j + 1 > worker.steps by omega,show ¬ saved.length + 1 ≥ worker.depth by omega]
    exact ⟨trivial,rfl⟩
  constructor
  · apply step (a := {}) ready time _ _ go
    · simp only [cursor,EchoStart.cursor,Scan.waiting,Raw.Full.place,Raw.machine,Raw.advance,op]
      exact (by decide : 35 < (47 : Nat))
    simp only [cursor,EchoStart.cursor,Scan.waiting,effectAt,Raw.machine,Raw.advance,op,Option.map_some]
    exact EchoFrameCall.sendStep who room point.call.access.sendFn point.call.access.sendInfo
      choice.toChosen.toSlots ((choice.keepOld 0 (by decide)).trans input.socket)
      ((choice.keepOld 4 (by decide)).trans input.array) choice.length
      (choice.progress (by omega) (by unfold EchoBuffer.overflow; omega))
  have shorter := Raw.decreases Raw.machine p worker {} first (by rw [go.1];rfl)
  rw [go.2] at shorter
  omega

#print axioms call
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
