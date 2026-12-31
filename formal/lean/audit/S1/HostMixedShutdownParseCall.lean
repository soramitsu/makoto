import HostMixedShutdownParseContext

/-! Enter function 20 from the paid instruction at PC25. The
    checked parser receives the measured prefix and the original
    remaining clock, with a suspended worker at PC26. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Parse
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
open Worker (IOState)
open Raw.EchoBudget.Guards (Watch Bound Caller Recorded)
open Raw (erase machine)
open EchoStart (cursor)
open EchoFrameCall (headState checkOp awaitFrame frameOp)
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g frame sender : Func} {b : Raw.Budget}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w : IOState emptyObs}
    {code : Raw.Block} {sp : Span} {sites : EchoFrameCall.Spans}
    {view : Watch} {bs : List UInt8}

theorem call (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (room : 0 < h.room)
    (fn : frame.body = some code) (input : EchoFrameCall.Start s conn xs n acc)
    (ready : alignedService p g b (EchoStart.cursor saved j (Scan.waiting body inner 1))
        (data h (awaitFrame s n) w) = true)
    (paid : Credit p b (EchoStart.cursor saved j (Scan.waiting body inner 1)) view) :
    let x := context saved body inner h (awaitFrame s n) w
    Passage p g b (EchoStart.cursor saved j (Scan.waiting body inner 1)) (data h (awaitFrame s n) w)
      (entered j x code) (localData x frame xs n) ∧
      Credit p b (entered j x code) (suspended view) := by
  obtain ⟨_,op⟩ := Scan.indexed (j := 25) (kind := frameOp)
    point (by decide : 1 < 9) rfl
  have active := Continuous.active (Bool.and_eq_true_iff.mp ready).1
  have length : saved.length = h.saved.length := active.sync.1
  have depth : h.room + h.saved.length + 1 = b.depth := active.sync.2.1
  have time : j < b.steps := paid.inTime op
  have slot := point.call.access.frameFn
  intro x
  refine paid.expense (a := {}) ?_ ?_ ready ?_ ?_ ?_
  · simp [spent,machine,EchoStart.cursor,Scan.waiting,Raw.advance,op,time]
  · simp only [EchoStart.cursor,Scan.waiting,Raw.Full.place,machine,Raw.advance,op]
    exact (by decide : 25 < (47 : Nat))
  · simp only [EchoStart.cursor,Scan.waiting,effectAt,machine,Raw.advance,op,Option.map_some]
    exact EchoFrameCall.frameStep who room slot point.call.access.frameInfo input.lent.2
  · simp only [EchoStart.cursor,Scan.waiting,Raw.step,Raw.dispatch,machine,
      Raw.advance,op,Option.map_some,Raw.fetch,Bool.and_false,Bool.false_eq_true,ite_false,
      Raw.plan,frameOp,Raw.invoke,slot,fn,Raw.act,
      show ¬ j + 1 > b.steps by omega,show ¬ saved.length + 1 ≥ b.depth by omega]
    exact ⟨trivial,rfl⟩
  · simp only [EchoStart.cursor,Scan.waiting,erase,machine,Raw.eraseFrame,List.map_cons,
      Raw.eraseCont,Raw.EchoBudget.Guards.atPC op,Watch.check,Bool.and_false,Bool.false_eq_true,
      ite_false,Raw.plan,frameOp,Raw.invoke,slot,fn]
    rfl

theorem original {x : Scan.Nested.Context} (ok : Raw.EchoBudget.Guards.FrameLoop.valid p = true)
    (slot : p.fns[20]? = some frame) (fn : frame.body = some code)
    (id : x.caller.fid = 7) :
    Raw.EchoBudget.Guards.FrameLoop.At p frame (erase machine (entered j x code))
      (localData x frame xs n) view := by
  simp only [Raw.EchoBudget.Guards.FrameLoop.valid,slot,Option.any_some,fn] at ok
  refine ⟨slot,?_,.start,?_,.start rfl⟩
  · exact ⟨_,_,rfl,id⟩
  simp only [erase,entered,Raw.eraseStart]
  exact .next (Raw.EchoBudget.Guards.FrameLoop.flow ok) .done

#print axioms call
#print axioms original
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Parse
