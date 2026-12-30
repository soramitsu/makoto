import HostMixedShutdownParseRange
import HostMixedShutdownParseReference

/-! Keep the actual service caller, its saved frames, remaining
    room, world and host tape while scanning the measured prefix. -/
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

def context (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (h : Calls.State) (t : Store) (w : IOState emptyObs) : Scan.Nested.Context :=
  ⟨h.room-1,Complete.pending body inner 2,saved,{h.live with store := t},
    h.saved,h.input,w.world,w.tape⟩

def entered (j : Nat) (x : Scan.Nested.Context) (code : Raw.Block) : Config :=
  ⟨Raw.start machine 20 code,x.caller::x.below,j+1⟩

def localData (x : Scan.Nested.Context) (frame : Func) (xs : List Int) (n : Nat) :=
  Scan.Nested.active x (Goal.loaded frame (EchoFrameInput.args (xs.take n) 4096))

theorem safe (room : 0 < h.room) (who : EchoReceive.Caller p g h)
    (slot : p.fns[20]? = some frame)
    (ready : alignedService p g b (EchoStart.cursor saved j (Scan.waiting body inner 1))
      (data h t w) = true) :
    Scan.Nested.SafeAt p g frame b (j+1) (context saved body inner h t w) := by
  intro c m actor free shape
  have valid := activeType who ready
  simp only [alignedService,aligned,EchoStart.cursor,data,HostLive.Machine.put,
    eng,HostLive.Machine.engine,Calls.State.depth,Calls.shape,Calls.State.acts,List.all_cons,
    Bool.and_eq_true,beq_iff_eq] at ready
  obtain ⟨⟨⟨⟨⟨_,below⟩,deep⟩,_⟩,clear⟩,_,prior⟩ := ready
  have depth : h.room-1 + (h.saved.length+1)+1 = b.depth := by omega
  simp only [alignedService,aligned,Scan.Nested.shifted,Scan.Nested.Lift.embed,context,
    Scan.Nested.active,Scan.Nested.stack,Complete.pending,eng,HostLive.Machine.engine,Calls.State.depth,
    Calls.shape,Calls.State.acts,List.length_cons,List.all_cons,List.map_cons,below,who.active,
    who.fn,slot,actor,free,depth,prior,valid,shape]
  simp [clear]

theorem resume (who : EchoReceive.Caller p g h) (input : EchoFrameCall.Start s conn xs n acc) :
    Calls.resume (context saved body inner h (awaitFrame s n) w).worker (some 22) []
      (number (EchoBuffer.first xs n) .Usize) =
      some (EchoFrameCall.returned s n (EchoBuffer.first xs n)) := by
  simp [context,EchoFrameCall.returned,Calls.resume,Calls.restore,Calls.result,
    who.views,guard,input.lent.1.set (by decide : 22 ≤ 32) (EchoReceive.numberLive ..)]

theorem back (room : 0 < h.room) :
    Scan.Nested.back (context saved body inner h s w) t = data h t w := by
  unfold Scan.Nested.back context
  simp only [Nat.sub_add_cancel room]
  rfl

theorem typedResult (who : EchoReceive.Caller p g h)
    (checked : Scan.resultType p = true) (ok : typed p g (awaitFrame s n) = true) :
    typed p g (EchoFrameCall.returned s n (EchoBuffer.first xs n)) = true := by
  simp only [Scan.resultType,who.fn,Option.any_some] at checked
  have valid : Raw.Data.inRange .Usize (EchoBuffer.first xs n) = true := by
    apply (Raw.Full.rangeEq ..).mpr
    change 0 ≤ (EchoBuffer.first xs n : Int) ∧ (EchoBuffer.first xs n : Int) < 2^64
    unfold EchoBuffer.first EchoFrameInput.expected
    split <;> try split
    all_goals omega
  exact localWrite ok checked (Static.hasFits (by rfl) (.number valid))

#print axioms safe
#print axioms resume
#print axioms back
#print axioms typedResult
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Parse
