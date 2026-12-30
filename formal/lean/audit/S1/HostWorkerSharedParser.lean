import HostWorkerSharedFrameDelivered
import HostCellParserNested

/-! Transport the certified frame execution to an arbitrary socket,
    waiter and first positive reply at the reviewed worker allowance.
    The parked caller comes from the actual transferred closure. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs root)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open Positive (Suspended park pending)
variable {p : Schema.Program} {f g frame sender : Func} {decl : Out}
    {x y : Int} {z q w : Start} {t : Store} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {code : Raw.Block} {bs : List UInt8} {s : Suspended}

def callerAt (w : Start) (x : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (t : Store) : Parser.Context :=
  ⟨pending body inner,w.ctrl.saved,
    {w.data.host.calls.live with store := EchoFrameCall.awaitFrame t (used w x)},
    w.data.host.calls.saved,w.data.host.calls.input,
    Host.charge (request x).call.op w.data.host.world,HostLive.Machine.tail w.data.host.tape⟩

def parsedSize (w : Start) (x : Int) := EchoFrameInput.expected (prefixBytes w x) 4096
def workerStore (w : Start) (x : Int) (t : Store) :=
  EchoFrameCall.returned t (used w x) (parsedSize w x)

theorem nested (same : ∀ v, Raw.Represents bs v ↔ v = p)
    (ok : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (d : Child.Dispatch p g body z root.budget duo x y q w)
    (read : Read w x y t) (entry : ParserEntry p root.budget w x y body frame inner code t s) :
    ∃ r, Parser.execute p s = some r ∧
      Parser.Valid (callerAt w x body inner t) (workerStore w x t) r := by
  obtain ⟨len,bytes,_,width,_⟩ := read.bytes
  have size : (prefixBytes w x).length < 2^64 := by omega
  have views : w.data.host.calls.live.views = [] := by rw [d.service]
  have clear : EchoFrameCall.Clear (EchoFrameCall.awaitFrame t (used w x)) := by
    simpa only [Nat.zero_add,used] using read.start.lent.1
  have resume : Calls.resume (callerAt w x body inner t).worker (some 22) []
      (number (parsedSize w x) .Usize) = some (workerStore w x t) := by
    simp [callerAt,workerStore,EchoFrameCall.returned,Calls.resume,Calls.restore,Calls.result,
      views,guard,clear.set (by decide : 22 ≤ 32) (EchoReceive.numberLive ..)]
  simp only [Parser.check,entry.slot,Option.any_some,entry.bodyAt] at localOK
  have done := Parser.certified same ok entry.slot entry.bodyAt localOK bytes size resume
  have hit : (prefixBytes w x).take (used w x) = prefixBytes w x := List.take_of_length_le (by omega)
  simp only [Parser.execute,entry.slot,Option.bind_eq_bind,Option.bind_some,entry.exactly,
    frameState,park,EchoFrameCall.toFrame,EchoFrameCall.descend,hit,d.space]
  exact done

#print axioms nested
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
