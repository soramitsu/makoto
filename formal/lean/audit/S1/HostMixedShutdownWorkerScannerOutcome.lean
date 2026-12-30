import HostMixedShutdownWorkerScannerContext

/-! State the first parser result at the reached suspended service.
    The result word is typed even when a full line has no delimiter. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


namespace Scan
open EchoFrameCall (headState awaitFrame checkOp frameOp)
open EchoStart (cursor)
variable {code : Raw.Block}

variable {bs : List UInt8}

def resultType (p : Schema.Program) :=
  p.fns[7]?.any fun g => EchoReceive.localType g 22 (.Int .Usize)

theorem typedResult (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (checked : resultType p = true) (ok : typed p g (lent w x t) = true) :
    typed p g (workerStore w x t) = true := by
  simp only [resultType,point.worker.receive.worker,Option.any_some] at checked
  have valid : Raw.Data.inRange .Usize (parsedSize w x) = true := by
    apply (Raw.Full.rangeEq ..).mpr
    change 0 ≤ (parsedSize w x : Int) ∧ (parsedSize w x : Int) < 2^64
    unfold parsedSize EchoFrameInput.expected
    split <;> try split
    all_goals omega
  exact localWrite ok checked (Static.hasFits (by rfl) (.number valid))

theorem replay (same : ∀ v, Raw.Represents bs v ↔ v = p)
    (ok : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (fn : frame.body = some code) (d : Child.Dispatch p g body z b duo x y q w)
    (fit : typed p g (lent w x t) = true) (read : Read w x y t) (depth : 2 < b.depth) :
    let r := frameState w x body inner frame code t
    Nested.Result p g b (context w x body inner t) r.active.ctrl r.active.data.host
      (workerStore w x t) := by
  obtain ⟨len,bytes,_,width,_⟩ := read.bytes
  have size : (prefixBytes w x).length < 2^64 := by omega
  have hit : (prefixBytes w x).take (used w x) = prefixBytes w x :=
    List.take_of_length_le (Nat.le_of_eq len)
  have slot := point.call.access.frameFn
  simp only [Parser.check,slot,Option.any_some,fn] at localOK
  have done := Nested.certified same ok slot fn localOK bytes size
    (safe point d fit depth) (resume d read)
  simp only [frameState,Positive.park,EchoFrameCall.toFrame,hit]
  exact done

theorem returned (space : 0 < w.data.host.calls.room) :
    Nested.back (context w x body inner t) (workerStore w x t) = after w x (workerStore w x t) := by
  unfold Nested.back context
  simp only [Nat.sub_add_cancel space]
  rfl

#print axioms typedResult
#print axioms replay
#print axioms returned
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
