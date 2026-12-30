import HostMixedShutdownWorkerDecisionPath

/-! Connect the dispatch state to the sender contract and to the
    stop flag for the two early exits. -/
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

namespace Decision
open EchoFrameCall (Clear small long)
open EchoReceive (put putOther)

def payload (w : Start) (x : Int) :=
  EchoHandoff.received x (EchoStart.bytes 4096) 0 (reply w x)

def store (w : Start) (x : Int) (t : Store) :=
  if parsedSize w x = 0 then first w x t else last w x t

theorem result (read : Read w x y t) :
    parsedSize w x = EchoBuffer.first (payload w x) (used w x) := by
  have app := read.window.appended
  simp only [Nat.zero_add,EchoBuffer.view,List.take_zero,List.nil_append] at app
  exact congrArg (fun xs => EchoFrameInput.expected xs 4096) app.symm

theorem choice (read : Read w x y t) (shorter : Copied p g w x t)
    (out : Compared p g w x t) :
    EchoFrameCall.Decision t (store w x t) (payload w x) (used w x) (parsedSize w x) := by
  have same24 (i : Nat) (a : 23 ≠ i) (d : 24 ≠ i) :
      (first w x t).locals[i]? = (workerStore w x t).locals[i]? :=
    (putOther d).trans (putOther a)
  have same25 (i : Nat) (a : 23 ≠ i) (d : 24 ≠ i) (e : 25 ≠ i) :
      (second w x t).locals[i]? = (workerStore w x t).locals[i]? :=
    (putOther e).trans (same24 i a d)
  have running : (workerStore w x t).locals[18]? = some (bit false) :=
    (EchoFrameCall.same 18 (by decide)).trans read.start.running
  suffices choice : EchoFrameCall.Chosen (workerStore w x t) (store w x t) (parsedSize w x) by
    exact ⟨choice,fun i lt => (choice.keep i lt).trans (EchoFrameCall.same i (by omega)),result read⟩
  unfold store
  by_cases zero : parsedSize w x = 0
  · rw [if_pos zero]
    refine ⟨shorter.clear,fun i lt => same24 i (by omega) (by omega),?_,shorter.len,
      fun ne => (ne zero).elim,fun _ => same24 26 (by decide) (by decide)⟩
    rw [decide_eq_false (by unfold EchoBuffer.overflow; omega)]
    exact (same24 18 (by decide) (by decide)).trans running
  rw [if_neg zero]
  unfold last
  have len : (second w x t).locals[23]? = some (number (parsedSize w x) .Usize) :=
    (putOther (by decide : 25 ≠ 23)).trans shorter.len
  by_cases over : parsedSize w x = EchoBuffer.overflow
  · rw [if_pos over]
    refine ⟨out.clear.write 18 (EchoReceive.bitFree _),fun i lt =>
      (putOther (by omega : 18 ≠ i)).trans (same25 i (by omega) (by omega) (by omega)),?_,
      (putOther (by decide : 18 ≠ 23)).trans len,fun _ ne => (ne over).elim,
      fun _ => (putOther (by decide : 18 ≠ 26)).trans (same25 26 (by decide) (by decide) (by decide))⟩
    rw [decide_eq_true over]
    exact out.clear.atSlot (by decide) _
  rw [if_neg over]
  refine ⟨out.clear.write _ EchoFrameCall.freshFree,fun i lt =>
    (putOther (by omega : 26 ≠ i)).trans (same25 i (by omega) (by omega) (by omega)),?_,
    (putOther (by decide : 26 ≠ 23)).trans len,fun _ _ => out.clear.atSlot (by decide) _,
    fun bad => (bad.elim zero over).elim⟩
  rw [decide_eq_false over]
  exact (putOther (by decide : 26 ≠ 18)).trans
    ((same25 18 (by decide) (by decide) (by decide)).trans running)

#print axioms result
#print axioms choice
end Decision
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
