import HostMixedShutdownWorkerRoundState

/-! Reconstitute all receive inputs from the actual post-parser store.
    The buffer, number of used bytes and round counter are inherited. -/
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


namespace Rounds
open EchoStart (cursor)
variable {tick index : Nat} {bs : Host.Bytes}
open EchoReceive (put putOther)
open Finish (Reserved)


theorem received [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (h : Layout p g body sp b x y w) (tested : statusTypes p = true) (types : extentTypes p = true)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (room : 22 ≤ b.steps)
    (yes : 0 < (reply w x).status)
    (hit : receive p b q = some (false,opened w body x t)) :
    Reusable t := by
  have eff := h.passing tested yes
  have done := h.counted point eff types yes
  have reset := h.reset point done.clear done.typedGot
  have ran := openedAt call point h (eff.trace done reset) pos waiter room yes
  rw [sameStore hit ran]
  exact opening w x y

theorem Reusable.returned (h : Reusable t) (w : Start) (x : Int) :
    Reusable (workerStore w x t) := by
  have head := h.write (i := 19) (by decide) (bit (decide (0 < used w x)))
  exact (head.range (used w x)).write (i := 22) (by decide) (number (parsedSize w x) .Usize)

theorem Reusable.decision (h : Reusable t) (w : Start) (x : Int) :
    Reusable (Scan.Decision.store w x t) := by
  have len := (h.returned w x).write (i := 23) (by decide) (number (parsedSize w x) .Usize)
  have small := len.write (i := 24) (by decide) (bit (decide (parsedSize w x = 0)))
  have large := small.write (i := 25) (by decide)
    (bit (decide (parsedSize w x = EchoBuffer.overflow)))
  rw [Scan.Decision.store]
  split
  · exact small
  rw [Scan.Decision.last]
  split
  · exact large.write (i := 18) (by decide) (bit true)
  exact large.write (i := 26) (by decide) EchoSend.fresh

def bytes (w : Start) (x : Int) :=
  (EchoReceive.output x (EchoStart.bytes 4096) 0 (reply w x)).buf

theorem state (read : Read w x y t) (h : Reserved x y t) (recv : Reusable t)
    (signed : Raw.Data.inRange .I64 x = true)
    (out : EchoFrameCall.Decision t (Scan.Decision.store w x t)
      (Scan.Decision.payload w x) (used w x) (parsedSize w x))
    (fit : typed p g (Scan.Decision.store w x t) = true) :
    State p g x y (Scan.Decision.store w x t) (bytes w x) (used w x) 1 := by
  have start := Scan.Decision.initial read
  have live := h.decision w
  have next := recv.decision w x
  have same : HostLive.encode (bytes w x) = EchoParse.input (Scan.Decision.payload w x) := by
    change HostLive.encode (bytes w x) = EchoParse.input (HostBuffers.integers (bytes w x))
    simp [HostLive.encode,EchoParse.input,HostBuffers.integers,List.map_map,Function.comp_def]
  refine ⟨⟨⟨out.toFree,live.socket,signed,?_,(out.keepOld 5 (by decide)).trans start.used,
    start.ready,next.slot,next.tickets⟩,(out.keepOld 6 (by decide)).trans read.rounds,by decide⟩,
    live,fit⟩
  rw [same]
  exact (out.keepOld 4 (by decide)).trans start.array

#print axioms received
#print axioms Reusable.returned
#print axioms Reusable.decision
#print axioms state
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
