import HostMixedShutdownWorkerCloseSlots
import HostMixedShutdownWorkerDecisionChoice

/-! The actual positive receive reserves the later close fields.
    Returning from the parser and each of its three dispatch branches
    preserves those fields, including their ticket constraints. -/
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


namespace Finish
open EchoStart (cursor)
variable {tick : Nat}


theorem received [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (h : Layout p g body sp b x y w) (tested : statusTypes p = true) (types : extentTypes p = true)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (room : 22 ≤ b.steps)
    (yes : 0 < (reply w x).status)
    (hit : receive p b q = some (false,opened w body x t)) :
    Reserved x y t := by
  have eff := h.passing tested yes
  have done := h.counted point eff types yes
  have reset := h.reset point done.clear done.typedGot
  have ran := openedAt call point h (eff.trace done reset) pos waiter room yes
  rw [sameStore hit ran]
  exact opening w x y

theorem Reserved.returned (h : Reserved x y t) (w : Start) :
    Reserved x y (workerStore w x t) := by
  have head := h.write (i := 19) (by decide) (bit (decide (0 < used w x)))
  exact (head.range (used w x)).write (i := 22) (by decide) (number (parsedSize w x) .Usize)

theorem Reserved.decision (h : Reserved x y t) (w : Start) :
    Reserved x y (Scan.Decision.store w x t) := by
  have len := (h.returned w).write (i := 23) (by decide) (number (parsedSize w x) .Usize)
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

theorem readyAfter (h : Reserved x y t) (signed : Raw.Data.inRange .I64 x = true)
    (out : EchoFrameCall.Decision t (Scan.Decision.store w x t) (Scan.Decision.payload w x) (used w x) (parsedSize w x)) :
    EchoClose.Live (Scan.Decision.store w x t) x y ∧ (Scan.Decision.store w x t).locals[35]? = some Raw.Full.empty :=
  ⟨(h.decision w).live signed out.owners,(h.decision w).open35⟩

#print axioms received
#print axioms Reserved.returned
#print axioms Reserved.decision
#print axioms readyAfter
end Finish
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
