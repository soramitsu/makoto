import HostMixedShutdownWorkerCloseDecision

/-! End-to-end retirement from the shared lock when the worker is
    stopping, including the actual parser's overflow branch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Workers
open Mutex.Accept
open Duration.SharedEntry (Retirement)
variable {i tag n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {q w c : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {r t : Mutex.Table} {d : Raw.Budget} {y : Int}

open Duration.SharedEntry
variable {f g frame sender : Func} {decl : Out} {body : EchoStart.Body}
    {sp : Span} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {loc : Nat → Span} {ops : EchoCounter.Site → Stmt} {x : Int} {z : Mutex.Start}


variable {a : Store} {ticks : Nat} {got sent : Int}

theorem closeWithLock [Meaning] (call : Transfer p f g decl body worker duo x y z q w)
    (h : Walk.Layout p g body sp worker x y w)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (ok : Walk.Exit.checked p = true) (reserved : Walk.Finish.Reserved x y a)
    (owners : EchoClose.Free a) (words : Walk.Exit.Counts a got sent) (fit : typed p g a = true)
    (flag : a.locals[18]? = some (bit true))
    (depth : 4 ≤ worker.depth) (room : ticks+36+(decide (y ≠ 0)).toNat ≤ worker.steps) :
    evaluate p worker y (Walk.Exit.locked w x body a ticks) = true := by
  apply afterLock ok h call.carried words fit flag (by omega) depth
  exact closeAt (tick := ticks+26) call h.point bundle layout accepted
    (reserved.live h.range owners) fit reserved.open35 (by omega) room

theorem closeDecision [Meaning] (call : Transfer p f g decl body worker duo x y z q w)
    (h : Walk.Layout p g body sp worker x y w)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (ok : Walk.Exit.checked p = true) (reserved : Walk.Finish.Reserved x y a)
    (out : EchoFrameCall.Decision a (Walk.Scan.Decision.store w x a)
      (Walk.Scan.Decision.payload w x) (used w x) (parsedSize w x))
    (words : Walk.Exit.Counts (Walk.Scan.Decision.store w x a) got sent)
    (fit : typed p g (Walk.Scan.Decision.store w x a) = true)
    (overflow : parsedSize w x = EchoBuffer.overflow)
    (depth : 4 ≤ worker.depth) (room : ticks+36+(decide (y ≠ 0)).toNat ≤ worker.steps) :
    evaluate p worker y (Walk.Exit.locked w x body (Walk.Scan.Decision.store w x a) ticks) =
      true := by
  have flag := out.stopped
  rw [decide_eq_true overflow] at flag
  exact closeWithLock call h bundle layout accepted ok (reserved.decision w)
    out.owners words fit flag depth room

#print axioms closeWithLock
#print axioms closeDecision
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
