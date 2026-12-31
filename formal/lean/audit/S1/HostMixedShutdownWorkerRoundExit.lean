import HostMixedShutdownWorkerRoundCharged

/-! Reuse the transferred worker at the world immediately before
    the last network effect. Both response branches start from
    the actual tape at the lock. -/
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

open Walk.Rounds (atLock refresh lockedAt)
open Worker (IOState)
variable {io before : IOState emptyObs} {stop : Bool}

theorem exitAt [Meaning]
    (world : io.world = Host.charge .recv before.world)
    (tape : io.tape = HostLive.Machine.tail before.tape)
    (call : Transfer p f g decl body worker duo x y z q w)
    (point : EchoStart.Worker p g body sp)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (ok : Walk.Exit.checked p = true) (reserved : Walk.Finish.Reserved x y a)
    (owners : EchoClose.Free a) (words : Walk.Exit.Counts a got sent) (fit : typed p g a = true)
    (flag : a.locals[18]? = some (bit stop))
    (depth : 4 ≤ worker.depth) (room : ticks+36+(decide (y ≠ 0)).toNat ≤ worker.steps)
    (later : stop = false →
      evaluate p worker y (Walk.Exit.nextRound (Walk.Rounds.latest w before) x body a ticks) = true) :
    evaluate p worker y (atLock w io body a ticks) = true := by
  obtain ⟨_,new⟩ := refresh call point (by omega) (by omega) (Walk.Rounds.prior w before)
  have h := Walk.layout new point bundle (by omega) (by omega)
  rw [lockedAt (x := x) world tape]
  cases stop with
  | false => exact afterLock ok h new.carried words fit flag (by omega) depth (later rfl)
  | true => exact closeWithLock new h bundle layout accepted ok reserved owners words fit flag depth room

#print axioms exitAt
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
