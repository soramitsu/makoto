import HostMixedShutdownWorkerRoundContinue
import HostMixedShutdownWorkerRoundExit

/-! After an arbitrary number of sends the cursor, world and
    tape match a fresh transfer. Reuse the next round's proof
    only when the lock callback observes a false stop flag. -/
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



variable {a : Store} {ticks : Nat}

variable {bs : Host.Bytes} {index : Nat}
open Walk.Rounds (reentry)
open Worker (IOState)
variable {io : IOState emptyObs} {stop : Bool} {got sent : Int}

theorem lockRound [Meaning] (call : Transfer p f g decl body worker duo x y z q w)
    (point : EchoStart.Worker p g body sp)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (ok : Walk.Exit.checked p = true) (depth : 4 ≤ worker.depth)
    (future : AllAt p f g decl body worker x y n)
    (charged : Walk.Rounds.Charged io) (fit : typed p g a = true)
    (reserved : Walk.Finish.Reserved x y a) (owners : EchoClose.Free a)
    (words : Walk.Exit.Counts a got sent) (flag : a.locals[18]? = some (bit stop))
    (paid : Walk.Send.Credit p worker (EchoStart.cursor w.ctrl.saved ticks (body.inside 16)) (roundWatch n))
    (reused : stop = false → ∃ bs u, EchoStart.Round a x bs u n) :
    evaluate p worker y (Walk.Rounds.atLock w io body a ticks) = true := by
  obtain ⟨before,world,tape⟩ := charged
  have ready : Raw.EchoBudget.Guards.Ready p worker (roundWatch n)
      (Walk.Exit.locked (Walk.Rounds.latest w before) x body a ticks) := paid
  have room := (Walk.Rounds.budget (Walk.Exit.code point ok) bundle ready).2
  have small : (decide (y ≠ 0)).toNat ≤ 1 := by cases decide (y ≠ 0) <;> decide
  refine exitAt world tape call point bundle layout accepted ok reserved owners words fit flag
    depth (by omega) ?_
  intro go
  obtain ⟨bs,u,again⟩ := reused go
  obtain ⟨_,updated⟩ := Walk.Rounds.refresh call point (by omega) (by omega) (Walk.Rounds.prior w before)
  exact future updated (bs := bs) (index := u) ⟨again,reserved,fit⟩ ready

#print axioms lockRound
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
