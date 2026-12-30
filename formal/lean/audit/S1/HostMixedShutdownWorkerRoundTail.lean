import HostMixedShutdownWorkerRoundBridge

/-! A depleted counter or a full buffer uses the same verified
    close. A nonpositive host reply closes on the updated tape. -/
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

theorem prefixEval {next : Mutex.Start} (path : Walk.Before p g worker n w next)
    (endAt : evaluate p worker y next = true) : evaluate p worker y w = true := by
  obtain ⟨k,ok⟩ := evaluated.mp endAt
  exact evaluated.mpr ⟨k,rewind path ok⟩

theorem finishRound [Meaning] (call : Transfer p f g decl body worker duo x y z q w)
    (point : EchoStart.Worker p g body sp)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (h : Walk.Layout p g body sp worker x y w)
    (s : Walk.Rounds.State p g x y a bs index n) (depth : 1 < worker.depth)
    (room : ticks+11 ≤ worker.steps) :
    evaluate p worker y (Walk.Finish.start w x body a ticks) = true := by
  have small : (decide (y ≠ 0)).toNat ≤ 1 := by cases decide (y ≠ 0) <;> decide
  exact closeAt call point bundle layout accepted (s.reserved.live h.range s.round.owners)
    s.fit s.reserved.open35 depth (by omega)

theorem finishReply [Meaning] {v : Mutex.Start}
    (call : Transfer p f g decl body worker duo x y z q (Walk.Rounds.later v x a))
    (point : EchoStart.Worker p g body sp)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (h : Walk.Layout p g body sp worker x y (Walk.Rounds.later v x a))
    (s : Walk.Rounds.State p g x y a bs index n) (depth : 1 < worker.depth)
    (eff : Walk.Rounds.ReadEffects p g sp (Walk.Rounds.later v x a) x bs index a)
    (no : (Walk.Rounds.response (Walk.Rounds.later v x a) x bs index).status ≤ 0)
    (room : ticks+54 ≤ worker.steps) :
    evaluate p worker y (Walk.Rounds.atRead v x body a ticks) = true := by
  have small : (decide (y ≠ 0)).toNat ≤ 1 := by cases decide (y ≠ 0) <;> decide
  have reserve := Walk.Rounds.reserved s (Walk.Rounds.later v x a)
  exact prefixEval (Walk.Rounds.endBridge h s eff no room) (closeAt call point bundle layout accepted
    (reserve.live h.range eff.free.owners) eff.typedFlag reserve.open35 depth (by omega))

#print axioms prefixEval
#print axioms finishRound
#print axioms finishReply
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
