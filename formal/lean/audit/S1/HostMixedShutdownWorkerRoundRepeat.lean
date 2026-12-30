import HostMixedShutdownWorkerRoundInputs

/-! The parser's incomplete frame case reaches the next receive header
    with the checked data and guard invariant for one completed round. -/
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

def roundWatch (n : Nat) : Raw.EchoBudget.Guards.Watch :=
  ⟨[.seen (.receive (n-1))],[[]]⟩

def More (p : Schema.Program) (g : Func) (worker : Raw.Budget) (w : Mutex.Start)
    (body : EchoStart.Body) (x y : Int) : Prop :=
  ∀ {a bs u n tick}, Walk.Rounds.State p g x y a bs u n → 0 < n →
    Raw.EchoBudget.Guards.Ready p worker (roundWatch n) (Walk.Exit.locked w x body a tick) →
    evaluate p worker y (Walk.Exit.nextRound w x body a tick) = true

theorem repeatDecision [Meaning] (call : Transfer p f g decl body worker duo x y z q w)
    (h : Walk.Layout p g body sp worker x y w)
    (ok : Walk.Exit.checked p = true)
    (reserved : Walk.Finish.Reserved x y a) (recv : Walk.Rounds.Reusable a)
    (read : Read w x y a)
    (out : EchoFrameCall.Decision a (Walk.Scan.Decision.store w x a)
      (Walk.Scan.Decision.payload w x) (used w x) (parsedSize w x))
    (fit : typed p g (Walk.Scan.Decision.store w x a) = true)
    (zero : parsedSize w x = 0)
    (depth : 4 ≤ worker.depth)
    (ready : Raw.EchoBudget.Guards.Ready p worker Raw.EchoBudget.Guards.first
      (Walk.Exit.locked w x body (Walk.Scan.Decision.store w x a) ticks))
    (more : More p g worker w body x y) :
    evaluate p worker y (Walk.Exit.locked w x body (Walk.Scan.Decision.store w x a) ticks) =
      true := by
  have room := Walk.Scan.Decision.lockTime ready
  have flag := out.stopped
  have short : parsedSize w x ≠ EchoBuffer.overflow := by rw [zero];decide
  rw [decide_eq_false short] at flag
  have state := Walk.Rounds.state read reserved recv h.range out fit
  have words := Walk.Scan.Decision.words read out
  exact afterLock ok h call.carried words fit flag (by omega) depth
    (more state (by decide) ready)

#print axioms repeatDecision
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
