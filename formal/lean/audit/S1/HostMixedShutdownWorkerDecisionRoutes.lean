import HostMixedShutdownWorkerCloseLock
import HostMixedShutdownWorkerDecisionSend

/-! Overflow closes the worker at its actual return clock.
    An incomplete prefix needs the next receive round. A complete
    prefix needs the continuation after the verified send. -/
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

open Walk.Scan.Decision (paths lockTime words)
open Raw.EchoBudget.Guards (draining)
variable {j : Nat}

def Writes (p : Schema.Program) (b : Raw.Budget) (w : Mutex.Start) (x y : Int)
    (body : EchoStart.Body) (inner : EchoHandoff.Inner) (a : Store) (j : Nat) : Prop :=
  (0 < parsedSize w x → parsedSize w x ≤ used w x →
    ∀ sender, p.fns[5]? = some sender →
    ∀ world count record tick,
    Walk.Send.Receipt p sender w.data.host.calls x (Walk.Scan.Decision.payload w x) (used w x)
      (parsedSize w x) 0 (Walk.Scan.Decision.store w x a) (Walk.Scan.Decision.io w x) world count record →
    j+6+1 < tick → tick ≤ b.steps →
    Raw.EchoBudget.Guards.Ready p b (draining (used w x)) (Walk.Scan.Decision.sent w x body inner a world count record tick) →
    evaluate p b y (Walk.Scan.Decision.sent w x body inner a world count record tick) = true)

def Pending (p : Schema.Program) (b : Raw.Budget) (w : Mutex.Start) (x y : Int)
    (body : EchoStart.Body) (inner : EchoHandoff.Inner) (a : Store) (j : Nat) : Prop :=
  (parsedSize w x = 0 →
    Raw.EchoBudget.Guards.Ready p b Raw.EchoBudget.Guards.first (Walk.Exit.locked w x body (Walk.Scan.Decision.store w x a) (j+4)) →
    evaluate p b y (Walk.Exit.locked w x body (Walk.Scan.Decision.store w x a) (j+4)) = true) ∧
  Writes p b w x y body inner a j

theorem continueZero (h : Walk.Layout p g body sp worker x y w)
    (child : Child.Dispatch p g body z worker duo x y q w) (ok : Walk.Exit.checked p = true)
    (read : Duration.SharedEntry.Read w x y a)
    (out : EchoFrameCall.Decision a (Walk.Scan.Decision.store w x a) (Walk.Scan.Decision.payload w x)
      (used w x) (parsedSize w x))
    (fit : typed p g (Walk.Scan.Decision.store w x a) = true) (zero : parsedSize w x = 0)
    (ready : Raw.EchoBudget.Guards.Ready p worker Raw.EchoBudget.Guards.first (Walk.Exit.locked w x body (Walk.Scan.Decision.store w x a) ticks))
    (depth : 4 ≤ worker.depth)
    (later : evaluate p worker y (Walk.Exit.nextRound w x body (Walk.Scan.Decision.store w x a) ticks) = true) :
    evaluate p worker y (Walk.Exit.locked w x body (Walk.Scan.Decision.store w x a) ticks) = true := by
  have time := lockTime ready
  have flag := out.stopped
  rw [decide_eq_false (by unfold EchoBuffer.overflow;omega : parsedSize w x ≠ EchoBuffer.overflow)] at flag
  exact afterLock ok h child (words read out) fit flag (by omega) depth later

variable {bs : List UInt8}

theorem dispatched [Meaning] (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (verified : EchoSend.verify bs = true) (checked : Walk.Send.check p = true)
    (flow : Raw.EchoBudget.Guards.SendLoop.valid p = true)
    (call : Transfer p f g decl body worker duo x y z q w)
    (h : Walk.Layout p g body sp worker x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (ok : Walk.Exit.checked p = true) (reserved : Walk.Finish.Reserved x y a)
    (read : Duration.SharedEntry.Read w x y a)
    (out : EchoFrameCall.Decision a (Walk.Scan.Decision.store w x a) (Walk.Scan.Decision.payload w x)
      (used w x) (parsedSize w x))
    (fit : typed p g (Walk.Scan.Decision.store w x a) = true) (depth : 4 ≤ worker.depth)
    (ready : Raw.EchoBudget.Guards.Ready p worker (draining (used w x)) (Walk.Scan.resumed w x body inner a j))
    (rest : Pending p worker w x y body inner a j) :
    evaluate p worker y (Walk.Scan.Decision.output w x body inner a j) = true := by
  have avail := (paths point ready).2
  by_cases zero : parsedSize w x = 0
  · have hit := rest.1 zero (avail _ (by omega))
    simp only [Walk.Scan.Decision.output,Walk.Scan.Decision.elapsed,if_pos zero,if_pos (Or.inl zero :
      parsedSize w x = 0 ∨ parsedSize w x = EchoBuffer.overflow)]
    exact hit
  by_cases over : parsedSize w x = EchoBuffer.overflow
  · have time := lockTime (avail (j+7) (by omega))
    simp only [Walk.Scan.Decision.output,Walk.Scan.Decision.elapsed,if_neg zero,if_pos over,if_pos (Or.inr over :
      parsedSize w x = 0 ∨ parsedSize w x = EchoBuffer.overflow)]
    have small : (decide (y ≠ 0)).toNat ≤ 1 := by cases decide (y ≠ 0) <;> decide
    exact closeDecision call h bundle layout accepted ok reserved out (words read out) fit over
      depth (by omega)
  have bounded := not_or.mpr ⟨zero,over⟩
  obtain ⟨pos,inside⟩ := Walk.Scan.Decision.within read out bounded
  obtain ⟨world,count,record,tick,steps,receipt,lo,hi,prior,paid⟩ :=
    Walk.Scan.Decision.send same verified checked flow point h call.carried (by omega)
      read out fit ready bounded
  have later := rest.2 pos inside sender point.call.access.sendFn world count record tick receipt lo hi paid
  obtain ⟨n,hit⟩ := evaluated.mp later
  exact evaluated.mpr ⟨n,rewind prior hit⟩

#print axioms continueZero
#print axioms dispatched
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
