import HostWorkerSharedReceive
import HostCellWorkerAction

/-! Nonpositive receive closes the same captured socket. The actual
    service suffix copies the host status before requesting the atomic
    increment, under every supported scheduler task identifier. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (perform install origin runs matchesAdvice Mem)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {obs : Machine.Obs}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}

variable {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

variable {loc : Nat → Span} {counter : EchoCounter.Site → Stmt} {t : Store}

def second (w : Start) (x : Int) := (w.data.host.tape 1 (EchoClose.net x)).val

def closed (w : Start) (x : Int) (t : Store) : Mem :=
  ⟨HostLive.Machine.put w.data.host.calls (EchoClose.saved t (second w x).status),
    EchoClose.charged (after w x t).world, HostLive.Machine.tail (after w x t).tape⟩

def resume (w : Start) (body : EchoStart.Body) (x : Int) (t : Store) :=
  WorkerTurn.save (closing w body x t) (WorkerTurn.control w body) (closed w x t)

theorem close [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x y) :
    perform p WorkerTurn.endOps (after w x t) = some (closed w x t) := by
  have id : w.data.host.calls.live.fid = 7 := by rw [call.carried.service]
  have views : w.data.host.calls.live.views = [] := by rw [call.carried.service]
  have who : EchoReceive.Caller p g w.data.host.calls :=
    ⟨sites.worker,id,views,worker.receive.types⟩
  have run := sites.netStep live id views (after w x t).world (after w x t).tape
  have ops := live.steps (w := (after w x t).world) (old := 0) sites.shape
    (w.data.host.tape 1 (EchoClose.net x)).property (by decide)
  exact runs (.step run (.step (EchoReceive.ordinary who rfl ops.copyClose) (.done _)))

theorem issued [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x y)
    (accepted : EchoClose.accepts p = true) (room : 20 ≤ b.steps) :
    WorkerTurn.finishAt b p (closing w body x t) =
      some (.atomic 2 3 (EchoCounter.op .service (resume w body x t))) := by
  have run := close call worker sites live
  have atEnd := WorkerTurn.cursorAt room sites w
  simp only [WorkerTurn.finishAt,accepted,guard,if_true,pure,Option.bind_eq_bind,
    Option.bind_some,closing,install,run,atEnd]
  rfl

theorem atomic {i : Nat} {r : Table} {m : Mutex.Machine} {old : Int}
    {out : Choices.State} (wrap : m.wrap 3 = AtomicWords.add)
    (found : r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word old⟩) :
    Tasks.Fire m r i 14 (.atomic 2 3 (EchoCounter.op .service (resume w body x t))) out ↔
      out = .running ((r.resume i 14 (resume w body x t 35 (EchoCounter.word old))).replaceCell 2
        (some ⟨.atomic,3,EchoCounter.word ((old+1) % (2:Int)^64)⟩)) := by
  rw [EchoCounter.transition wrap found]
  simp [EchoCounter.after,EchoCounter.update,EchoCounter.increments,EchoCounter.dst,Raw.Full.wrap]

#print axioms close
#print axioms issued
#print axioms atomic
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
