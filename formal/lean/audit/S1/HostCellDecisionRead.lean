import HostCellDecisionFork
import HostCellWorkerFinish

/-! On the actual handed-off frame, prove that the first service
    selection has exactly one result and that it is a running pool.
    This covers nonpositive replies as well as successful reads. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Response (p : Schema.Program) (b : EchoStart.Body) (w : Start) (a u : Table) :=
  if 0 < (first w).status then
    ∃ t, EchoHandoff.Opened WorkerTurn.initial t 1 (EchoStart.bytes 4096) 0 1 (first w) ∧
      receive p w = some (false,WorkerTurn.opened w b t) ∧ u = a.resume 2 14 (WorkerTurn.opened w b t)
  else
    ∃ t, EchoReceive.Result 1 (EchoStart.bytes 4096) 0 (first w) t ∧ EchoClose.Live t 1 0 ∧
      receive p w = some (true,stopped w b t) ∧
      u = (a.resume 2 14 (continuation w b t 35 (EchoCounter.word 0))).replaceCell 2
        (some ⟨.atomic,3,EchoCounter.word 1⟩)

variable {p : Schema.Program} {o : Heap.Oracle} {g : Func} {b : EchoStart.Body}
    {z child w : Start} {a u : Table}

theorem Response.parent (h : Response p b w a u) : u.tasks.read 1 = a.tasks.read 1 := by
  unfold Response at h
  split at h
  · obtain ⟨_,_,_,rfl⟩ := h; rfl
  · obtain ⟨_,_,_,_,rfl⟩ := h; rfl

theorem firstAction [Meaning] {decl : Func} {loc : Nat → Span} {code : Raw.Block}
    {sites : EchoCounter.Site → Stmt} {sp : Span}
    (worker : EchoStart.Worker p g b sp) (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (ok : EchoHandoff.verify p = true) (close : EchoClose.Bundle p decl loc code sites)
    (accepted : EchoClose.accepts p = true)
    (found : a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩)
    (o : Heap.Oracle) :
    g = decl ∧ ∃ u, Response p b w a u ∧
      ∀ out, Tasks.Fire (Choices.machine p o (WorkerTurn.handle p)) a 2 14 (WorkerTurn.handle p w) out ↔
        out = .running u := by
  obtain ⟨g',frame,sender,b',_,_,_,point⟩ := EchoHandoff.verified ok
  cases Option.some.inj (close.worker.symm.trans worker.receive.worker)
  cases Option.some.inj (close.worker.symm.trans point.worker.receive.worker)
  have sameCode := Option.some.inj (worker.body.symm.trans point.worker.body)
  have sameBody := readback b
  rw [sameCode,readback] at sameBody
  cases sameBody
  cases Option.some.inj (close.body.symm.trans worker.body)
  have firstTurn : WorkerTurn.handle p w = service p w := by
    obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := d.controls
    have ticks : w.ctrl.ticks = 1 := by rw [eq]; rfl
    simp [WorkerTurn.handle,ticks]
  rw [firstTurn]
  refine ⟨rfl,?_⟩
  by_cases yes : 0 < (first w).status
  · obtain ⟨t,read,res⟩ := positive d point ok yes
    refine ⟨a.resume 2 14 (WorkerTurn.opened w b t),?_,?_⟩
    · simp only [Response,if_pos yes]
      exact ⟨t,res,read,rfl⟩
    · intro out
      have pick : service p w = .next (WorkerTurn.opened w b t) := WorkerTurn.continued read
      rw [pick]
      constructor
      · intro fire; cases fire; rfl
      · rintro rfl; exact .next
  · obtain ⟨t,res,live,read,fire⟩ := WorkerTurn.issued d point ok close accepted (by omega)
    refine ⟨(a.resume 2 14 (continuation w b t 35 (EchoCounter.word 0))).replaceCell 2
      (some ⟨.atomic,3,EchoCounter.word 1⟩),?_,?_⟩
    · simp only [Response,if_neg yes]
      exact ⟨t,res,live,read,rfl⟩
    · intro out
      rw [fire,Choices.increment found]
      rfl

#print axioms Response.parent
#print axioms firstAction
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
