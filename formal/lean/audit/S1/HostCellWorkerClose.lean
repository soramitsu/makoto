import HostCellWorkerReceive
import EchoCloseLiveRun

/-! The ordinary worker executes the close and copies its status before
    issuing a fetch-add request. The scheduler supplies the old word
    when it fires the request, after inspecting the actual cell. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g frame sender : Func} {z child w : Start}
  {b : EchoStart.Body} {sp : Span} {frameSp : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

variable {s : Store} {loc : Nat → Span} {sites : EchoCounter.Site → Stmt}

def control (w : Start) (b : EchoStart.Body) :=
  EchoStart.cursor w.ctrl.saved 20 [.block ⟨b.code,7⟩]

private theorem guarded {α : Type} {c : Bool} {k : Unit → Option α} {x : α}
    (h : (guard c >>= k) = some x) : c = true := by
  cases c <;> first | rfl | contradiction

private theorem leaf (lookup : EchoCounter.locations p = some sites) :
    ∃ f, p.fns[21]? = some f ∧ f.body = none := by
  have ok := guarded (c := (p.fns[21]?).any (EchoCounter.decl true) &&
    (p.fns[22]?).any (EchoCounter.decl false)) (k := _) lookup
  obtain ⟨f,idx,h⟩ := (Option.any_eq_true ..).mp ((Bool.and_eq_true _ _).mp ok).1
  unfold EchoCounter.decl at h
  have a := ((Bool.and_eq_true _ _).mp h).1
  have b := ((Bool.and_eq_true _ _).mp a).1
  have d := ((Bool.and_eq_true _ _).mp b).1
  exact ⟨f,idx,Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp d).2⟩

theorem cursorAt {lim : Raw.Budget} (room : 20 ≤ lim.steps)
    (close : EchoClose.Bundle p g loc b.code sites) (w : Start) :
    EchoStart.run p lim [{},{},{}] (EchoStart.cursor w.ctrl.saved 17 b.outside) =
      some (control w b) := by
  have shape := close.shape
  simp only [EchoClose.layout,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at shape
  obtain ⟨_,g,found,⟨op,_⟩,_⟩ := shape
  have none := (HostDispatch.metadataIff.mp op).2.1
  obtain ⟨add,atomic,noBody⟩ := leaf close.locations
  have at50 : b.code[4]? = some ⟨EchoClose.close,50,loc 50⟩ := by
    rw [← Nat.add_zero 4,← List.getElem?_drop,close.suffixAt]
    rfl
  have at51 : b.code[5]? = some ⟨EchoClose.keep 33 34,51,loc 51⟩ := by
    rw [show 5 = 4 + 1 from rfl,← List.getElem?_drop,close.suffixAt]
    rfl
  have at52 : b.code[6]? = some ⟨EchoClose.fetch,52,loc 52⟩ := by
    rw [show 6 = 4 + 2 from rfl,← List.getElem?_drop,close.suffixAt]
    rfl
  simp only [EchoStart.run,EchoStart.cursor,EchoStart.Body.outside,Raw.step,Raw.dispatch,
    Raw.machine,Raw.advance,Option.map_some,Nat.reduceAdd,Raw.fetch,
    Bool.and_false,ite_false,Bool.false_eq_true,at50,at51,at52,Raw.plan,Raw.atom,
    Raw.act,EchoClose.close,EchoClose.keep,EchoClose.fetch,Raw.invoke,found,none,
    atomic,noBody,Nat.not_lt_of_ge (by omega : 18 ≤ lim.steps),
    Nat.not_lt_of_ge (by omega : 19 ≤ lim.steps),Nat.not_lt_of_ge (by omega : 20 ≤ lim.steps)]
  rfl

theorem cursor (close : EchoClose.Bundle p g loc b.code sites) (w : Start) :
    EchoStart.run p root.budget [{},{},{}] (EchoStart.cursor w.ctrl.saved 17 b.outside) =
      some (control w b) :=
  cursorAt (by decide) close w

def endOps : Ops := [(50,EchoClose.close,{}),(51,EchoClose.keep 33 34,{})]

def second (w : Start) := (w.data.host.tape 1 (EchoClose.net 1)).val

def closed (w : Start) (s : Store) : Mem :=
  ⟨HostLive.Machine.put w.data.host.calls (EchoClose.saved s (second w).status),
    EchoClose.charged (afterRead w s).world, HostLive.Machine.tail (afterRead w s).tape⟩

theorem runClose {lim : Raw.Budget} {y : Int}
    (d : Child.Dispatch p g b z lim cells 1 y child w)
    (worker : EchoStart.Worker p g b sp) (close : EchoClose.Bundle p g loc b.code sites)
    (h : EchoClose.Live s 1 y) :
    perform p endOps (afterRead w s) = some (closed w s) := by
  have id : w.data.host.calls.live.fid = 7 := by rw [d.service]
  have views : w.data.host.calls.live.views = [] := by rw [d.service]
  have who : EchoReceive.Caller p g w.data.host.calls :=
    ⟨close.worker,id,views,worker.receive.types⟩
  have run := close.netStep h id views (afterRead w s).world (afterRead w s).tape
  have ops := h.steps (w := (afterRead w s).world) (old := 0) close.shape
    (w.data.host.tape 1 (EchoClose.net 1)).property (by decide)
  exact runs (.step run (.step (EchoReceive.ordinary who rfl ops.copyClose) (.done _)))

#print axioms cursorAt
#print axioms cursor
#print axioms runClose
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
