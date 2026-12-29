import HostCellRaceTape

/-! On a nonpositive first read the original counter and unit-return
    actions apply with any parser continuation. The worker tape is
    arbitrary. No scheduling decisions enter the data proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Worker.Joint.Single (cells)

variable {p : Schema.Program} {s : Chain} {launch z child w a c : Start}
  {decl : Func} {deny accept : Post.Config} {parse : Positive.Parser}
  {b : EchoStart.Body} {sp : Span}

theorem sameAction {o : Heap.Oracle} (w : Start) (cost : w.ctrl.ticks ≠ 22) :
    (Positive.host p o parse).dispatch w = (Decision.host p o).dispatch w := by
  simp only [Positive.host,Decision.host,Choices.machine]
  unfold Choices.route
  split <;> simp [Positive.handle,cost]

theorem quiet [Meaning] (checked : Decision.Checked p s launch z child decl deny accept)
    (d : Child.Dispatch p decl b z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p decl b sp)
    (parse : Positive.Parser) (tape : Tape) (o : Heap.Oracle)
    (no : (WorkerTurn.first (Positive.withTape w tape)).status ≤ 0) :
    ∃ q, Increment (driver p parse tape o) w q := by
  let u := Positive.withTape w tape
  have replay := Positive.replay d tape
  obtain ⟨_,_,_,close⟩ := checked.close
  obtain ⟨_,_,_,b',_,_,_,point⟩ := EchoHandoff.verified checked.handoff
  cases Option.some.inj (close.worker.symm.trans point.worker.receive.worker)
  have sameCode := Option.some.inj (worker.body.symm.trans point.worker.body)
  have sameBody := WorkerTurn.readback b
  rw [sameCode,WorkerTurn.readback] at sameBody
  cases sameBody
  cases Option.some.inj (close.body.symm.trans worker.body)
  obtain ⟨t,_,live,_,act⟩ := WorkerTurn.issued replay point checked.handoff close checked.accepted no
  let v := WorkerTurn.continuation u b t 35 (EchoCounter.word 0)
  have terminal := WorkerTurn.ready replay worker close checked.accepted live
    (by decide : Raw.Data.inRange .U64 0 = true)
  have done : (driver p parse tape o).dispatch v = .ret Raw.Full.unit := by
    rw [later (by change (20 : Nat) ≠ 1; decide),sameAction v (by change (20 : Nat) ≠ 22; decide),Decision.host,WorkerTurn.responds (q := v) d.held.2 rfl rfl,
      WorkerTurn.handle]
    change WorkerTurn.quietExit p v = _ at terminal
    simp [terminal,show v.ctrl.ticks = 20 from rfl]
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := d.controls
  have tick : w.ctrl.ticks = 1 := by rw [eq]; rfl
  have start : (driver p parse tape o).dispatch w =
      .atomic 2 3 (EchoCounter.op .service (WorkerTurn.continuation u b t)) := by
    rw [driver,Choices.forward d]
    have time : u.ctrl.ticks = 1 := tick
    simp only [service,tick,beq_self_eq_true,if_true]
    change Positive.handle p parse u = _
    simp [Positive.handle,WorkerTurn.handle,time]
    exact act
  refine ⟨v,done,?_⟩
  intro r slot old out
  rw [enabled slot start,Choices.increment old]
  rfl

#print axioms quiet

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
