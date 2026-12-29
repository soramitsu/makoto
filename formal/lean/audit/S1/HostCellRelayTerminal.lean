import HostCellRelayJob

/-! Derive the worker progress certificate from the checked first
    observation. The counter reply resumes a service with both rights,
    whose verified local tail clears them at the unit return. The
    issued nodes can carry a different tape from the inspected nodes.
    The call and handoff must refer to the same verified worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open SharedHeap.Schedule
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Mutex.Chain} {launch z child w delivered spawned : Start}
  {decl : Func} {deny accept : Post.Config} {b : EchoStart.Body} {sp : Span}
  {bs : List UInt8}

theorem quietStep [Meaning] (checked : Decision.Checked p s launch z child decl deny accept)
    (d : Child.Dispatch p decl b delivered root.budget cells 1 0 spawned w)
    (worker : EchoStart.Worker p decl b sp) (tape : Race.Tape) (o : Heap.Oracle)
    (no : (WorkerTurn.first (Positive.withTape w tape)).status ≤ 0) :
    ∃ v, Race.Increment (Race.system p tape o) w v ∧ Holds v ∧
      WorkerTurn.quietExit p v = some (fun _ => none) := by
  let u := Positive.withTape w tape
  have replay := Positive.replay d tape
  obtain ⟨_,_,_,close⟩ := checked.close
  obtain ⟨_,_,_,_,_,_,_,point⟩ := EchoHandoff.verified checked.handoff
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
  have done : (Race.system p tape o).dispatch v = .ret Raw.Full.unit := by
    rw [Race.system,Race.later (by change (20 : Nat) ≠ 1; decide),
      Race.sameAction v (by change (20 : Nat) ≠ 22; decide),Decision.host,
      WorkerTurn.responds (q := v) d.held.2 rfl rfl,WorkerTurn.handle]
    change WorkerTurn.quietExit p v = _ at terminal
    simp [terminal,show v.ctrl.ticks = 20 from rfl]
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := d.controls
  have tick : w.ctrl.ticks = 1 := by rw [eq]; rfl
  have start : (Race.system p tape o).dispatch w =
      .atomic 2 3 (EchoCounter.op .service (WorkerTurn.continuation u b t)) := by
    rw [Race.system,Race.driver,Choices.forward d]
    have time : u.ctrl.ticks = 1 := tick
    simp only [Race.service,tick,beq_self_eq_true,if_true]
    change Positive.handle p _ u = _
    simp [Positive.handle,WorkerTurn.handle,time]
    exact act
  refine ⟨v,⟨done,?_⟩,d.held.2,terminal⟩
  intro r slot old out
  rw [Race.enabled slot start,Choices.increment old]
  rfl

theorem quiet [Meaning] (checked : Decision.Checked p s launch z child decl deny accept)
    (d : Child.Dispatch p decl b delivered root.budget cells 1 0 spawned w)
    (worker : EchoStart.Worker p decl b sp) (tape : Race.Tape) (o : Heap.Oracle)
    (no : (WorkerTurn.first (Positive.withTape w tape)).status ≤ 0) :
    Job p (Race.system p tape o) w := by
  obtain ⟨_,go,saved,exit⟩ := quietStep checked d worker tape o no
  exact .increment d.held.2 go saved exit

theorem either [Meaning] (inspected : Decision.inspect bs = some (p,s))
    (ok : Prefix.verified p = true)
    (checked : Decision.Checked p s launch z child decl deny accept)
    (d : Child.Dispatch p decl b delivered root.budget cells 1 0 spawned w)
    (worker : EchoStart.Worker p decl b sp) (tape : Race.Tape) (o : Heap.Oracle) :
    Job p (Race.system p tape o) w := by
  by_cases pos : 0 < (WorkerTurn.first (Positive.withTape w tape)).status
  · exact positive inspected ok d worker tape o pos
  exact quiet checked d worker tape o (by omega)

#print axioms quietStep
#print axioms quiet
#print axioms either
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry
