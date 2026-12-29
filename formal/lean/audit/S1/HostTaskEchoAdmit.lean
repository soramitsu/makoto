import HostTaskEchoReoffer

/-! Recover the second socket from the checked ordinary frame.
    The generic capture relay and the actual worker adapter enter
    the same child and same callee with the same host tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

open Worker.Joint.Single (cells)

namespace Again
variable {x : Int} {c t : Start} {worker : Raw.Budget} {r : Mutex.Table}

variable {g : Func} {body : EchoStart.Body} {sp : Span} {decl : Out}

theorem Offered.socket (h : Offered p o b q u c) (read : Relay.Entry.Socket.descriptor q = some x) :
    q.data.next = 2 ∧ 0 < x ∧ Raw.Data.inRange .I64 x = true ∧
    (store q).locals[26]? = some (number x .I64) ∧
    (store q).locals[27]? = some (number x .I64) ∧
    (store q).locals[21]? = some (number 0 .U64) := by
  have test := h.valid
  simp only [second,Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨⟨frame,count⟩,_⟩,_⟩,_⟩,_⟩ := test
  obtain ⟨_,_,_,stored,pos,range,saved⟩ := roots frame
  cases Option.some.inj (stored.symm.trans read)
  have size : q.data.next = 2 := by
    simp only [sharedFrame,Bool.and_eq_true,beq_iff_eq] at frame
    exact frame.1.1.1.1.1.1.1.1.1.1.1.1.1
  refine ⟨size,pos,range,saved,?_,(polling count (by decide)).1.parent⟩
  unfold Relay.Entry.Socket.descriptor at read
  split at read <;> try contradiction
  cases read
  assumption

theorem Offered.admitted [Meaning] (h : Offered p o b q u c)
    (checked : EchoParent.Launch.inspect p = some (f,decl))
    (point : EchoStart.Worker p g body sp) :
    ∃ x w, Relay.Entry.Socket.descriptor q = some x ∧
      Child.Dispatch p g body u root.budget cells x 0 c w ∧
      Relay.Entry.Socket.enter p c = some w ∧
      w.data.host.tape = q.data.host.tape := by
  obtain ⟨x,_,_,_,_,_,a,w0,read,_,_,_,_,req,sent,_⟩ := h.created
  obtain ⟨cursor,pos,range,_,conn,wake⟩ := h.socket read
  have shared : EchoShared.check p = true := by
    simp only [EchoParent.Launch.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Raw.Full.Static.guarded,Bool.and_eq_true] at checked
    exact checked.choose_spec.1.1
  have atFork : EchoParent.Fork p cells x 0 (store q) :=
    ⟨conn,wake,by omega,range,by decide,EchoParent.parentReady shared cells range (by decide)⟩
  have issued := EchoParent.Launch.delivers checked atFork
  obtain ⟨child,w,made,entered,d⟩ :=
    Child.handoff issued point u root.budget (by decide) (by decide)
  have same := Relay.echoExact point (by decide) made entered d
  have good : Relay.admissible p a 4 7 (Relay.echo cells x 0) root.budget = true := by
    cases h : Relay.admissible p a 4 7 (Relay.echo cells x 0) root.budget <;> try rfl
    rw [Relay.run,h] at sent
    contradiction
  have ready := Relay.echoReady (b := root.budget) point range
    (y := 0) (by decide) (by decide) cells
  rw [Relay.run,ready] at same
  rw [Relay.run,good,req.workerId] at sent
  cases Option.some.inj (same.symm.trans sent)
  have atTwo : c.data.next = 2 := by
    rw [Relay.Entry.Socket.cursor made,h.unchanged.1,cursor]
  exact ⟨x,w0,read,d,Relay.Entry.Socket.entering point d entered atTwo pos,
    d.stable.2.2.1.trans (by rw [h.unchanged.1])⟩

#print axioms Offered.socket
#print axioms Offered.admitted
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
