import HostWorkerSharedComplete
import HostTaskClockHandles

/-! Recover the socket and the full initial worker state from
    the first offer. Adjusting the worker budget leaves the issued
    tape, host state, local variables and both handles unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {bs : List UInt8}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {d : Clock.Delivery}

def provisionedChild (b : Raw.Budget) (d : Clock.Delivery) :=
  beginWorker b d.child d.child.data.host.tape

theorem issuedRoot {o : Heap.Oracle} {q z c : Start}
    (ok : Relay.Entry.Socket.offer p o q = some (z,c)) (b : Raw.Budget) :
    ∃ x, Relay.Entry.Socket.descriptor q = some x ∧ 0 < x ∧ Raw.Data.inRange .I64 x = true ∧
      beginWorker b c c.data.host.tape = Child.root b z duo x 0 c.ctrl := by
  simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨x,socket,_,checked,_,request,made,_,worker,sent,rfl,rfl⟩ := ok
  simp only [Relay.Entry.Socket.accepted,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pos,range⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := checked
  simp only [Mutex.Accept.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,read,rfl,rfl⟩ := made
  have tag := (HostSpawn.Decoded.prepared read).workerId
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
  obtain ⟨_,_,_,_,ctrl,opened,sent⟩ := sent
  split at sent <;> try contradiction
  cases sent
  refine ⟨x,socket,pos,range,?_⟩
  have same : Relay.holds (Relay.echo duo x 0) = Child.rights duo.mu duo.atom := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at opened
  obtain ⟨_,_,_,_,rfl⟩ := opened
  unfold Relay.initial
  rw [same,tag]
  rfl

#print axioms issuedRoot
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
