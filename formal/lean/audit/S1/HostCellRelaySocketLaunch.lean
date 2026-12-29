import HostCellRelaySocketParent

/-! Recheck the child call on the actual saved argument frame.
    Decode the descriptor from slot zero and require the same
    scalar layout, handle identities and closure plan. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192


open SharedHeap.Schedule EchoParent
open Schedule (left book mixed Payloads)
open Continuous.Rounds (trace next)
variable {p : Schema.Program} {s : Mutex.Chain} {f g : Func} {q u v z w child : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}
    {k : List (Raw.Frame Raw.Window)} {name : Nat → Nat} {b : Raw.Budget}
    {a r t : Table} {out : Choices.State} {body : EchoStart.Body} {sp : Span} {x : Int}
    {decl : Out} {log : Constructor.Entry.Transcript.Log}

def enter (p : Schema.Program) (q : Start) : Option Start := do
  let some (.shared (.mutex m)) := q.aux 1 | none
  let some (.shared (.atomic a)) := q.aux 2 | none
  let some (Raw.Full.Value.node (.number x .I64) []) := (store q).locals[0]? | none
  guard (workerCall q && m == cells.mutexId && a == cells.counterId &&
    q.data.next == 2 && (store q).locals == (Child.scalars x 0).locals &&
    clearAfterArgs q.aux && decide (0 < x) && Raw.Data.inRange .I64 x)
  let next ← Child.enter p root.budget q
  guard (next.data.host.calls.room == root.budget.depth - 2)
  return next

theorem entering (point : EchoStart.Worker p g body sp)
    (d : Child.Dispatch p g body z root.budget cells x 0 child w)
    (entered : Child.enter p root.budget child = some w)
    (cursor : child.data.next = 2) (pos : 0 < x) : enter p child = some w := by
  obtain ⟨h,args,u,v,slot,code,atStart,_⟩ := d.controls
  have call : workerCall child = true := by
    have checked := (Bool.and_eq_true_iff.mp point.closure).1
    unfold Closure.accepts at checked
    rw [slot,point.receive.worker] at checked
    simp [code,EchoClosure.callBody] at checked
    simp [workerCall,atStart,Child.start,EchoClosure.caller,EchoClosure.callBody,checked.2]
  have empty : clearAfterArgs (Child.rights cells.mu cells.atom) = true := by rfl
  have scalar : (store child).locals = (Child.scalars x 0).locals := by
    unfold store
    rw [d.caller]
  have read : (store child).locals[0]? = some (number x .I64) := by rw [scalar]; rfl
  rw [enter,d.held.1,read]
  simp [call,cursor,scalar,empty,Child.rights,entered,d.space,pos,d.ranges.1,guard,number]
  rfl

theorem boundChild [Meaning] (sent : Launch.Delivered p f decl cells x 0)
    (point : EchoStart.Worker p g body sp)
    (launch : Relay.dispatch p f 4 (Launch.versions f) (Launch.input f) (cells.cloned x 0)
      35 14 captures 7 (echo cells x 0) root.budget z = some (child,w)) :
    Child.spawn p root.budget z cells x 0 = some child ∧
    Child.enter p root.budget child = some w ∧
    Relay.run p (request cells x 0) 4 7 (echo cells x 0) root.budget z = some (child,w) := by
  obtain ⟨a,r,made,entered,d⟩ := Child.handoff sent point z root.budget (by decide) (by decide)
  have same := echoExact point (by decide) made entered d
  rw [Relay.dispatch,sent.issued] at launch
  cases Option.some.inj (same.symm.trans launch)
  exact ⟨made,entered,same⟩

theorem cursor (made : Child.spawn p root.budget z cells x 0 = some child) :
    child.data.next = z.data.next := by
  simp only [Child.spawn,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at made
  obtain ⟨_,_,_,_,_,_,eq⟩ := made
  rw [← eq]
  rfl

#print axioms entering
#print axioms boundChild
#print axioms cursor
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
