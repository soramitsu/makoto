import HostCellRelayTerminal
import HostCellRelayProtection

/-! Derive the exact closure and service nodes without choosing a
    worker tape or a scheduler. Both the checked spawn decoder and
    the scheduler dispatch use this same child and first call. -/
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

open EchoParent

structure Admitted (p : Schema.Program) (z child w : Start) (decl : Func)
    (body : EchoStart.Body) (sp : Span) : Prop where
  closure : ∃ f, p.fns[14]? = some f
  worker : EchoStart.Worker p decl body sp
  started : Child.spawn p root.budget z cells 1 0 = some child
  entered : Child.enter p root.budget child = some w
  call : Child.Dispatch p decl body z root.budget cells 1 0 child w
  decoded : ∃ f out, Launch.inspect p = some (f,out) ∧
    dispatch p f 4 (Launch.versions f) (Launch.input f) (cells.cloned 1 0)
      35 14 captures 7 (echo cells 1 0) root.budget z = some (child,w)
  result : Result p (cells.cloned 1 0) (request cells 1 0) 7 (echo cells 1 0) root.budget z child w

variable {p : Schema.Program} {s : Mutex.Chain} {launch z child w : Start}
    {decl : Func} {deny accept : Post.Config} {body : EchoStart.Body} {sp : Span}
    {m : Mutex.Machine} {a : Table} {bs : List UInt8}

theorem admit [Meaning] (checked : Decision.Checked p s launch z child decl deny accept) :
    ∃ w body sp, Admitted p z child w decl body sp := by
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨f,out,fn⟩ := checked.launchFn
  obtain ⟨_,_,_,close⟩ := checked.close
  obtain ⟨_,_,_,body,sp,_,_,point⟩ := EchoHandoff.verified checked.handoff
  cases Option.some.inj (close.worker.symm.trans point.worker.receive.worker)
  have h := Mutex.Accept.scheduled (o := grant) input fn rfl rfl
  have sent := (h.approach.links fn).2.2
  obtain ⟨_,w,made,entered,d⟩ :=
    Child.handoff sent point.worker z root.budget (by decide) (by decide)
  cases Option.some.inj (made.symm.trans h.worker)
  have decoded : dispatch p f 4 (Launch.versions f) (Launch.input f) (cells.cloned 1 0)
      35 14 captures 7 (echo cells 1 0) root.budget z = some (child,w) := by
    rw [dispatch,sent.issued]
    exact echoExact point.worker (by decide) made entered d
  obtain ⟨_,_,issued,result⟩ := fromCheck decoded
  rw [sent.issued] at issued
  cases Option.some.inj issued
  obtain ⟨cl,_,_,_,lookup,_⟩ := d.controls
  exact ⟨w,body,sp,⟨cl,lookup⟩,point.worker,made,entered,d,⟨f,out,fn,decoded⟩,result⟩

theorem Admitted.action (h : Admitted p z child w decl body sp)
    (cursor : child.data.next = 2) (o : Heap.Oracle) (tape : Race.Tape) :
    (Race.system p tape o).dispatch child = .next w := by
  have act : (Choices.legacy p o).dispatch child = .next w := dispatchChild h.call h.entered cursor
  simp [Race.system,Race.driver,Choices.machine,act,Choices.route]

theorem Admitted.job [Meaning] (h : Admitted p z child w decl body sp)
    (inspected : Decision.inspect bs = some (p,s)) (ok : Prefix.verified p = true)
    (checked : Decision.Checked p s launch z child decl deny accept)
    (cursor : child.data.next = 2) (o : Heap.Oracle) (tape : Race.Tape) :
    Job p (Race.system p tape o) child :=
  .next h.call.held.1 (h.action cursor o tape)
    (either inspected ok checked h.call h.worker tape o)

def EntryAt (p : Schema.Program) (m : Mutex.Machine) (name : Nat → Nat)
    (initial : Table) (n : Nat) (a : Table) (child w : Start) :=
  Tasks.Reachable m (.running initial) (.running a) ∧
    a.tasks.read 2 = some (.live 14 child) ∧
    Race.Picks m a 2 (.running (a.resume 2 14 w)) ∧
    (∀ d, Tasks.Selection.select m a 2 d = some (a.resume 2 14 w)) ∧
    Protected p m name n a

theorem entryAt {name : Nat → Nat} {initial : Table} {n : Nat}
    (different : name 1 ≠ name 2)
    (path : Tasks.Reachable m (.running initial) (.running a))
    (current : Station p m name a) (bound : Race.Ends m n (.running a))
    (slot : a.tasks.read 2 = some (.live 14 child)) (action : m.dispatch child = .next w) :
    EntryAt p m name initial n a child w := by
  refine ⟨path,slot,forward slot action,?_,protect current different bound⟩
  intro d
  simp [Tasks.Selection.select,slot,action,Tasks.Selection.next]

#print axioms admit
#print axioms Admitted.action
#print axioms Admitted.job
#print axioms entryAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry
