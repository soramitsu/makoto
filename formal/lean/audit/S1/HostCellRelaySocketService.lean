import HostCellRelaySocketLedger

/-! Tie the worker schedule to the actual parent table, checked
    request, shared captures and continuous service state. Reusing
    the reached budget and unread tape leaves the worker unchanged.
    The two initial actions are the task rules for the checked
    spawn and call. The schedule after that selects the worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192


open SharedHeap.Schedule
open Owners (pair forkedTable baseTable)
open Schedule (left book mixed Payloads)
open Continuous.Rounds (trace next)
variable {p : Schema.Program} {s : Mutex.Chain} {f g : Func} {q u v z w child : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}
    {k : List (Raw.Frame Raw.Window)} {name : Nat → Nat} {b : Raw.Budget}
    {a r t : Table} {out : Choices.State}
open Constructor.Entry
variable {body : EchoStart.Body} {sp : Span} {x : Int} {decl : Out}
    {log : Transcript.Log}

theorem renewed (solo : Choices.Solo a q) (same : a.cells = (s.finished o).cells)
    (size : a.tasks.next = 2) (u : Start) :
    a.resume 1 10 u = incoming s o u := by
  simp only [incoming,Tasks.Pool.resume,Tasks.Table.put,Tasks.Pool.mk.injEq,
    Tasks.Table.mk.injEq,same,size,and_true]
  refine ⟨rfl,?_⟩
  funext i
  by_cases eq : i = 1
  · subst i; rfl
  simp only [if_neg eq,solo.2 i eq]
  simpa only [incoming,Tasks.Pool.resume,Tasks.Table.put,if_neg eq] using
    (Choices.incomingOnly (s := s) (o := o) (a := u)).2 i eq |>.symm

theorem unchanged (result : Relay.Result p (cells.cloned x 0) (request cells x 0) 7
    (echo cells x 0) root.budget z child w) :
    Continuous.beginWorker root.budget w w.data.host.tape = w := by
  obtain ⟨_,_,_,_,saved,_⟩ := result.moved
  simp only [Continuous.beginWorker,saved,List.length_cons,List.length_nil]
  rw [show root.budget.depth - (0 + 1 + 1) = w.data.host.calls.room from
    result.stored.2.2.symm]

def Service (p : Schema.Program) (f : Func) (name : Nat → Nat)
    (a : Table) (u z child w : Start) :=
  let incoming := a.resume 1 10 u
  let fork := resultPool incoming z child true
  let worker := fork.resume 2 14 w
  let m := mixed p root.budget
  Tasks.Fire m incoming 1 10 (.spawn 14 child (Mutex.Accept.back z)) (.running fork) ∧
  Tasks.Fire m fork 2 14 (.next w) (.running worker) ∧
  Operating p f w.ctrl.saved name root.budget worker ∧
  (∀ i v, Continuous.Rounds.Selected m i worker (.running v) ↔
    trace p root.budget i worker = some v) ∧
  (∃ n t, trace p root.budget n worker = some t ∧ n ≤ root.budget.steps-1 ∧
    Stop p root.budget worker n t ∧ Operating p f w.ctrl.saved name root.budget t) ∧
  ∀ b tape, let start := Continuous.beginWorker b w tape
    Operating p f w.ctrl.saved name b (fork.resume 2 14 start)

theorem service [Meaning] (ready : Mutex.Ready p s) (point : EchoStart.Worker p g body sp)
    (different : name 1 ≠ name 2) (solo : Choices.Solo a q) (same : a.cells = (s.finished o).cells)
    (size : a.tasks.next = 2) (covered : Covered p f decl g body q u xs log (.grant x z)) :
    ∃ child worker,
      Relay.dispatch p f 4 (EchoParent.Launch.versions f) (EchoParent.Launch.input f)
        (cells.cloned x 0) 35 14 EchoParent.captures 7 (echo cells x 0)
        root.budget z = some (child,worker) ∧
      Child.Dispatch p g body z root.budget cells x 0 child worker ∧
      worker.data.host.tape = u.data.host.tape ∧ Service p g name a u z child worker := by
  obtain ⟨_,_,frame,_,_,_,issued,child,worker,dispatched,result,done,tape⟩ := covered
  have every := operating ready point issued.moves frame done different o
  have original := every root.budget worker.data.host.tape
  simp only [unchanged result] at original
  obtain ⟨active,left,_⟩ := original
  obtain ⟨n,t,ok,_,bound,there,stop,_⟩ := active.longest
  refine ⟨child,worker,dispatched,done,tape,?_⟩
  unfold Service
  rw [renewed solo same size]
  refine ⟨.spawnYes,.next,active,fun _ _ => active.selected,⟨n,t,ok,?_,stop,there⟩,?_⟩
  · omega
  exact fun b tape => (every b tape).1

#print axioms renewed
#print axioms unchanged
#print axioms service
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
