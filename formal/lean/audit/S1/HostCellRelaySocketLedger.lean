import HostCellRelaySocketLimit

/-! The two registered parent handles and their service arguments
    account for the entire live registry after the checked grant.
    No argument here fixes the socket or the service response tape. -/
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
variable {body : EchoStart.Body} {sp : Span} {x : Int}

theorem references (path : Visits p b q EchoShared.launch z)
    (frame : q.aux = Mutex.Accept.fixed) (name : Nat → Nat) :
    (Owners.view name).stack (Mutex.Accept.back z (some 2)) = pair name := by
  have kept : ∀ {ops : List EchoShared.Op} {t r : Start}, Visits p b t ops r → r.aux = t.aux := by
    intro ops t r steps
    induction steps with
    | nil _ => rfl
    | cons _ _ _ _ _ _ ih => exact ih
  simp only [Owners.view,Mutex.Lifetime.owners,Mutex.Accept.back,kept path,frame]
  rfl

theorem paired (ready : Guarded p f k cells w)
    (both : Choices.Pair a q w) (size : a.tasks.next = 3)
    (held : (Owners.view name).stack q = pair name)
    (different : name 1 ≠ name 2) :
    Aligned (Owners.view name) (book name a) a.tasks := by
  have copy := Owners.copies name different grant
  rw [book,both.worker]
  refine ⟨copy.grant.kept.1,?_⟩
  intro id
  rw [copy.grantedRefs.count_eq id]
  unfold View.count
  rw [size]
  change _ = 0 + ((Owners.view name).ids (a.tasks.read 0)).count id +
    ((Owners.view name).ids (a.tasks.read 1)).count id +
    ((Owners.view name).ids (a.tasks.read 2)).count id
  rw [both.vacant 0 (by decide) (by decide),both.parent,both.worker]
  change _ = 0 + ((Owners.view name).stack q).count id + ((Owners.view name).stack w).count id
  rw [held,Registry.references ready,List.count_append,Nat.zero_add]
  rfl

def granted (s : Mutex.Chain) (o : Heap.Oracle) (q z child w : Start) :=
  (resultPool (incoming s o q) z child true).resume 2 14 w

theorem operating (ready : Mutex.Ready p s)
    (point : EchoStart.Worker p f body sp) (moves : Visits p root.budget q EchoShared.launch z)
    (frame : q.aux = Mutex.Accept.fixed)
    (done : Child.Dispatch p f body z root.budget cells x 0 child w)
    (different : name 1 ≠ name 2) (o : Heap.Oracle) (b : Raw.Budget) (tape : Race.Tape) :
    let start := Continuous.beginWorker b w tape
    let table := granted s o q z child start
    Operating p f w.ctrl.saved name b table ∧ left b table = b.steps-1 ∧
      table.tasks.read 1 = some (.live 10 (Mutex.Accept.back z (some 2))) ∧
      table.tasks.read 2 = some (.live 14 start) := by
  intro start table
  have live := Relay.delivered point done
  have watch : Guarded p f w.ctrl.saved cells start :=
    ⟨live.lookup,live.tracking,live.roots,live.held,live.separate⟩
  have both : Choices.Pair table (Mutex.Accept.back z (some 2)) start :=
    (Choices.incomingOnly.fork rfl z child).right start
  obtain ⟨_,mu,atom,_⟩ := Mutex.contents s o ready
  have owners := paired watch both rfl (references moves frame name) different
  refine ⟨⟨.inl ⟨_,both.worker,watch⟩,(show 2 < 3 by decide),owners,
    ⟨⟨0,0,mu,by decide⟩,0,atom,by decide⟩⟩,?_,both.parent,both.worker⟩
  have ticks : start.ctrl.ticks = 1 := by
    obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := done.controls
    change w.ctrl.ticks = 1
    rw [eq]; rfl
  rw [left,both.worker]
  exact congrArg (b.steps - ·) ticks

#print axioms references
#print axioms paired
#print axioms operating
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
