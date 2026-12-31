import HostTypedRefusalDisposed

/-! Both task firings are available at the very same prefix.
    The grant branch certifies the worker ledger and current cell
    values, even when every preceding worker is already done. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace RefusalFrames


open Raw.Full.SharedHeap.Schedule (View Aligned)
open Mutex.Lifetime.Retire (erase)
variable {obs target : Machine.Obs} {p : Schema.Program} {q w : Node obs}
    {i j k n tag site level minimum slice : Nat} {r t : Pool obs}
    {base : Driver obs} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {name : Nat → Nat}

variable {start child : Node obs} {resume : Option Nat → Node obs} {x y : Int}

structure Cleanup (p : Schema.Program) (worker : Raw.Budget) (base : Driver obs)
    (r : Pool obs) (q child : Node obs) (k : Option Nat → Node obs) (x y : Int) : Prop where
  input : Capture p q child k x y
  stored : Workers.Frames.Ledger p worker child
  clones : ∀ oracle, EchoShared.cloneArgs (slots q.aux x y) oracle q.data.next =
    some (q.data.next,EchoShared.values pair.mu pair.atom x y,slots q.aux x y)
  free : Disposed x y
  originals : q.aux 12 = some (.shared (.mutex 1)) ∧ q.aux 17 = some (.shared (.atomic 2)) ∧
    (k none).aux 12 = q.aux 12 ∧ (k none).aux 17 = q.aux 17 ∧
    (k none).aux 35 = some (.optional none) ∧ (∀ i, i ≠ 35 → (k none).aux i = q.aux i)
  temps : EchoShared.ready q.aux ∧ EchoShared.ready (k none).aux
  actual : Tasks.Step base (.running r) (.running (r.resume 1 10 (k none)))
  peers : ∀ i, i ≠ 1 → (r.resume 1 10 (k none)).tasks.read i = r.tasks.read i
  unissued : (r.resume 1 10 (k none)).tasks.next = r.tasks.next ∧
    (r.resume 1 10 (k none)).tasks.read r.tasks.next = none ∧
    (r.resume 1 10 (k none)).cells = r.cells
  receipts : ∃ rx tx n, SharedFrames.Reading r.cells rx tx n ∧
    (∃ old sent, Transfer base r child k 1 12 32 q.data.next (EchoLock.stats rx tx) old sent) ∧
    (∃ old sent, Transfer base r child k 2 17 34 q.data.next (Rounds.residue n) old sent)

theorem cleanup (cap : Capture p q child resume x y)
    (frames : Workers.Frames.All p worker base start) (linked : SharedFrames.Linked base start)
    (run : Tasks.Reachable base (Tasks.initial 10 start) (.running r))
    (parent : r.tasks.read 1 = some (.live 10 q))
    (dispatch : base.dispatch q = .spawn 14 child resume) :
    Cleanup p worker base r q child resume x y := by
  have valid : r.tasks.Valid (fun _ _ => True) := Tasks.Selection.Terminal.Search.bounded run
  have index := (valid.2 _ _ parent).1.2
  let yes := SharedHeap.Schedule.launched r 1 10 14 child resume
  have issued : Tasks.Step base (.running r) (.running yes) := by
    apply Tasks.Step.schedule parent
    rw [dispatch]
    exact .spawnYes
  have row : yes.tasks.read r.tasks.next = some (.live 14 child) := by
    simp [yes,SharedHeap.Schedule.launched,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put]
  have path := run.step issued
  have booked := ((frames _ path _ (Nat.ne_of_gt index)).1 14 child row).2
  obtain ⟨_,_,_,rx,tx,n,present,_⟩ := linked _ path _ _ _ (Nat.ne_of_gt index) row
  have read : SharedFrames.Reading r.cells rx tx n := present
  obtain ⟨_,_,_,stats,word,_⟩ := SharedFrames.values read
  have saved := retained cap
  refine ⟨cap,booked,cloned cap,disposed cap,saved,cleared cap,?_,?_,⟨rfl,?_,rfl⟩,
    rx,tx,n,read,?_,?_⟩
  · apply Tasks.Step.schedule parent
    rw [dispatch]
    exact .spawnNo
  · intro i away
    simp [Tasks.Pool.resume,Tasks.Table.put,away]
  · simp only [Tasks.Pool.resume,Tasks.Table.put,if_neg (Nat.ne_of_gt index)]
    cases live : r.tasks.read r.tasks.next with
    | none => rfl
    | some row => exact (Nat.lt_irrefl _ (valid.2 _ _ live).1.2).elim
  · exact transfer cap parent index dispatch (.inl rfl) (by decide) (by decide) (by decide)
      (by simp [saved.1,Mutex.Lifetime.refs]) stats
  exact transfer cap parent index dispatch (.inr rfl) (by decide) (by decide) (by decide)
    (by simp [saved.2.1,Mutex.Lifetime.refs]) word

#print axioms cleanup
end RefusalFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
