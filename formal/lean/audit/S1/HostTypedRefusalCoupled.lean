import HostTypedRefusalLedger
import SharedHeapSchedule

/-! The same clone pays for a successful dispatch or is discarded
    by a refused one. Both sides are coupled to real Tasks.Step
    transitions and their resulting reference counts. -/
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

variable {child : Node obs} {k₀ : Option Nat → Node obs} {x y : Int}
    {payload : Raw.Full.Value} {dst : Nat}

theorem callerRefs (cap : Capture p q child k₀ x y) (reply : Option Nat) :
    (ExitFrames.view obs j).stack (k₀ reply) = (ExitFrames.view obs j).stack q := by
  change ExitFrames.scan j (k₀ reply).aux 48 = ExitFrames.scan j q.aux 48
  rw [(cap.resumed reply).1]
  unfold ExitFrames.scan
  apply congrArg (fun f => (List.range 48).flatMap f)
  funext k
  by_cases eq : k = 35
  · subst k
    cases reply <;> simp [setSlot,cap.vacant,HostSpawn.answer,Mutex.Lifetime.refs]
  simp [setSlot,eq]

theorem childRefs (cap : Capture p q child k₀ x y) (which : j = 1 ∨ j = 2) :
    (ExitFrames.view obs j).stack child = [j] := by
  change ExitFrames.scan j child.aux 48 = [j]
  rw [cap.shared]
  rcases which with rfl | rfl <;> rfl

structure Transfer (base : Driver obs) (r : Pool obs) (child : Node obs)
    (k : Option Nat → Node obs) (j site dst cursor : Nat) (payload : Raw.Full.Value)
    (old sent : SharedHeap.State) : Prop where
  origin : old = roots j site ((ExitFrames.view obs j).count r.tasks j - 1) cursor payload
  prior : Aligned (ExitFrames.view obs j) old r.tasks
  step : Reversed old sent j site dst
  grant : SharedHeap.Schedule.Coupled base (ExitFrames.view obs j) r old (SharedHeap.Schedule.launched r 1 10 14 child k) sent
  deny : SharedHeap.Schedule.Coupled base (ExitFrames.view obs j) r old (r.resume 1 10 (k none)) old
  granted : Aligned (ExitFrames.view obs j) sent (SharedHeap.Schedule.launched r 1 10 14 child k).tasks
  denied : Aligned (ExitFrames.view obs j) old (r.resume 1 10 (k none)).tasks
  extra : (ExitFrames.view obs j).count (SharedHeap.Schedule.launched r 1 10 14 child k).tasks j =
    (ExitFrames.view obs j).count r.tasks j + 1
  same : ∀ i, (ExitFrames.view obs j).count (r.resume 1 10 (k none)).tasks i = (ExitFrames.view obs j).count r.tasks i
  retained : erase id old r.cells j = none ∧ erase id sent r.cells j = none

theorem transfer (cap : Capture p q child k₀ x y) (parent : r.tasks.read 1 = some (.live 10 q))
    (idx : 1 < r.tasks.next) (dispatch : base.dispatch q = .spawn 14 child k₀)
    (which : j = 1 ∨ j = 2) (low : site < 48) (high : dst < 48) (ne : dst ≠ site)
    (seen : j ∈ Mutex.Lifetime.refs id (q.aux site)) (clear : payload.owners = []) :
    ∃ old sent, Transfer base r child k₀ j site dst q.data.next payload old sent := by
  have pos := ExitFrames.held idx parent low seen
  let n := (ExitFrames.view obs j).count r.tasks j - 1
  have count : (ExitFrames.view obs j).count r.tasks j = n + 1 := by unfold n;omega
  let old := roots j site n q.data.next payload
  have prior : Aligned (ExitFrames.view obs j) old r.tasks := counted low clear count
  obtain ⟨sent,step⟩ := undo (j := j) (n := n) (i := q.data.next) low high ne clear
  have yes : SharedHeap.Schedule.Coupled base (ExitFrames.view obs j) r old (SharedHeap.Schedule.launched r 1 10 14 child k₀) sent := by
    apply SharedHeap.Schedule.spawned idx parent dispatch
    rw [callerRefs cap,childRefs cap which]
    exact (step.added.frame ((ExitFrames.view obs j).stack q)).reorder (.refl _) (List.perm_append_comm)
  have no : SharedHeap.Schedule.Coupled base (ExitFrames.view obs j) r old (r.resume 1 10 (k₀ none)) old := by
    apply SharedHeap.Schedule.declined idx parent dispatch
    rw [callerRefs cap]
    exact (step.added.trans step.subtracted).frame _
  have afterYes := (SharedHeap.Schedule.preserve prior yes.localStep).1
  have afterNo := (SharedHeap.Schedule.preserve prior no.localStep).1
  have add : sent.refs.count j = old.refs.count j + 1 := step.count
  have most : old.refs.count j ≠ 0 := by rw [prior.count];omega
  refine ⟨old,sent,rfl,prior,step,yes,no,afterYes,afterNo,?_,?_,?_⟩
  · rw [← afterYes.count,← prior.count,add]
  · intro i
    rw [← afterNo.count,← prior.count]
  simp [erase,most,add]

#print axioms callerRefs
#print axioms childRefs
#print axioms transfer
end RefusalFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
