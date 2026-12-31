import HostTypedExitCount

/-! Give the original payload and its measured reference count to
    the shared-heap semantics. The projected root is a source local.
    Other owners get distinct anonymous slots, without assuming any
    concrete allocator address or counting a retired task twice. -/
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
namespace ExitFrames


open Raw.Full.SharedHeap.Schedule (View Aligned)
open Mutex.Lifetime.Retire (erase)
variable {obs target : Machine.Obs} {p : Schema.Program} {q w : Node obs}
    {i j k n tag site level minimum slice : Nat} {r t : Pool obs}
    {base : Driver obs} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {name : Nat → Nat}

variable {a d : Jobs obs} {x : Raw.Full.Value} {l : SharedFrames.Registry}

def project (j site aliases cursor : Nat) (x : Raw.Full.Value) : SharedHeap.State :=
  ⟨⟨⟨List.replicate (site+1+aliases) Raw.Full.empty,[],[]⟩,cursor,[]⟩,
    [.active site (List.range' (site+1) aliases) ⟨j,x⟩]⟩

theorem valid (clear : x.owners = []) :
    SharedHeap.Good (project j site n i x) := by
  refine ⟨?_,?_,?_⟩
  · simp [project,SharedHeap.State.books,Store.inventory,Store.ids,holesFree,
      SharedHeap.Entry.ids,SharedHeap.Cell.ids,clear]
  · simp only [project,SharedHeap.State.roots,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,SharedHeap.Entry.roots]
    exact List.nodup_cons.mpr ⟨by simp [List.mem_range'_1]; omega,List.nodup_range'⟩
  intro k root
  simp only [project,SharedHeap.State.roots,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,SharedHeap.Entry.roots] at root
  have room : k < site + 1 + n := by
    simp only [List.mem_cons,List.mem_range'_1] at root
    omega
  simp [project,SharedHeap.Vacant,room]

theorem counted (clear : x.owners = [])
    (count : (view obs j).count a j = n+1) :
    SharedHeap.Schedule.Aligned (view obs j) (project j site n i x) a := by
  refine ⟨valid clear,?_⟩
  intro k
  by_cases eq : k = j
  · subst k
    simp [project,SharedHeap.State.refs,SharedHeap.Entry.refs,count]
  rw [totalAbsent eq]
  simp [project,SharedHeap.State.refs,SharedHeap.Entry.refs,List.count_replicate,Ne.symm eq]

structure Paid (a d : Jobs obs) (l : SharedFrames.Registry) (j site cursor : Nat)
    (x : Raw.Full.Value) (old new : SharedHeap.State) : Prop where
  source : old = project j site ((view obs j).count d j) cursor x
  before : SharedHeap.Schedule.Aligned (view obs j) old a
  drop : SharedHeap.drop old site = some new
  after : SharedHeap.Schedule.Aligned (view obs j) new d
  balance : SharedHeap.Balance old new [j] []
  held : erase id old l j = none
  last : (view obs j).count d j = 0 →
    erase id new l j = some (l.put j none) ∧ new.data.store.retired = [j]
  shared : 0 < (view obs j).count d j →
    erase id new l j = none ∧ new.data.store.retired = []
  once : erase id new (l.put j none) j = none

theorem pay (clear : x.owners = [])
    (count : (view obs j).count a j = (view obs j).count d j + 1)
    (lo : 0 < j) (hi : j < l.next) (live : (l.read j).isSome) (site cursor : Nat) :
    ∃ old new, Paid a d l j site cursor x old new := by
  let old := project j site ((view obs j).count d j) cursor x
  have before : SharedHeap.Schedule.Aligned (view obs j) old a := counted clear count
  have root : SharedHeap.pick site old.cells =
      some (.active site (List.range' (site+1) ((view obs j).count d j)) ⟨j,x⟩,[]) := by
    simp [old,project,SharedHeap.pick,SharedHeap.Entry.roots]
  obtain ⟨new,drop,bal,_,held,last,retired,shared⟩ :=
    Mutex.Lifetime.Retire.release (name := id) before.good root rfl lo hi live
  refine ⟨old,new,rfl,before,drop,⟨bal.kept.1,?_⟩,bal,held,?_,?_,?_⟩
  · intro k
    have eq := bal.counts k
    rw [before.count] at eq
    by_cases same : k = j
    · subst k
      simpa [count] using eq
    rw [totalAbsent same] at eq ⊢
    simpa [same,Ne.symm same] using eq
  · intro empty
    have one : old.refs.count (id j) = 1 := (before.count j).trans (by rw [count,empty])
    exact ⟨last.mpr one,by simpa [SharedHeap.Cell.ids,clear,old,project] using retired one⟩
  · intro pos
    have more : 1 < old.refs.count (id j) := by
      change _ < old.refs.count j
      rw [before.count,count]
      omega
    exact shared more
  simp [erase,Tasks.Table.put]

#print axioms valid
#print axioms counted
#print axioms pay
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
