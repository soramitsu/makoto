import HostTypedRefusalTransport

/-! Give the two possible task firings a common reference heap.
    One projection tracks one named wrapper. Additional references
    use disjoint slots outside the 48 local positions. -/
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

open SharedHeap
variable {a : ExitFrames.Jobs obs} {x : Raw.Full.Value} {dst : Nat}

def roots (j site aliases cursor : Nat) (x : Raw.Full.Value) : SharedHeap.State :=
  ⟨⟨⟨List.replicate (48+aliases) Raw.Full.empty,[],[]⟩,cursor,[]⟩,
    [.active site (List.range' 48 aliases) ⟨j,x⟩]⟩

theorem valid (low : site < 48) (clear : x.owners = []) :
    SharedHeap.Good (roots j site n i x) := by
  refine ⟨?_,?_,?_⟩
  · simp [roots,SharedHeap.State.books,Store.inventory,Store.ids,holesFree,
      SharedHeap.Entry.ids,SharedHeap.Cell.ids,clear]
  · simp only [roots,SharedHeap.State.roots,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,SharedHeap.Entry.roots]
    exact List.nodup_cons.mpr ⟨by simp [List.mem_range'_1]; omega,List.nodup_range'⟩
  intro k root
  simp only [roots,SharedHeap.State.roots,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,SharedHeap.Entry.roots] at root
  have room : k < 48 + n := by
    simp only [List.mem_cons,List.mem_range'_1] at root
    omega
  simp [roots,SharedHeap.Vacant,room]

theorem counted (low : site < 48) (clear : x.owners = [])
    (count : (ExitFrames.view obs j).count a j = n+1) :
    Aligned (ExitFrames.view obs j) (roots j site n i x) a := by
  refine ⟨valid low clear,?_⟩
  intro k
  by_cases eq : k = j
  · subst k
    simp [roots,SharedHeap.State.refs,SharedHeap.Entry.refs,count]
  rw [ExitFrames.totalAbsent eq]
  simp [roots,SharedHeap.State.refs,SharedHeap.Entry.refs,List.count_replicate,Ne.symm eq]

structure Reversed (old sent : SharedHeap.State) (j src dst : Nat) : Prop where
  copied : ∀ oracle, SharedHeap.alias oracle old src dst = some sent
  added : SharedHeap.Balance old sent [] [j]
  count : sent.refs.count j = old.refs.count j + 1
  released : SharedHeap.drop sent dst = some old
  subtracted : SharedHeap.Balance sent old [j] []
  unchanged : sent.data = old.data
  once : SharedHeap.drop old dst = none

theorem undo (low : site < 48) (high : dst < 48) (ne : dst ≠ site)
    (clear : x.owners = []) :
    ∃ sent, Reversed (roots j site n i x) sent j site dst := by
  let old := roots j site n i x
  let slots := List.range' 48 n
  have before : SharedHeap.Good old := valid low clear
  have found : SharedHeap.pick site old.cells = some (.active site slots ⟨j,x⟩,[]) := by
    simp [old,roots,slots,SharedHeap.pick,SharedHeap.Entry.roots]
  have extra : dst ∉ slots := by
    simp [slots,List.mem_range'_1]
    omega
  have room : dst < 48 + n := by omega
  have freeDst : SharedHeap.free old dst = true := by
    simp [old,roots,SharedHeap.free,SharedHeap.State.roots,SharedHeap.Entry.roots,ne,show dst ∉ List.range' 48 n from extra,room,
      Raw.Full.empty,Raw.Full.Value.kind,Raw.Full.Value.children]
  let sent := {old with cells := [.active dst (site::slots) ⟨j,x⟩]}
  have copy (o : Heap.Oracle) : SharedHeap.alias o old site dst = some sent :=
    (SharedHeap.cloned before found freeDst o).1
  obtain ⟨t,step,bal,more⟩ := SharedHeap.cloneBalance before found freeDst grant
  have eq : t = sent := Option.some.inj (step.symm.trans (copy grant))
  subst t
  have took : SharedHeap.pick dst sent.cells = some (.active dst (site::slots) ⟨j,x⟩,[]) := by
    simp [sent,SharedHeap.pick,SharedHeap.Entry.roots]
  have release : SharedHeap.drop sent dst = some old := by
    simp [SharedHeap.drop,took,SharedHeap.remove,SharedHeap.rest]
    rfl
  obtain ⟨u,drop,sub,_⟩ := SharedHeap.releaseBalance bal.kept.1 took
  have eq : u = old := Option.some.inj (drop.symm.trans release)
  subst u
  refine ⟨sent,copy,bal,more,release,sub,rfl,?_⟩
  simp [SharedHeap.drop,roots,SharedHeap.pick,SharedHeap.Entry.roots,ne,show dst ∉ List.range' 48 n from extra]

#print axioms valid
#print axioms counted
#print axioms undo
end RefusalFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
