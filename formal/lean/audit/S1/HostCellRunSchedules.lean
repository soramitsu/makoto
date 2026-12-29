import HostCellRunComplete
import HostCellRunJobs

/-! Instantiate the scheduling result at the actual post-spawn
    pools. Both workers may be fresh at the second fork. They retain
    separate host tapes, and share the same live counter cell. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Raw.Full Choices
set_option autoImplicit false
set_option maxHeartbeats 5500000

variable {p : Schema.Program} {o : Heap.Oracle} {s : Chain} {a : Table}
    {next last child worker : Start} {bytes : List UInt8}

theorem Job.starts (h : Job p o child) :
    Phase (host p o) (some (.live 14 child)) 0 := by
  obtain ⟨w,k,start,action,finish⟩ := h.ready
  exact .initial start ⟨k,action,finish⟩

theorem initialized (size : a.tasks.next = 3) (initial : Count a 0)
    (old : a.tasks.read 2 = some (.live 14 child))
    (rest : ∀ i, i ≠ 1 → i ≠ 2 → a.tasks.read i = none)
    (prev : Job p o child) (now : Job p o worker)
    (limit : ∀ j, (host p o).dispatch (back last j) = .fault .limit)
    {yes : Bool} (reply : Answer a last worker yes) :
    let r := resultPool a last worker yes
    PairRun (host p o) r r yes 0 0 := by
  intro r
  obtain ⟨parent,left,right,_,same,_⟩ := reply
  refine ⟨rfl,⟨_,parent,limit _⟩,?_,?_,?_,?_,rfl,fun _ _ => rfl,rfl⟩
  · change Lane _ _ ((resultPool a last worker yes).tasks.read 2) _
    rw [left,old]
    exact prev.starts
  · change Lane _ _ ((resultPool a last worker yes).tasks.read 3) _
    rw [right]
    cases yes
    · exact ⟨rfl,rfl⟩
    · exact now.starts
  · change Count (resultPool a last worker yes) 0
    rw [Count,same]; exact initial
  · intro i one two three
    cases yes <;> simp [r,resultPool,Tasks.Rights.fork,Tasks.Pool.resume,Tasks.Table.put,
      Tasks.Table.push,one,three,size,rest _ one two]

theorem schedulesFromBytes (ok : check bytes = some (p,s,next,last,worker))
    (one : o 0 = true) (two : o 1 = true) :
    ∃ a, Tasks.Reachable (host p o) (.running s.firstPool) (.running a) ∧
      (∀ out, Chosen (host p o) a 1 out ↔ ∃ yes, out = .running (resultPool a last worker yes)) ∧
      ∀ yes, let r := resultPool a last worker yes
        Answer a last worker yes ∧ Tasks.Reachable (host p o) (.running s.firstPool) (.running r) ∧
          Complete (host p o) r yes := by
  obtain ⟨now,limit,prior⟩ := jobs ok one two
  obtain ⟨_,_,_,a,child,reach,old,size,⟨_,_,_,h⟩,initial,rest,dispatch,outcomes⟩ := secondFork ok one two
  refine ⟨a,reach,dispatch,fun yes => ?_⟩
  obtain ⟨reply,reach⟩ := outcomes yes
  exact ⟨reply,reach,complete (initialized size initial old rest (prior h) now limit reply)⟩

#print axioms Job.starts
#print axioms initialized
#print axioms schedulesFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
