import HostTypedExitDrops

/-! Characterize exactly when the two parent drops are the last ones,
    without presuming that any detached worker has already finished. -/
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

variable {a : Jobs obs} {s : S1.Frame}

def Retained (a : Jobs obs) (j : Nat) : Prop :=
  ∃ i tag q k, i < a.next ∧ a.read i = some (.live tag q) ∧
    k < 48 ∧ j ∈ Mutex.Lifetime.refs id (q.aux k)

theorem empty (gone : ¬ Retained a j) : (view obs j).count a j = 0 := by
  obtain ⟨m,read⟩ := a
  induction m with
  | zero => rfl
  | succ m ih =>
    change (view obs j).count ⟨m,read⟩ j + ((view obs j).ids (read m)).count j = 0
    have old : ¬ Retained (obs := obs) ⟨m,read⟩ j := by
      rintro ⟨i,tag,q,k,pos,live,slot,seen⟩
      exact gone ⟨i,tag,q,k,Nat.lt_succ_of_lt pos,live,slot,seen⟩
    rw [ih old,Nat.zero_add]
    cases row : read m with
    | none => rfl
    | some x =>
      cases x with
      | done => rfl
      | live tag q =>
        apply List.count_eq_zero.mpr
        intro member
        obtain ⟨k,slot,seen⟩ := List.mem_flatMap.mp member
        exact gone ⟨m,tag,q,k,Nat.lt_succ_self _,row,List.mem_range.mp slot,
          (List.mem_filter.mp seen).1⟩

theorem zero : (view obs j).count a j = 0 ↔ ¬ Retained a j := by
  refine ⟨?_,empty⟩
  rintro count ⟨i,tag,q,k,pos,live,slot,seen⟩
  exact (Nat.ne_of_gt (held pos live slot seen)) count

def WorkerHolds (r : Pool obs) (j : Nat) : Prop :=
  ∃ i tag q k, i ≠ 1 ∧ r.tasks.read i = some (.live tag q) ∧
    k < 48 ∧ j ∈ Mutex.Lifetime.refs id (q.aux k)

theorem retained (valid : r.tasks.Valid (fun _ _ => True))
    (clear : s = fun _ => none) :
    Retained (written r q s) j ↔ WorkerHolds r j := by
  constructor
  · rintro ⟨i,tag,v,k,_,live,slot,seen⟩
    by_cases eq : i = 1
    · subst i
      simp only [written,Tasks.Table.put,if_true,Option.some.injEq,Tasks.Thread.live.injEq] at live
      obtain ⟨_,rfl⟩ := live
      simp [clear,Mutex.Lifetime.refs] at seen
    exact ⟨i,tag,v,k,eq,by simpa [written,Tasks.Table.put,eq] using live,slot,seen⟩
  rintro ⟨i,tag,v,k,ne,live,slot,seen⟩
  exact ⟨i,tag,v,k,(valid.2 _ _ live).1.2,by simpa [written,Tasks.Table.put,ne] using live,
    slot,seen⟩

theorem survives (valid : r.tasks.Valid (fun _ _ => True))
    (clear : s = fun _ => none) (lock : WorkerHolds r 1) (atom : WorkerHolds r 2) :
    result r.cells (written r q s) = r.cells := by
  have stay (j : Nat) (hit : WorkerHolds r j) :
      (view obs j).count (written r q s) j ≠ 0 := fun h =>
    zero.mp h ((retained valid clear).mpr hit)
  simp only [result,after,if_neg (stay 1 lock),if_neg (stay 2 atom)]

theorem alone (valid : r.tasks.Valid (fun _ _ => True))
    (clear : s = fun _ => none)
    (noneLeft : ∀ i tag v, i ≠ 1 → r.tasks.read i ≠ some (.live tag v)) :
    result r.cells (written r q s) = (r.cells.put 2 none).put 1 none := by
  have final (j : Nat) : (view obs j).count (written r q s) j = 0 := by
    rw [zero,retained valid clear]
    rintro ⟨i,tag,v,k,ne,live,_⟩
    exact noneLeft i tag v ne live
  simp only [result,after,if_pos (final 1),if_pos (final 2)]

#print axioms empty
#print axioms zero
#print axioms retained
#print axioms survives
#print axioms alone

end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
