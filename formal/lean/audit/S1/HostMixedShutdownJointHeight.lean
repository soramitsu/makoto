import HostMixedShutdownJointExact

/-! An arbitrary timestamp is allowed at each step, but the
    successor states still belong to the finite list for the
    current listener clock. Bound successful replay lengths alone
    so that a deadlocked state is not mistaken for a ready one. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

variable {j u : Signal.Joint} {n k : Nat} {xs : List Nat}

def Height (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) (n : Nat) :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) → ks.length < n

def Infinite (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) :=
  ∃ states : Nat → Signal.Joint, states 0 = j ∧
    ∀ i, ∃ now k, step p level minimum slice worker m (states i) now k = some (states (i+1))

theorem initialSegment {states : Nat → Signal.Joint}
    (path : ∀ i, ∃ now k, step p level minimum slice worker m (states i) now k =
      some (states (i+1))) (n : Nat) :
    ∃ ks added, ks.length = n ∧
      replay p level minimum slice worker m (states 0) ks = some (states n,added) := by
  induction n generalizing states with
  | zero => exact ⟨[],0,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨now,k,go⟩ := path 0
    obtain ⟨ks,added,size,rest⟩ :=
      ih (states := fun i => states (i+1)) (fun i => path (i+1))
    refine ⟨(now,k)::ks,increments m (states 0) (route (states 0) now k) + added,
      congrArg Nat.succ size,?_⟩
    simp only [replay,go,rest,Option.bind_eq_bind,Option.bind_some]
    rfl

theorem Height.stops (bound : Height p level minimum slice worker m j n) :
    ¬ Infinite p level minimum slice worker m j := by
  rintro ⟨states,rfl,path⟩
  obtain ⟨ks,added,len,hit⟩ := initialSegment path n
  exact (Nat.ne_of_lt (bound _ _ _ hit)) len

private theorem together {nodes : List Signal.Joint}
    (each : ∀ t ∈ nodes, ∃ n, Height p level minimum slice worker m t n) :
    ∃ n, ∀ t ∈ nodes, Height p level minimum slice worker m t n := by
  induction nodes with
  | nil => exact ⟨0,by simp⟩
  | cons t nodes ih =>
    obtain ⟨⟨k,head⟩,rest⟩ := List.forall_mem_cons.mp each
    obtain ⟨n,tail⟩ := ih rest
    refine ⟨max k n,List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
    · exact fun _ _ _ hit => Nat.lt_of_lt_of_le (head _ _ _ hit) (Nat.le_max_left _ _)
    exact fun u mem _ _ _ hit => Nat.lt_of_lt_of_le (tail u mem _ _ _ hit) (Nat.le_max_right _ _)

theorem nextEndless (origin : Signal.Origins p worker m)
    (rows : Rounds.Roster j.pool)
    (bad : ¬ ∃ n, Height p level minimum slice worker m j n) :
    ∃ t now k, step p level minimum slice worker m j now k = some t ∧
      ¬ ∃ n, Height p level minimum slice worker m t n := by
  apply Classical.byContradiction
  intro stop
  have each : ∀ t ∈ Signal.Tree.moves p worker (clock level minimum slice j) m j,
      ∃ n, Height p level minimum slice worker m t n := by
    intro t mem
    obtain ⟨k,hit,_⟩ := Signal.Tree.picked origin mem
    have go : step p level minimum slice worker m j 0 k = some t := by
      rw [step,routeSame origin hit]
      exact hit
    exact Classical.byContradiction fun h => stop ⟨t,0,k,go,h⟩
  obtain ⟨n,bound⟩ := together each
  apply bad
  refine ⟨n+1,?_⟩
  intro ks u added hit
  cases ks with
  | nil => exact Nat.zero_lt_succ _
  | cons pair ks =>
    obtain ⟨now,k⟩ := pair
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨t,go,_,extra,rest,rfl,rfl⟩ := hit
    exact Nat.succ_lt_succ (bound t (Signal.Tree.enumerated origin rows go) _ _ _ rest)

#print axioms initialSegment
#print axioms Height.stops
#print axioms nextEndless
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
