import HostCellFiniteOrder

/-! Read the shared counter in the actual task pool. Each legal
    position of the load relative to the worker is attainable, and
    the saved word is exactly the number of increments so far. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Again (Count mark Lane Phase PairRun Plays)
open Choices (Chosen)
variable {p : Schema.Program} {f : Func} {z child g : Start} {s : Chain}
    {r u : Table} {n i : Nat} {out : Choices.State} {bs : List UInt8}

theorem Waiting.orders (h : Waiting p f z g r 0) (k : Nat) (le : k ≤ 3) :
    ∃ u, Tasks.Reachable (full p f) (.running r) (.running u) ∧ Waiting p f z g u k := by
  induction k with
  | zero => exact ⟨_,.refl,h⟩
  | succ k ih =>
    obtain ⟨u,reach,state⟩ := ih (by omega)
    obtain ⟨v,⟨_,_,read,fire⟩,next⟩ := state.next le
    exact ⟨v,.step reach (.schedule read fire),next⟩

theorem Waiting.bound {path : Nat → Choices.State} {ids : Nat → Nat} {j : Nat}
    (h : Waiting p f z g r n)
    (run : Decision.Run (full p f) path ids j) (beg : path i = .running r) :
    j ≤ i + (3-n) + 2 := by
  suffices ∀ k, 3-n ≤ k → j ≤ i + k + 2 from this _ (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn generalizing r i n with
  | ind k ih =>
    intro budget
    by_cases long : i+1 < j
    · obtain ⟨v,later,chosen⟩ := run.continues beg long
      by_cases main : ids i = 1
      · rw [main] at chosen
        obtain ⟨poll,_,pair⟩ := h.poll
        cases (poll _).mp chosen
        have endAt := pair.bound run later
        change j ≤ i+1+(3-n)+(0-0)+1 at endAt
        omega
      have other : ids i = 2 := by
        apply Classical.byContradiction
        intro no
        obtain ⟨_,_,bad,_⟩ := chosen
        rw [h.rest _ main no] at bad
        contradiction
      rw [other] at chosen
      obtain ⟨_,eq,state⟩ := h.worker chosen
      cases eq
      have := state.child.bound
      have := ih (3-(n+1)) (by omega) state later (Nat.le_refl _)
      omega
    · omega

theorem Waiting.terminal (h : Waiting p f z g r n)
    (reach : Tasks.Reachable (full p f) (.running r) out)
    (stop : Decision.Stopped (full p f) out) : out = .fault .limit := by
  have classify : (∃ u j, out = .running u ∧ Waiting p f z g u j) ∨
      ∃ v j, PairRun (full p f) v v false j 0 ∧
        Tasks.Reachable (full p f) (.running v) out := by
    clear stop
    induction reach with
    | refl => exact .inl ⟨_,_,rfl,h⟩
    | step _ step ih =>
      rcases ih with ⟨u,j,rfl,state⟩ | ⟨v,j,pair,earlier⟩
      · cases step with
        | @schedule _ who tag q result read fire =>
          have chosen : Chosen (full p f) u who _ := ⟨_,_,read,fire⟩
          by_cases parent : who = 1
          · subst who
            obtain ⟨poll,_,pair⟩ := state.poll
            cases (poll _).mp chosen
            exact .inr ⟨_,_,pair,.refl⟩
          by_cases job : who = 2
          · subst who
            obtain ⟨_,eq,next⟩ := state.worker chosen
            exact .inl ⟨_,_,eq,next⟩
          rw [state.rest who parent job] at read
          contradiction
      · exact .inr ⟨v,j,pair,.step earlier step⟩
  rcases classify with ⟨u,j,rfl,state⟩ | ⟨v,j,pair,after⟩
  · obtain ⟨_,_,read,fire⟩ := (state.poll.1 _).mpr rfl
    exact False.elim (stop _ (.schedule read fire))
  · exact pair.terminal after stop

#print axioms Waiting.orders
#print axioms Waiting.bound
#print axioms Waiting.terminal
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
