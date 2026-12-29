import HostCellRunBetween

/-! Count all interleavings from the first successful fork, including
    an atomic increment or completed return before the second spawn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Raw.Full Choices
set_option autoImplicit false
set_option maxHeartbeats 6000000

def early (waiting : Bool) (j : Nat) := (if waiting then 5 else 4) + (3-j)

inductive Stage (p : Schema.Program) (o : Heap.Oracle) (last worker : Start) :
    Table → Nat → Prop where
  | pending {r waiting j} (h : Between p o last worker r waiting j) :
      Stage p o last worker r (early waiting j)
  | later {base r yes j k} (h : PairRun (host p o) base r yes j k) :
      Stage p o last worker r ((3-j) + (turns yes-k))

variable {p : Schema.Program} {o : Heap.Oracle} {last worker : Start}
    {r u : Table} {i n k : Nat} {out : Choices.State}

theorem Stage.move (h : Stage p o last worker r n) (go : Chosen (host p o) r i out) :
    out = .fault .limit ∨ ∃ u k, out = .running u ∧ k < n ∧ Stage p o last worker u k := by
  cases h with
  | @pending r waiting j h =>
    right
    by_cases one : i = 1
    · subst i
      cases waiting
      · obtain ⟨q,read,fire⟩ := h.parent
        obtain ⟨yes,rfl⟩ := (branch (last := last) (worker := worker) read fire out).mp go
        exact ⟨_,_,rfl,by cases yes <;> simp [turns,early] <;> omega,.later (h.forks yes).2.2⟩
      · obtain ⟨v,step,next⟩ := h.conversion
        exact ⟨_,_,(step _).mp go,by simp [early],.pending next⟩
    by_cases two : i = 2
    · subst i
      obtain ⟨v,eq,next⟩ := h.workerStep go
      have := next.left.bound
      exact ⟨_,_,eq,by simp only [early]; omega,.pending next⟩
    obtain ⟨_,_,found,_⟩ := go
    rw [h.rest i one two] at found
    contradiction
  | @later base r yes j k h =>
    rcases h.move go with ⟨_,stop⟩|⟨_,u,eq,next⟩|⟨_,u,eq,next⟩
    · exact .inl stop
    · have := next.left.bound
      exact .inr ⟨_,_,eq,by omega,.later next⟩
    · have := next.right.turnsLeft
      exact .inr ⟨_,_,eq,by omega,.later next⟩

theorem Stage.parent (h : Stage p o last worker r n) :
    ∃ out, Chosen (host p o) r 1 out := by
  cases h with
  | @pending _ waiting _ h =>
    cases waiting
    · exact ⟨_,(h.forks false).1⟩
    · obtain ⟨_,step,_⟩ := h.conversion
      exact ⟨_,(step _).mpr rfl⟩
  | later pair => exact ⟨_,pair.progress⟩

theorem Stage.classify (h : Stage p o last worker r n)
    (reach : Tasks.Reachable (host p o) (.running r) out) :
    out = .fault .limit ∨ ∃ u k, out = .running u ∧ Stage p o last worker u k := by
  induction reach with
  | refl => exact .inr ⟨_,_,rfl,h⟩
  | step _ step ih =>
    rcases ih with rfl|⟨a,k,rfl,now⟩
    · cases step
    cases step with
    | @schedule _ i tag q _ read fire =>
      rcases now.move (i := i) ⟨_,_,read,fire⟩ with halt|⟨u,j,eq,_,next⟩
      · exact .inl halt
      · exact .inr ⟨_,_,eq,next⟩

theorem Stage.canStop (h : Stage p o last worker r n) :
    Tasks.Reachable (host p o) (.running r) (.fault .limit) := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    obtain ⟨v,go⟩ := h.parent
    have move : Tasks.Step (host p o) (.running r) v := by
      obtain ⟨_,_,read,fire⟩ := go
      exact .schedule read fire
    rcases h.move go with rfl|⟨u,k,rfl,lt,next⟩
    · exact .step .refl move
    have tail := ih k lt next
    suffices ∀ t, Tasks.Reachable (host p o) (.running u) t →
        Tasks.Reachable (host p o) (.running r) t from this _ tail
    intro t path
    induction path with
    | refl => exact .step .refl move
    | step _ act later => exact .step later act

theorem Stage.bound {path : Nat → Choices.State} {ids : Nat → Nat}
    (h : Stage p o last worker r k) (run : Decision.Run (host p o) path ids n)
    (beg : path i = .running r) : n ≤ i+k+1 := by
  induction k using Nat.strongRecOn generalizing i r with
  | ind k ih =>
    by_cases long : i+1 < n
    · obtain ⟨a,eq,go⟩ := run.continues beg long
      rcases h.move go with stop|⟨u,j,e,lt,next⟩
      · contradiction
      cases e
      have := ih j lt next eq
      omega
    · omega

#print axioms Stage.move
#print axioms Stage.parent
#print axioms Stage.classify
#print axioms Stage.canStop
#print axioms Stage.bound
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
