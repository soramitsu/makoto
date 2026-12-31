import TaskSelectionTotal

/-! A local alternative for the scheduler. If a pool can step and
    has no bound, some enabled action leads to a state with no bound.
    This holds when there are finitely many different successors,
    even for infinitely many possible external responses. -/
namespace Makoto.S1.Tasks.Duration
open Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s t u : State Q V F} {r : Pool Q V} {n k : Nat} {test : V → Prop}

def Limited (m : Machine Q V F) (test : V → Prop) (s : State Q V F) :=
  ∃ n, Bound.finishes m test n s

def Choice (m : Machine Q V F) (test : V → Prop) (s : State Q V F) :=
  ∀ r, Reachable m s (.running r) → (∃ t, Step m (.running r) t) →
    ¬ Limited m test (.running r) → ∃ t, Step m (.running r) t ∧ ¬ Limited m test t

theorem more (done : Bound.finishes m test n s) (le : n ≤ k) :
    Bound.finishes m test k s := by
  induction n generalizing k s with
  | zero =>
    cases s with
    | running | fault => contradiction
    | exit => rw [Bound.finishes]; exact done
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases s with
      | exit => exact done
      | fault => contradiction
      | running =>
        exact ⟨done.1,fun _ step => ih (done.2 _ step) (Nat.le_of_succ_le_succ le)⟩

theorem uniform {xs : List (State Q V F)} (each : ∀ s ∈ xs, Limited m test s) :
    ∃ k, ∀ s ∈ xs, Bound.finishes m test k s := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨⟨n,head⟩,rest⟩ := List.forall_mem_cons.mp each
    obtain ⟨k,tail⟩ := ih rest
    exact ⟨max n k,List.forall_mem_cons.mpr ⟨more head (Nat.le_max_left _ _),
      fun y mem => more (tail y mem) (Nat.le_max_right _ _)⟩⟩

theorem finiteChoice (finitely : ∀ r, Reachable m s (.running r) →
    ∃ xs : List (State Q V F), ∀ t, t ∈ xs ↔ Step m (.running r) t) : Choice m test s := by
  intro a run live endless
  obtain ⟨xs,exactly⟩ := finitely a run
  apply Classical.byContradiction
  intro all
  obtain ⟨k,done⟩ := uniform (m := m) (test := test) (xs := xs) fun t mem =>
    Classical.byContradiction fun bad => all ⟨t,(exactly t).mp mem,bad⟩
  exact endless ⟨k+1,live,fun t act => done t ((exactly t).mpr act)⟩

theorem supported {answers : Answers Q V F} (exactly : Exact m answers) (first : Bounded s)
    (supports : ∀ r, Reachable m s (.running r) → Supports m answers r) : Choice m test s := by
  apply finiteChoice
  intro a run
  obtain ⟨xs,ok⟩ := available (supports a run) (List.range a.tasks.next)
  have valid {dest} (path : Reachable m s dest) : Bounded dest := by
    induction path with
    | refl => exact first
    | step _ step ih => exact preserve ih step
  exact ⟨xs,fun _ => successors exactly (valid run) ok⟩

#print axioms more
#print axioms uniform
#print axioms finiteChoice
#print axioms supported
end Makoto.S1.Tasks.Duration
