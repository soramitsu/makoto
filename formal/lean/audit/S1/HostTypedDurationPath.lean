import HostTypedDurationLimit

/-! A deadline for a reachable state covers all outcomes,
    including faults and deadlocks. On a safe run its exact
    threshold counts the longest path to a legal exit. -/
namespace Makoto.S1.Tasks.Duration
open Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s t u : State Q V F} {r : Pool Q V} {n k : Nat} {test : V → Prop}

inductive Path (m : Machine Q V F) : Nat → State Q V F → State Q V F → Prop where
  | refl {s : State Q V F} : Path m 0 s s
  | next {s t u : State Q V F} {n : Nat} : Step m s t → Path m n t u → Path m (n+1) s u

theorem suffix (law : Safe m test s) (go : Step m s t) : Safe m test t := by
  intro u path
  apply law
  induction path with
  | refl => exact .step .refl go
  | step _ step ih => exact .step ih step

theorem length (done : Bound.finishes m test n s) (path : Path m k s t) : k ≤ n := by
  induction path generalizing n with
  | refl => exact Nat.zero_le _
  | next go _ ih =>
    cases go with
    | schedule live fire =>
      cases n with
      | zero => contradiction
      | succ => exact Nat.succ_le_succ (ih (done.2 _ (.schedule live fire)))

theorem longest (law : Safe m test s) (bound : Bound.finishes m test n s)
    (first : ∀ k, Bound.finishes m test k s → n ≤ k) :
    ∃ v, Path m n s (.exit v) ∧ test v := by
  induction n generalizing s with
  | zero =>
    cases s with
    | fault | running => contradiction
    | exit => exact ⟨_,.refl,bound⟩
  | succ n ih =>
    cases s with
    | fault => contradiction
    | exit => exact (Nat.not_succ_le_zero n (first 0 bound)).elim
    | running r =>
      have worst : ∃ t, Step m (.running r) t ∧
          ∀ k, Bound.finishes m test k t → n ≤ k := by
        cases n with
        | zero =>
          obtain ⟨_,step⟩ := bound.1
          exact ⟨_,step,fun _ _ => Nat.zero_le _⟩
        | succ n =>
          apply Classical.byContradiction
          intro no
          apply Nat.not_succ_le_self (n+1)
          apply first
          refine ⟨bound.1,fun t go => ?_⟩
          apply Classical.byContradiction
          exact fun bad => no ⟨t,go,fun _ done =>
            Nat.lt_of_not_ge fun le => bad (more done le)⟩
      obtain ⟨t,go,least⟩ := worst
      obtain ⟨v,path,ok⟩ := ih (suffix law go) (bound.2 _ go) least
      exact ⟨v,.next go path,ok⟩

theorem minimum (ok : Limited m test s) :
    ∃ n, Bound.finishes m test n s ∧ (∀ k, Bound.finishes m test k s ↔ n ≤ k) ∧
      ∃ v, Path m n s (.exit v) ∧ test v := by
  have first (k : Nat) (done : Bound.finishes m test k s) :
      ∃ n, Bound.finishes m test n s ∧ ∀ j, Bound.finishes m test j s → n ≤ j := by
    induction k with
    | zero => exact ⟨0,done,fun _ _ => Nat.zero_le _⟩
    | succ k ih =>
      by_cases sooner : Bound.finishes m test k s
      · exact ih sooner
      exact ⟨k+1,done,fun _ h => Nat.lt_of_not_ge (fun le => sooner (more h le))⟩
  obtain ⟨n,done,least⟩ := Exists.elim ok first
  exact ⟨n,done,fun k => ⟨least k,more done⟩,longest (correct ok) done least⟩

#print axioms suffix
#print axioms length
#print axioms longest
#print axioms minimum
end Makoto.S1.Tasks.Duration
