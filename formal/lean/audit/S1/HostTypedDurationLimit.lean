import HostTypedDurationChoice

/-! A bounded run passes its return test and cannot continue
    forever. Conversely a safe, progressing scheduler with local
    choice has a uniform deadline unless a single infinite execution
    avoids every terminal state. No fairness condition is imposed. -/
namespace Makoto.S1.Tasks.Duration
open Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s t u : State Q V F} {r : Pool Q V} {n k : Nat} {test : V → Prop}

def Valid (m : Machine Q V F) (test : V → Prop) : State Q V F → Prop
  | .running r => ∃ t, Step m (.running r) t
  | .exit v => test v
  | .fault _ => False

def Safe (m : Machine Q V F) (test : V → Prop) (s : State Q V F) :=
  ∀ t, Reachable m s t → Valid m test t

def Runs (m : Machine Q V F) (s : State Q V F) :=
  ∃ trace : Nat → State Q V F, trace 0 = s ∧ ∀ j, Step m (trace j) (trace (j+1))

theorem limits (ok : Limited m test s) (step : Step m s t) : Limited m test t := by
  obtain ⟨k,h⟩ := ok
  cases step with
  | schedule live act =>
    cases k with
    | zero => contradiction
    | succ k => exact ⟨k,h.2 _ (.schedule live act)⟩

theorem correct (ok : Limited m test s) : Safe m test s := by
  intro t run
  have here : Limited m test t := by
    induction run with
    | refl => exact ok
    | step _ step ih => exact limits ih step
  obtain ⟨k,h⟩ := here
  cases t with
  | fault => rw [Bound.finishes] at h; exact h
  | exit => rw [Bound.finishes] at h; exact h
  | running => cases k with
    | zero => contradiction
    | succ => exact h.1

theorem stops (ok : Limited m test s) : ¬ Runs m s := by
  obtain ⟨k,h⟩ := ok
  rintro ⟨trace,rfl,path⟩
  suffices ∀ n, ¬ Bound.finishes m test k (trace n) from this 0 h
  clear h
  induction k with
  | zero =>
    intro n done
    have go := path n
    generalize trace n = t at go done
    cases go
    contradiction
  | succ k ih =>
    intro n done
    apply ih (n+1)
    have go := path n
    generalize trace n = t at go done
    cases go with
    | schedule live act => exact done.2 _ (.schedule live act)

theorem endless (choices : Choice m test s) (safe : Safe m test s)
    (bad : ¬ Limited m test s) : Runs m s := by
  let A := {t : State Q V F // Reachable m s t ∧ ¬ Limited m test t}
  have advance (t : A) : ∃ u : A, Step m t.val u.val := by
    obtain ⟨t,run,no⟩ := t
    have h := safe _ run
    cases t with
    | fault => contradiction
    | exit => exact (no ⟨0,h⟩).elim
    | running r =>
      obtain ⟨u,step,rest⟩ := choices r run h no
      exact ⟨⟨u,.step run step,rest⟩,step⟩
  let trace : Nat → A := Nat.rec ⟨s,.refl,bad⟩ (fun _ prev => Classical.choose (advance prev))
  exact ⟨fun j => (trace j).val,rfl,fun j => Classical.choose_spec (advance (trace j))⟩

theorem criterion (choices : Choice m test s) :
    Limited m test s ↔ Safe m test s ∧ ¬ Runs m s :=
  ⟨fun h => ⟨correct h,stops h⟩,fun ⟨safe,no⟩ =>
    Classical.byContradiction fun bad => no (endless choices safe bad)⟩

#print axioms limits
#print axioms correct
#print axioms stops
#print axioms endless
#print axioms criterion
end Makoto.S1.Tasks.Duration
