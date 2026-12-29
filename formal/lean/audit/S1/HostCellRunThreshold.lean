import HostCellRunBudget

/-! Exact resource threshold for a successful raw control prefix.
    The tick count can be smaller than the number of transitions. -/
namespace Makoto.S1.Raw
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000

variable {C : Type} {cur : Cursor C} {p : Schema.Program} {b d : Budget} {a : Advice}
  {c t : Config C} {xs : List Advice}

theorem withinBudget (early : c.ticks ≤ b.steps)
    (ok : (step cur p b a c).status ≠ .abort .steps) :
    (step cur p b a c).state.ticks ≤ b.steps := by
  unfold step at ok ⊢
  cases top : c.live.stack with
  | nil => exact early
  | cons h k =>
    rw [top] at ok
    cases h with
    | block x =>
      cases found : cur.fetch x with
      | none => simp only [dispatch,found,fetch]; exact early
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [dispatch,found,fetch] at ok ⊢
        split at ok
        · rename_i wait
          rw [if_pos wait]; exact early
        · rename_i stay
          rw [if_neg stay]
          split at ok
          · contradiction
          · rename_i paid
            rw [if_neg paid,(actionCost ..).2]
            exact Nat.le_of_not_gt paid
    | loop l phase first =>
      cases phase
      · simp only [dispatch,phaseStep] at ok ⊢
        split at ok
        · contradiction
        · rename_i paid
          rw [if_neg paid]; exact Nat.le_of_not_gt paid
      · simp only [dispatch,phaseStep]
        split <;> try exact early
        split <;> exact early
      · exact early

theorem continuedBound (early : c.ticks ≤ b.steps)
    (ok : continuing (step cur p b a c).status = true) :
    (step cur p b a c).state.ticks ≤ b.steps := by
  apply withinBudget early
  intro bad
  rw [bad] at ok
  contradiction

theorem returnedBound (early : c.ticks ≤ b.steps) (ok : run cur p b c xs = (.returned,t)) :
    t.ticks ≤ b.steps := by
  induction xs generalizing c with
  | nil => cases ok
  | cons a xs ih =>
    rw [run] at ok
    split at ok
    · rename_i active
      exact ih (continuedBound early active) ok
    · obtain ⟨done,rfl⟩ := Prod.mk.inj ok
      exact withinBudget early (by rw [done]; decide)

theorem runBound (early : c.ticks ≤ b.steps) (ok : run cur p b c xs = (.running,t)) :
    t.ticks ≤ b.steps := by
  induction xs generalizing c with
  | nil =>
    rw [run] at ok
    cases ok; exact early
  | cons a xs ih =>
    rw [run] at ok
    split at ok
    · rename_i active
      exact ih (continuedBound early active) ok
    · rename_i halt
      rw [(Prod.mk.inj ok).1] at halt; contradiction

theorem stepEither (steps : d.steps ≤ b.steps) (depth : d.depth = b.depth) :
    (step cur p d a c).status = .abort .steps ∨ step cur p d a c = step cur p b a c := by
  have eq (z : Config C) (op : Op) : act cur d z op = act cur b z op := by
    cases op <;> try rfl
    simp only [act,depth]
  unfold step
  have enough (paid : ¬ c.ticks+1 > d.steps) : ¬ c.ticks+1 > b.steps := by omega
  cases c.live.stack with
  | nil => exact .inr rfl
  | cons h k =>
    cases h with
    | block x =>
      cases found : cur.fetch x with
      | none => simp only [dispatch,found,fetch,or_true]
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [dispatch,found,fetch]
        split
        · exact .inr rfl
        · split
          · exact .inl rfl
          · rename_i paid
            exact .inr (by rw [if_neg (enough paid),eq])
    | loop l phase first =>
      cases phase <;> try exact .inr rfl
      simp only [dispatch,phaseStep]
      split
      · exact .inl rfl
      · rename_i paid
        exact .inr (by rw [if_neg (enough paid)])

theorem runEither (steps : d.steps ≤ b.steps) (depth : d.depth = b.depth) :
    (run cur p d c xs).1 = .abort .steps ∨ run cur p d c xs = run cur p b c xs := by
  induction xs generalizing c with
  | nil => exact .inr rfl
  | cons a xs ih =>
    rw [run,run]
    rcases stepEither (cur := cur) (p := p) (a := a) (c := c) steps depth with stop|eq
    · left; simp [stop,continuing]
    · rw [eq]
      split
      · exact ih
      · exact .inr rfl

theorem insufficient (start : c.ticks = 0) (depth : d.depth = b.depth)
    (ok : run cur p b c xs = (.running,t)) (short : d.steps < t.ticks) :
    (run cur p d c xs).1 = .abort .steps := by
  have enough := runBound (by rw [start]; omega) ok
  rcases runEither (cur := cur) (p := p) (c := c) (xs := xs) (by omega) depth with stop|same
  · exact stop
  · exact False.elim ((Nat.not_le.mpr short) (runBound (by rw [start]; omega) (same.trans ok)))

#print axioms withinBudget
#print axioms returnedBound
#print axioms continuedBound
#print axioms runBound
#print axioms stepEither
#print axioms runEither
#print axioms insufficient
end Makoto.S1.Raw
