import DataFullDrive

/-! Reducing the step budget can truncate execution, but cannot change
    a completed computation. This concerns the full raw driver with any
    effect engine, including arbitrary host replies and allocation streams. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace StepBudget

variable {C S V E : Type} {cur : Cursor C} {eng : Engine S V E}
  {p : Schema.Program} {f : Func} {b small : Budget} {n : Nat}
  {s : S} {c : Config C} {a : Advice}

theorem available (le : small.steps ≤ b.steps)
    (room : spent cur small c = false) : spent cur b c = false := by
  cases top : c.live.stack with
  | nil => simp [spent,top]
  | cons h tail =>
    cases h with
    | block x =>
      cases found : cur.fetch x <;> simp [spent,top,found] at room ⊢
      omega
    | loop l phase first =>
      cases phase <;> simp [spent,top] at room ⊢
      omega

theorem sameAct (depth : small.depth = b.depth) (cur : Cursor C) (c : Config C) (op : Op) :
    act cur small c op = act cur b c op := by
  cases op <;> try rfl
  simp only [act,depth]

theorem same (le : small.steps ≤ b.steps) (depth : small.depth = b.depth)
    (room : spent cur small c = false) :
    Raw.step cur p small a c = Raw.step cur p b a c := by
  unfold Raw.step
  cases top : c.live.stack with
  | nil => rfl
  | cons h tail =>
    cases h with
    | block x =>
      cases found : cur.fetch x with
      | none => simp only [dispatch,found,fetch]
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp [spent,top,found] at room
        have one : ¬ c.ticks+1 > small.steps := by omega
        have two : ¬ c.ticks+1 > b.steps := by omega
        simp only [dispatch,found,fetch,one,two,if_false,sameAct depth]
    | loop l phase first =>
      cases phase <;> try rfl
      simp [spent,top] at room
      have one : ¬ c.ticks+1 > small.steps := by omega
      have two : ¬ c.ticks+1 > b.steps := by omega
      simp only [dispatch,phaseStep,one,two,if_false]

/-- If the smaller execution encounters a limit, it is discharged
    independently of the larger run. Otherwise even the histories agree. -/
theorem compare (le : small.steps ≤ b.steps) (depth : small.depth = b.depth) :
    drive cur eng p f small n c s = drive cur eng p f b n c s ∨
      ∃ site ticks, drive cur eng p f small n c s = .rejected eng.limit site ticks := by
  induction n generalizing c s with
  | zero => exact .inl rfl
  | succ n ih =>
    simp only [drive]
    cases room : spent cur small c with
    | true => exact .inr ⟨_,_,rfl⟩
    | false =>
      rw [available le room]
      simp only [Bool.false_eq_true,if_false]
      cases effect : effectAt cur eng p f s c.live.stack with
      | error => exact .inl rfl
      | ok d =>
        simp only [same le depth room]
        cases typed : eng.shape p f d.data <;> simp only [ite_true,Bool.false_eq_true,ite_false]
        case false => exact .inl trivial
        cases status : (Raw.step cur p b d.advice c).status <;> cases ret : d.result <;>
          try exact .inl rfl
        rcases ih (c := (Raw.step cur p b d.advice c).state) (s := d.data) with eq | ⟨i,k,hit⟩
        · left; rw [eq]
        · right; rw [hit]; exact ⟨i,k,rfl⟩

end StepBudget
end Makoto.S1.Raw.Full
