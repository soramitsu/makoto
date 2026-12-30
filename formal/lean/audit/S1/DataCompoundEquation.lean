import DataCompoundEvaluation

/-! A successful computation agrees with every model of the original
    defining equations. Unsupported forms and exhausted fuel give no result. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

variable {p : Program} [m : Meaning] {n : Nat}

theorem evaluated (facts : Follows p m) :
    ∀ v e d, evaluate p n v e = some d → d = mean p v e := by
  induction n with
  | zero => intro v e d ok; cases ok
  | succ n ih =>
    rintro v ⟨k,ty,s⟩ d ok
    cases k with
    | Call i args => exact invoke facts ih ok
    | If c a b => exact conditional ih ok
    | Local i => simp [evaluate] at ok; rw [mean,← ok]
    | Bool b => simp [evaluate] at ok; rw [mean,← ok]
    | Int t =>
      simp only [evaluate,Option.map_eq_some_iff] at ok
      obtain ⟨x,read,rfl⟩ := ok
      simp [mean,read]
    | Neg a =>
      simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at ok
      obtain ⟨x,h,rfl⟩ := ok
      rw [mean,ih _ _ _ h]
    | Not a =>
      simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at ok
      obtain ⟨x,h,rfl⟩ := ok
      rw [mean,← ih _ _ _ h]
      by_cases yes : x.yes
      · simp [judged,trueExactly.mpr yes,yes]
      · have no := Bool.eq_false_iff.mpr (mt trueExactly.mp yes)
        simp [judged,no,yes]
    | Binary op a b =>
      simp only [evaluate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨x,left,y,right,h⟩ := ok
      rw [mean,← ih _ _ _ left,← ih _ _ _ right]
      exact bin h _
    | _ => simp [evaluate] at ok

#print axioms evaluated
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
