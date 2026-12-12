/- Share the input-independent part of a linked run across byte cases.
   The resumed execution has exactly the original step bound. -/
import Windows

namespace Windows

private theorem step_before_read (p : Image) (input : List Input) (s : State)
    (h : s.pc ≠ .api .readFile) :
    step {p with scenario := {p.scenario with input}} s = step p s := by
  cases e : s.pc with
  | api name =>
    have ne : name ≠ .readFile := by simp_all
    simp only [step, e, external, if_neg ne]
    rfl
  | _ => simp only [step, e] <;> rfl

-- Stop before the first read, exit or missing transition. Returning the
-- remaining fuel with the state lets run handle the stopping step itself.
private def advance (p : Image) : Nat → State → Nat × State
  | 0, s => (0, s)
  | n+1, s => if s.pc = .api .readFile then (n+1, s) else
      match step p s with
      | some (.inr t) => advance p n t
      | _ => (n+1, s)

def resume (p : Image) (input : List Input) (n : Nat) (s : State) : Option Observation :=
  let (k, t) := advance p n s
  run {p with scenario := {p.scenario with input}} k t

theorem resume_eq (p : Image) (input : List Input) (n : Nat) (s : State) :
    resume p input n s = run {p with scenario := {p.scenario with input}} n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [resume, advance]
    split
    · rfl
    · rename_i h
      split
      · rename_i _ hs
        rw [run, step_before_read p input s h, hs]
        exact ih _
      · rfl

end Windows
