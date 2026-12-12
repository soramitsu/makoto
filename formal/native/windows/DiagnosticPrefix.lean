import Entries

namespace Windows

-- Stop just before the first WriteFile call. Exiting earlier or exhausting
-- the step bound leaves the requested prefix unproved.
def beforeWrite (p : Image) (s : State) : Nat → Option State
  | 0 => none
  | n+1 =>
    if s.pc = .api .writeFile then some s
    else match step p s with
      | some (.inr t) => beforeWrite p t n
      | _ => none

private theorem load_eq (p : Image) (cfg : Scenario) (s : State) (a : Val) (n : Nat) :
    load {p with scenario := cfg} s a n = load p s a n := by
  cases a <;> rfl

private theorem eval_eq (p : Image) (cfg : Scenario) (s : State) (a : Expr) :
    eval {p with scenario := cfg} s a = eval p s a := by
  induction a <;> simp only [eval, load_eq, *] <;> rfl

private theorem store_eq (p : Image) (cfg : Scenario) (s : State) (addr : Val)
    (size : Nat) (v : Val) :
    store {p with scenario := cfg} s addr size v = store p s addr size v := by
  cases addr <;> rfl

private theorem execute_eq (p : Image) (cfg : Scenario) (s : State) (i : Insn) :
    execute {p with scenario := cfg} s i = execute p s i := by
  simp only [execute, eval_eq, store_eq]
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
private theorem call_eq (p : Image) (cfg : Scenario) (s : State) (a : API) (event : Option Input)
    (ha : cfg.allocationFails = p.scenario.allocationFails)
    (hf : cfg.failAllocationAt = p.scenario.failAllocationAt)
    (hw : a ≠ .writeFile) :
    externalCall {p with scenario := cfg} s a event = externalCall p s a event := by
  have limit : ({p with scenario := cfg} : Image).limit = p.limit := rfl
  have sp : s.sp {p with scenario := cfg} = s.sp p := rfl
  cases a
  case writeFile => contradiction
  all_goals simp only [externalCall, sp, limit, load_eq, store_eq, ha, hf, if_true]

-- Before WriteFile, only the input tape and the two allocation controls
-- can influence execution. The continuation uses the new write schedule.
private theorem step_before_write (p : Image) (cfg : Scenario) (s : State)
    (hi : cfg.input = p.scenario.input)
    (ha : cfg.allocationFails = p.scenario.allocationFails)
    (hf : cfg.failAllocationAt = p.scenario.failAllocationAt)
    (hw : s.pc ≠ .api .writeFile) :
    step {p with scenario := cfg} s = step p s := by
  cases h : s.pc <;> simp only [step, h]
  case image =>
    have same (i : Insn) : execute {p with scenario := cfg}.withoutInput s i =
        execute p.withoutInput s i :=
      execute_eq p.withoutInput {cfg with input := []} s i
    simp only [same]
  case api a =>
    have other : a ≠ .writeFile := by
      intro eq
      subst a
      exact hw h
    have same (event : Option Input) :
        externalCall {p with scenario := cfg}.withoutInput s a event =
          externalCall p.withoutInput s a event :=
      call_eq p.withoutInput {cfg with input := []} s a event ha hf other
    simp only [external, hi, same]

theorem beforeWrite_sound (p : Image) (cfg : Scenario) (s t : State) (n : Nat)
    (o : Observation) (hi : cfg.input = p.scenario.input)
    (ha : cfg.allocationFails = p.scenario.allocationFails)
    (hf : cfg.failAllocationAt = p.scenario.failAllocationAt)
    (ok : beforeWrite p s n = some t)
    (finish : Finishes {p with scenario := cfg} t o) :
    Finishes {p with scenario := cfg} s o := by
  induction n generalizing s with
  | zero => simp [beforeWrite] at ok
  | succ n ih =>
    unfold beforeWrite at ok
    split at ok
    · cases ok
      exact finish
    · rename_i hw
      split at ok
      · rename_i next h
        exact .next ((step_before_write p cfg s hi ha hf hw).trans h) (ih next ok)
      · contradiction

end Windows
