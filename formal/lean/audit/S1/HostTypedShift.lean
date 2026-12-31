import HostTypedRun

/-! A worker's execution starts at the scheduler's current tick. Adding the
    same offset to the step budget preserves the remaining work at every
    statement, including loop entries and calls. It leaves the interpreter,
    stack depth budget and driver fuel unchanged. -/
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E : Type} {cur : Raw.Cursor C} {p : Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {n : Nat}

def later (offset : Nat) (e : Raw.Event C) : Raw.Event C :=
  {e with state := {e.state with ticks := e.state.ticks + offset}}

private theorem shiftAct (cur : Raw.Cursor C) (b : Raw.Budget) (cfg : Raw.Config C)
    (op : Raw.Op) (offset : Nat) :
    Raw.act cur {b with steps := b.steps + offset}
      {cfg with ticks := cfg.ticks + offset} op = later offset (Raw.act cur b cfg op) := by
  cases op <;> simp only [Raw.act] <;> try rfl
  all_goals split <;> rfl

/-- The entire event, including switch and abort cases, has the same
    continuation, mark and status on the scheduler's clock. -/
theorem shiftStep (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (a : Raw.Advice) (cfg : Raw.Config C) (offset : Nat) :
    Raw.step cur p {b with steps := b.steps + offset} a
      {cfg with ticks := cfg.ticks + offset} = later offset (Raw.step cur p b a cfg) := by
  have add : cfg.ticks + offset + 1 = cfg.ticks + 1 + offset := by omega
  have limit : (cfg.ticks + 1 + offset > b.steps + offset) ↔ cfg.ticks + 1 > b.steps := by omega
  simp only [Raw.step]
  cases cfg.live.stack with
  | nil => rfl
  | cons k tail =>
    cases k with
    | block code =>
      simp only [Raw.dispatch]
      cases cur.fetch code with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [Raw.fetch,add,limit]
        split
        · rfl
        split
        · rfl
        rw [← shiftAct]
    | loop l phase first =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep,add,limit] <;>
        repeat' first | rfl | split

private theorem shiftSpent (cur : Raw.Cursor C) (b : Raw.Budget)
    (cfg : Raw.Config C) (offset : Nat) :
    Raw.Full.spent cur {b with steps := b.steps + offset} {cfg with ticks := cfg.ticks + offset} =
      Raw.Full.spent cur b cfg := by
  have eq : (b.steps + offset ≤ cfg.ticks + offset) ↔ b.steps ≤ cfg.ticks := by omega
  simp only [Raw.Full.spent,eq]

def shiftOutcome (offset : Nat) :
    Raw.Full.Outcome C S U E → Raw.Full.Outcome C S U E
  | .success out => .success {out with state := {out.state with ticks := out.state.ticks + offset}}
  | .rejected why site ticks => .rejected why site (ticks + offset)

/-- Even on a refusal, the error and source site are unchanged and the
    reported tick is the corresponding tick of the scheduler. -/
theorem shiftDrive (cur : Raw.Cursor C) (eng : Raw.Full.Engine S U E) (p : Program)
    (f : Func) (b : Raw.Budget) (n : Nat) (cfg : Raw.Config C) (s : S) (offset : Nat) :
    Raw.Full.drive cur eng p f {b with steps := b.steps + offset} n
      {cfg with ticks := cfg.ticks + offset} s =
        shiftOutcome offset (Raw.Full.drive cur eng p f b n cfg s) := by
  induction n generalizing cfg s with
  | zero => rfl
  | succ n ih =>
    have add : cfg.ticks + offset + 1 = cfg.ticks + 1 + offset := by omega
    rw [Raw.Full.drive,Raw.Full.drive]
    simp only [shiftSpent,shiftStep,later,add]
    split
    · rfl
    cases Raw.Full.effectAt cur eng p f s cfg.live.stack with
    | error => rfl
    | ok d =>
      dsimp only
      split
      · cases (Raw.step cur p b d.advice cfg).status <;> cases d.result <;> try rfl
        · simp only
          rw [ih]
          cases Raw.Full.drive cur eng p f b n (Raw.step cur p b d.advice cfg).state d.data <;> rfl
        · simp only
          split <;> rfl
      · rfl

theorem shift {out : Raw.Full.Answer C S U}
    (ok : Raw.Full.drive cur eng p f b n cfg s = .success out) (offset : Nat) :
    Raw.Full.drive cur eng p f {b with steps := b.steps + offset} n
      {cfg with ticks := cfg.ticks + offset} s =
        .success {out with state := {out.state with ticks := out.state.ticks + offset}} := by
  rw [shiftDrive,ok]
  rfl

theorem shiftRejected {why : E} {site ticks : Nat}
    (ok : Raw.Full.drive cur eng p f b n cfg s = .rejected why site ticks) (offset : Nat) :
    Raw.Full.drive cur eng p f {b with steps := b.steps + offset} n
      {cfg with ticks := cfg.ticks + offset} s =
        .rejected why site (ticks + offset) := by
  rw [shiftDrive,ok]
  rfl

#print axioms shiftStep
#print axioms shiftDrive
#print axioms shift
#print axioms shiftRejected
end Makoto.S1.Cooperative.Network.Typed
