import DataRankedIteration

/-! A vector-valued recurrence may move words from the previous
    result to arbitrary positions or compute new wrapped sums. Its
    seed expression and its nonnegative values are unrestricted. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Iteration
open Schema Vectors
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {p : Program} {i n : Nat} {f : SpecFn} {c : Code}

def vector (n : Nat) (c : Code) : Bool :=
  Vectors.result n (previous c.bind) c.step

def closed (ok : vector n c = true) (p : Program) (f : SpecFn) (b : Meaning) :
    Closed p f c b where
  pool := fun _ => vectors (alphabet p) n
  seed := fun _ => Vectors.seed n
  start := fun _ => available p n
  step := fun _ _ _ member => bounded (given member _ _) ok

def check (n : Nat) (p : Program) (i : Nat) (f : SpecFn) :=
  (read p i f).any (vector n)

theorem admits (ok : check n p i f = true) : Countdown.Admits p i f := by
  obtain ⟨code,parse,yes⟩ := (Option.any_eq_true ..).mp ok
  exact fun b => works parse (closed yes p f b)

def accepts (n : Nat) : Sequential.Check :=
  fun p i f => Sequential.accepts p i f || check n p i f

theorem sound (n : Nat) : Sequential.Sound (accepts n) := by
  intro p i f ok
  rcases Bool.or_eq_true_iff.mp ok with old | fresh
  · exact Sequential.sound old
  · exact admits fresh

theorem solve {bound : Nat} {group later pending : Nat → Bool} {u : Plan}
    (ok : Sequential.combine (accepts n) bound group later p pending u = true) :
    Supply.Solvable p pending := Sequential.joined (sound n) bound group later ok

#print axioms admits
#print axioms sound
#print axioms solve
end Makoto.S1.Raw.Full.Goal.Ranked.Iteration
