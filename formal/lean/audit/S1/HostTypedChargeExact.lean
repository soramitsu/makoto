import HostTypedChargeRoom

/-! Every finite stream provides its own reference clock. Bound
    the cost without premises about the program or the host replies,
    then locate the precise failure of every shorter clock. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {b other : Raw.Budget} {c : Codes V} {s : System C V} {a : Answer V}
variable [DecidableEq V] {xs : List (Answer V)} {fid : Nat} {seed : Seed}

private theorem commitSafe (active : s.pool.stop = .live)
    {op : Op} {e : Raw.Event C} (safe : e.status ≠ .abort .steps) :
    (commit cur p c s a op e).pool.stop ≠ .fault .steps := by
  let r := {s.pool with spent := e.state.ticks}
  have start : Registry.Simulation.Local r := .inl active
  have result := Registry.Simulation.classified start c a op e.status e.mark
  change (transit c r a op e.status e.mark).stop ≠ .fault .steps
  rcases result with (live|dead|bad)|⟨_,_,done⟩|⟨why,fail,fault⟩
  · simp [live]
  · simp [dead]
  · simp [bad]
  · simp [done]
  intro clash
  cases Terminal.fault.inj (fault.symm.trans clash)
  exact safe fail

theorem covered (active : s.pool.stop ≠ .fault .steps)
    (wide : s.pool.spent + xs.length ≤ b.steps) :
    (run cur p b c s xs).pool.stop ≠ .fault .steps := by
  induction xs generalizing s with
  | nil => exact active
  | cons a xs ih =>
    simp only [List.length_cons] at wide
    let u := tick cur p b c s a
    have bound : u.pool.spent ≤ s.pool.spent+1 := (charge cur p b b c s a).2
    have enough : s.pool.spent < b.steps := by omega
    apply ih (s := u) _ (by omega)
    unfold u tick
    cases live : s.pool.stop <;> try exact active
    cases s.stack s.pool.current.id with
    | none => simp [invalid]
    | some x =>
      let op := command cur p x
      exact commitSafe live (room cur p (advise s.pool a op) {x with ticks := s.pool.spent} enough)

def cost (cur : Raw.Cursor C) (p : Schema.Program) (depth : Nat) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs : List (Answer V)) : Nat :=
  (run cur p ⟨xs.length,depth⟩ c (initial cur p fid seed) xs).pool.spent

theorem exactClock (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (c : Codes V) (fid : Nat) (seed : Seed) (xs : List (Answer V)) :
    let n := cost cur p b.depth c fid seed xs
    let ref := run cur p ⟨xs.length,b.depth⟩ c (initial cur p fid seed) xs
    let out := run cur p b c (initial cur p fid seed) xs
    n ≤ xs.length ∧ n = cost Raw.source p b.depth c fid seed xs ∧
    (out.pool.stop = .fault .steps ↔ b.steps < n) ∧
    (if n ≤ b.steps then out = ref else
      out.pool.spent = b.steps+1 ∧ Cut cur p ⟨xs.length,b.depth⟩ b c (initial cur p fid seed) xs ∧
      Cut Raw.source p ⟨xs.length,b.depth⟩ b c (initial Raw.source p fid seed) xs) := by
  let top : Raw.Budget := ⟨xs.length,b.depth⟩
  have ok : (run cur p top c (initial cur p fid seed) xs).pool.stop ≠ .fault .steps :=
    covered (by simp [initial]) (by simp [initial,top])
  obtain ⟨limit,law⟩ := fromEntry (other := b) ok rfl
  have same := Network.execution cur p top c (initial cur p fid seed) xs
  rw [Network.start] at same
  dsimp only [cost]
  refine ⟨limit,?_,?_⟩
  · exact congrArg (fun z => z.pool.spent) same
  rw [show (⟨xs.length,b.depth⟩ : Raw.Budget) = top from rfl]
  split at law
  next fits =>
    rw [if_pos fits]
    exact ⟨by simp [law.1,ok,Nat.not_lt_of_ge fits],law.1⟩
  next low =>
    rw [if_neg low]
    obtain ⟨fault,spent,_,left,right⟩ := law
    exact ⟨iff_of_true fault (Nat.lt_of_not_ge low),spent,left,right⟩

#print axioms covered
#print axioms exactClock
end Makoto.S1.Cooperative.Network.Typed.Charge
