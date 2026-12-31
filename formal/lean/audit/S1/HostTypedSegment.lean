import HostTypedActive
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E V : Type} {cur : Raw.Cursor C} {p : Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {d : Raw.Full.Reply S U} {n : Nat}

variable [DecidableEq U]

/-- A task executes its ordinary instructions through its outer
    return. The finish operation handles a waiting joiner, retirement
    and rescheduling. The pool can contain other live tasks. -/
theorem segment {out : Raw.Full.Answer C S U}
    (law : Raw.Full.Lawful eng) (plain : Local cur eng p f)
    (ok : Raw.Full.drive cur eng p f b n cfg s = .success out)
    (codes : Codes U) (pool : Pool U) (others : Nat → Option (Raw.Config C))
    (idle : U) (live : pool.stop = .live) :
    run cur p b codes (active pool others cfg) (supply idle out.value out.choices) =
      finished codes pool others out.value out.state.ticks := by
  induction n generalizing cfg s out with
  | zero => contradiction
  | succ n ih =>
    rw [Raw.Full.drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i d effectOk
    have cmd := plain cfg s d effectOk
    have quiet := (noSwitch (cfg := cfg) law effectOk).2
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · rename_i status absent
      have one := activeRun (cur := cur) (b := b) codes pool others idle live cmd quiet rfl status
      cases rest : Raw.Full.drive cur eng p f b n (Raw.step cur p b d.advice cfg).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        have nonempty := (playback law plain rest codes pool.seed idle).1
        have more : q.choices.isEmpty = false := by
          cases h : q.choices with
          | nil => exact False.elim (nonempty h)
          | cons => rfl
        simp only [supply,more,Bool.false_eq_true,↓reduceIte,run,List.foldl_cons,one]
        exact ih rest
    · rename_i v status val
      split at ok <;> try contradiction
      cases ok
      exact activeReturn (cur := cur) (b := b) codes pool others v live cmd quiet rfl status

/-- The first tick replaces an old task clock with the pool clock. -/
theorem resume {x : System C U} (codes : Codes U) (xs : List (Answer U))
    (nonempty : xs ≠ []) (live : x.pool.stop = .live)
    (seen : x.stack x.pool.current.id = some cfg) :
    run cur p b codes x xs = run cur p b codes
      (active x.pool x.stack {cfg with ticks := x.pool.spent}) xs := by
  have overwrite : ∀ op out e, stacks cur p x op out e =
      stacks cur p (active x.pool x.stack {cfg with ticks := x.pool.spent}) op out e := by
    intro op out e
    funext i
    by_cases h : i = x.pool.current.id
    · simp [stacks,active,h]
    cases op <;> simp [stacks,active,h]
  cases xs with
  | nil => contradiction
  | cons a tail =>
    have same : tick cur p b codes x a =
        tick cur p b codes (active x.pool x.stack {cfg with ticks := x.pool.spent}) a := by
      have use : (active x.pool x.stack {cfg with ticks := x.pool.spent}).pool = x.pool := rfl
      have hit : (active x.pool x.stack {cfg with ticks := x.pool.spent}).stack x.pool.current.id =
          some {cfg with ticks := x.pool.spent} := by simp [active]
      simp only [tick,use,live,seen,hit,commit]
      rw [overwrite]
      rfl
    simp only [run,List.foldl_cons,same]

#print axioms segment
#print axioms resume
end Makoto.S1.Cooperative.Network.Typed
