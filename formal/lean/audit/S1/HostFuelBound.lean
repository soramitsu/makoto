import HostFuelTick

namespace Makoto.S1.Cooperative.Network.Registry.Fuel
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

variable [DecidableEq V] {fid : Nat} {seed : Seed} {ys : List (Answer V)}

theorem accountRun (ok : Account b x n) (stream : List (Answer V))
    (live : (run cur p b c x stream).pool.stop = .live) :
    Account b (run cur p b c x stream) (n + stream.length) := by
  induction stream generalizing x n with
  | nil => exact ok
  | cons a rest ih =>
    have active : x.pool.stop = .live := by
      apply Classical.byContradiction
      intro off
      rw [stopped _ _ _ _ _ _ off] at live
      exact off live
    change (run cur p b c (tick cur p b c x a) rest).pool.stop = .live at live
    have still : (tick cur p b c x a).pool.stop = .live := by
      apply Classical.byContradiction
      intro off
      rw [stopped _ _ _ _ _ _ off] at live
      exact off live
    rw [List.length_cons,show n + (rest.length+1) = n+1 + rest.length by omega]
    exact ih (accountTick ok active still) live

theorem fromStart (live : (run cur p b c (initial cur p fid seed) ys).pool.stop = .live) :
    Account b (run cur p b c (initial cur p fid seed) ys) ys.length := by
  have init : Account b (initial cur p fid seed : System C V) 0 :=
    ⟨Nat.zero_le _, Nat.le_refl _, seedMass _ _ _ _⟩
  simpa using accountRun init ys live

/-- Each live answer spends a tick or decreases the work saved across
    task stacks. A charged step can create at most six units of work
    plus two for a new task. No well-formedness or fairness premise. -/
theorem termination {xs : List (Answer V)} (long : 8 * b.steps + 3 ≤ xs.length) :
    (run cur p b c (initial cur p fid seed) xs).pool.stop ≠ .live := by
  intro live
  obtain ⟨spent,_,limit⟩ := fromStart live
  have := limit 0
  omega

theorem stable {xs : List (Answer V)} (long : 8 * b.steps + 3 ≤ xs.length) :
    run cur p b c (initial cur p fid seed) (xs ++ ys) =
    run cur p b c (initial cur p fid seed) xs := by
  simp only [run,List.foldl_append]
  exact stopped cur p b c _ ys (termination long)

#print axioms accountRun
#print axioms fromStart
#print axioms termination
#print axioms stable
end Makoto.S1.Cooperative.Network.Registry.Fuel
