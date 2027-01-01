import WindowsScheduleTree

/-! A route records the task selected before each step. It stops at
    the first return and cannot discard a live suffix or step past a
    fault. The same task consumes the same answers in the source cursor. -/
namespace Makoto.S1.Cooperative.Network.Explore
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {C V : Type}

variable [DecidableEq V]

inductive Route (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (c : Codes V) :
    System C V → List Nat → List (Answer V) → System C V → Prop where
  | done {s v} : s.pool.stop = .returned v → Route cur p b c s [] [] s
  | step {s ids a xs t} : s.pool.stop = .live →
      Route cur p b c (tick cur p b c s a) ids xs t →
      Route cur p b c s (s.pool.current.id::ids) (a::xs) t

variable {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget} {c : Codes V}
    {s t : System C V} {xs : List (Answer V)} {ids : List Nat}

theorem Route.finished (path : Route cur p b c s ids xs t) :
    run cur p b c s xs = t ∧ (∃ v, t.pool.stop = .returned v) ∧
    ∀ tail, run cur p b c s (xs ++ tail) = t := by
  induction path with
  | @done s v done =>
    refine ⟨rfl,⟨v,done⟩,fun tail => stopped cur p b c s tail ?_⟩
    rw [done]; exact nofun
  | step _ _ ih => exact ih

theorem Route.source (path : Route cur p b c s ids xs t) :
    Route Raw.source p b c (observe cur s) ids xs (observe cur t) := by
  induction path with
  | done done => exact .done done
  | @step s ids a xs t live _ ih =>
    rw [simulation] at ih
    exact Route.step (s := observe cur s) live ih

theorem Route.before (path : Route cur p b c s ids xs t)
    {front rest : List (Answer V)} {a : Answer V} (cut : xs = front ++ a::rest) :
    (run cur p b c s front).pool.stop = .live ∧
      ids[front.length]? = some (run cur p b c s front).pool.current.id := by
  induction path generalizing front with
  | done _ => cases front <;> contradiction
  | step live _ ih =>
    cases front with
    | nil => exact ⟨live,rfl⟩
    | cons x front =>
      obtain ⟨rfl,sub⟩ := List.cons.inj cut
      exact ih sub

#print axioms Route.finished
#print axioms Route.source
#print axioms Route.before
end Makoto.S1.Cooperative.Network.Explore
