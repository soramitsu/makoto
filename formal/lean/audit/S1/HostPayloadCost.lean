import HostPayloadAnswers

/-! The launch path needs exactly seven scheduler turns in the
    worst case, regardless of list lengths or aliases. All prefixes
    keep the original reference table and every exit returns the
    original lists in order. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Transfer
open Tasks
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {xs ys : List Nat} {s : SharedHeap.State}

open Tasks.Selection.Terminal
open Tasks.Selection.Terminal.Search
abbrev first (xs ys : List Nat) : Tasks.State Frame (List Nat) Unit :=
  Tasks.initial 0 (.publish xs ys)

theorem began (ok : Good s) (same : s.refs = xs ++ ys) :
    Holds owners read s (Payload.start 0 (.publish xs ys)) := by
  refine ⟨ok,fun id => ?_⟩
  simp only [same,total,Payload.start,push]
  change (xs ++ ys).count id = 0 + (xs ++ ys).count id + 0
  omega

theorem exactly (xs ys : List Nat) (n : Nat) :
    Tasks.Bound.finishes machine (fun _ => True) n (first xs ys) ↔ 7 ≤ n := by
  have lower := Search.correct precise (six xs ys)
  have upper := Search.correct precise (seven xs ys (fun _ => true) rfl)
  simp only [Bool.false_eq_true,true_iff,false_iff] at lower upper
  constructor
  · exact fun done => Nat.lt_of_not_ge fun le => lower (Duration.more done le)
  exact Duration.more upper

theorem output {v : List Nat} (run : Tasks.Reachable machine (first xs ys) (.exit v)) :
    v = xs ++ ys := by
  have yes := seven xs ys (fun w => decide (w = xs ++ ys)) (by simp)
  have hit := Search.post precise yes run
  exact of_decide_eq_true hit

theorem attained (xs ys : List Nat) :
    Tasks.Duration.Path machine 7 (first xs ys) (.exit (xs ++ ys)) := by
  have yes := seven xs ys (fun w => decide (w = xs ++ ys)) (by simp)
  have done := (Search.correct precise yes).mp rfl
  have least (k : Nat) (h : Tasks.Bound.finishes machine
      (fun w => decide (w = xs ++ ys) = true) k (first xs ys)) : 7 ≤ k := by
    have weaken (j : Nat) (x : Tasks.State Frame (List Nat) Unit)
        (good : Tasks.Bound.finishes machine (fun w => decide (w = xs ++ ys) = true) j x) :
        Tasks.Bound.finishes machine (fun _ => True) j x := by
      induction j generalizing x with
      | zero => cases x <;> first | contradiction | trivial
      | succ j ih =>
        cases x with
        | fault => contradiction
        | exit => trivial
        | running => exact ⟨good.1,fun _ step => ih _ (good.2 _ step)⟩
    exact (exactly xs ys k).mp (weaken k _ h)
  obtain ⟨v,path,ok⟩ := Duration.longest (Duration.correct ⟨_,done⟩) done least
  rw [of_decide_eq_true ok] at path
  exact path

theorem prefixes (ok : Good s) (same : s.refs = xs ++ ys) {a}
    (run : Tasks.Reachable machine (first xs ys) (.running a)) :
    Holds owners read s a := by
  obtain ⟨u,rfl,held,_⟩ := (Payload.correct (keep := fun x => x = s) goals trivial rfl (began ok same) policy run).2
  exact held

theorem final (ok : Good s) (same : s.refs = xs ++ ys) {v}
    (run : Tasks.Reachable machine (first xs ys) (.exit v)) :
    v = s.refs ∧ ∃ a, Tasks.Reachable machine (first xs ys) (.running a) ∧
      Tasks.Step machine (.running a) (.exit v) ∧ Holds owners read s (record a 0 v) := by
  obtain ⟨a,prior,last,u,rfl,held,_⟩ :=
    (Payload.correct (keep := fun x => x = s) goals trivial rfl (began ok same) policy run).2
  exact ⟨(output run).trans same.symm,a,prior,last,held⟩

#print axioms began
#print axioms exactly
#print axioms output
#print axioms attained
#print axioms prefixes
#print axioms final
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Transfer
