import TaskSelectionDecision

/-! A successful search gives every admitted prefix its remaining
    allowance, a terminating continuation and the final result test. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s out : State Q V F} {r : Pool Q V} {q : Q} {i t n : Nat}
    {a : Action Q V F}
variable {b : Answers Q V F} {xs : List (State Q V F)}

variable {test : V → Bool}

theorem prefixes (ok : Exact m b) (yes : judge m b test n (initial t q) = some true)
    (ds : List (Decision V F)) (run : Replay m (initial t q) ds out) :
    ds.length ≤ n ∧ Bounded out ∧ Bound.finishes m (fun v => test v = true) (n-ds.length) out ∧
      ∃ more v, ds.length + more.length ≤ n ∧ Replay m out more (.exit v) ∧
        Replay m (initial t q) (ds ++ more) (.exit v) ∧ test v = true := by
  have done := (correct ok yes).mp rfl
  obtain ⟨le,rest⟩ := left done run
  exact ⟨le,bounded (path run),rest,finishPrefix done run⟩

theorem faultFree {why : F} (ok : Exact m b) (yes : judge m b test n (initial t q) = some true) :
    ¬ Reachable m (initial t q) (.fault why) := by
  intro reached
  obtain ⟨ds,path⟩ := exactReplay.mp reached
  have impossible := (prefixes ok yes ds path).2.2.1
  simp [Bound.finishes] at impossible

theorem post {v : V} (ok : Exact m b) (yes : judge m b test n (initial t q) = some true)
    (reached : Reachable m (initial t q) (.exit v)) : test v = true := by
  obtain ⟨ds,path⟩ := exactReplay.mp reached
  have done := (prefixes ok yes ds path).2.2.1
  simpa [Bound.finishes] using done

#print axioms prefixes
#print axioms faultFree
#print axioms post
end Makoto.S1.Tasks.Selection.Terminal.Search
