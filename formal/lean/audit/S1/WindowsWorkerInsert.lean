import WindowsWorkerOrders

/-! A successful worker that is disposed of counts exactly once in the
    Windows ID supply. Its background history starts at the same counter
    as a rollback, because the rollback also consumes one ID. This says
    nothing about the cooperative name of a later task. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Links
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type} {s t : State V} {j : Nat} {xs : List (Change V)}

private theorem unique {u v w : Slot V} {es : List (Event V × Effect V)}
    (left : Run u es v) (right : Run u es w) : v = w := by
  induction left with
  | nil => cases right; rfl
  | cons step _ ih =>
    cases right with
    | cons go tail =>
      cases (Prod.mk.inj (Option.some.inj (go.symm.trans step))).1
      exact ih tail

private theorem clearLast (hs : Valid s) (j : Nat) :
    (view (link s j)).put (s.last+1) none = view (rollback s j) := by
  have empty := fresh hs.2.2 (Nat.le_refl (s.last+1))
  rw [undone,inserted]
  have saved := Split.overwrite (view s) (s.last+1) (some {owner := some j}) none
  have old := Split.unchanged (view s) (s.last+1)
  change (view s).put (s.last+1) (find (s.last+1) s.rows) = view s at old
  rw [empty] at old
  exact congrArg (fun r : Registry V => {r with next := s.last+2}) (saved.trans old)

theorem insertWorker (hs : Valid s) (room : s.last + 1 < 2^64)
    (own : Run (some {owner := some j}) (xs.flatMap (actions (s.last+1))) none)
    (safe : ∀ a e, (a,e) ∈ xs.flatMap (actions (s.last+1)) → a ≠ .reserve (s.last+1)) :
    Trace (link s j) xs t ↔ Trace (rollback s j) (xs.flatMap (apart (s.last+1))) t := by
  have started := (commit hs (.launch j room)).1
  have undoneOk := (commit hs (.rollback j room)).1
  have child : 1 < s.last+1 := Nat.lt_succ_of_le hs.1
  have head : find (s.last+1) (link s j).rows = some {owner := some j} := by
    simp [link,find]
  rw [← head] at own
  constructor
  · intro run
    have ht := (projects started run).1
    obtain ⟨off,localRun,_⟩ := (splitWorker started ht child (Nat.le_refl _)).mp run
    have gone : (view t).read (s.last+1) = none := unique localRun own
    rw [clearLast hs,← gone,Split.unchanged] at off
    exact (concrete undoneOk ht).mpr off
  · intro off
    obtain ⟨ht,back⟩ := projects undoneOk off
    have old : s.last+1 < (view (rollback s j)).next := by
      rw [undone]; exact Nat.lt_succ_self _
    have miss : (view (rollback s j)).read (s.last+1) = none := by
      rw [undone]; exact fresh hs.2.2 (Nat.le_refl _)
    have gone := (absent old miss back).1
    apply (splitWorker started ht child (Nat.le_refl _)).mpr
    refine ⟨?_,?_,safe⟩
    · rw [clearLast hs,← gone,Split.unchanged]
      exact back
    · change find (s.last+1) t.rows = none at gone
      rw [gone]; exact own

#print axioms insertWorker
end Makoto.S1.Cooperative.Lifecycle.Windows.Links
