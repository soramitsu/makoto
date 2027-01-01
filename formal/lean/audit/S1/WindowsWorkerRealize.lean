import WindowsWorkerRegistry

/-! Every committed registry history can be carried out on the worker
    list under the task lock. Failed thread creation hides the temporary
    owner, so we can use the root for that intermediate link. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Links
set_option autoImplicit false

variable {V : Type} {s : State V} {xs : List (Change V)} {r : Registry V}

private theorem realizeStep {a : Change V} (ok : Valid s) (move : Commit (view s) a r) :
    ∃ t, Step s a t ∧ view t = r := by
  cases move with
  | fail => exact ⟨s,.fail,rfl⟩
  | skip room =>
    refine ⟨rollback s 1,.rollback 1 room,?_⟩
    rw [undone]
    rfl
  | spawn i room => exact ⟨link s i,.launch i room,inserted s i⟩
  | @update i a v e worker other go =>
    have hit : find i s.rows ≠ none := by
      intro miss
      change step (find i s.rows) a = some (v,e) at go
      rw [miss] at go
      contradiction
    exact ⟨_,.update worker other go,visible ok i v hit⟩

theorem realizes (ok : Valid s) (run : Interleaving (view s) xs r) :
    ∃ t, Trace s xs t ∧ Valid t ∧ view t = r := by
  induction xs generalizing s r with
  | nil =>
    cases run
    exact ⟨s,.nil s,ok,rfl⟩
  | cons a xs ih =>
    cases run with
    | cons move rest =>
      obtain ⟨t,act,rfl⟩ := realizeStep ok move
      obtain ⟨u,tail,valid,last⟩ := ih (commit ok act).1 rest
      exact ⟨u,.cons act tail,valid,last⟩

#print axioms realizes
end Makoto.S1.Cooperative.Lifecycle.Windows.Links
