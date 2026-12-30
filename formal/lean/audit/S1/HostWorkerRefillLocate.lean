import HostWorkerRefillRun

/-! Extra time leaves the first shared operation unchanged, even
    when the worker crosses nested calls and reads more replies. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (Contains)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

variable {extra : Nat} {plan : Plan}

theorem Extension.found (up : Extension b big) (le : k ≤ extra)
    (ok : find p f b k n c m = some plan) : find p f big extra n c m = some plan := by
  induction k generalizing extra n c m with
  | zero => contradiction
  | succ k ih =>
    cases extra with
    | zero => omega
    | succ extra =>
      rw [find] at ok ⊢
      obtain ⟨_,fresh,go⟩ := Option.bind_eq_some_iff.mp ok
      have awake := up.awake (show spent Raw.machine b c = false by
        simpa [Calls.guarded] using fresh)
      simp only [awake,Bool.not_false,guard,if_true,Option.pure_def,Option.bind_eq_bind,
        Option.bind_some]
      simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_some] at go
      by_cases same : (c.live.fid == 7) = true
      all_goals first
        | rw [if_neg same] at go ⊢
        | rw [if_pos same] at go ⊢
          split at go <;> try exact go
      all_goals
        split at go <;> try contradiction
        split at go <;> try contradiction
        rename_i running
        rw [up.stepped running]
        simp only [running]
        exact ih (by omega) go

theorem Extension.located (up : Extension b big) (ok : locate p b w = some plan) :
    locate p big w = some plan := by
  obtain ⟨f,slot,found⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨f,slot,up.found
    (by unfold Raw.rank; have le := up.steps;omega) found⟩

#print axioms Extension.found
#print axioms Extension.located
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
