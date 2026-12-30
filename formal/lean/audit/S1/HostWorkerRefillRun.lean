import HostTaskSegmentFailure
import HostTaskLarger

/-! Raising the step allowance preserves each successful checked
    worker prefix. Depth, cursor, memory, host history and unused
    replies must agree, including in the middle of a nested call. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (Contains)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

structure Extension (b big : Raw.Budget) : Prop where
  steps : b.steps ≤ big.steps
  depth : big.depth = b.depth

theorem Extension.awake (up : Extension b big)
    (fresh : spent Raw.machine b c = false) : spent Raw.machine big c = false := by
  have le := up.steps
  unfold spent at fresh ⊢
  by_cases exhausted : big.steps ≤ c.ticks
  · have old : b.steps ≤ c.ticks := Nat.le_trans le exhausted
    simpa only [exhausted,old] using fresh
  split <;> simp [exhausted]

theorem Extension.stepped (up : Extension b big) {a : Raw.Advice}
    (running : (Raw.step Raw.machine p b a c).status = .running) :
    Raw.step Raw.machine p big a c = Raw.step Raw.machine p b a c :=
  Contains.step ⟨up.steps,Nat.le_of_eq up.depth.symm⟩ (by rw [running];rfl)

theorem Extension.ran (up : Extension b big) (ok : run p f b n c m = some (y,u)) :
    run p f big n c m = some (y,u) := by
  induction n generalizing c m with
  | zero => simpa only [run,aligned,up.depth] using ok
  | succ n ih =>
    rw [run] at ok ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨_,⟨⟨alignedAt,valid⟩,fresh⟩,more⟩ := ok
    have agree : aligned big c m = true := by simpa only [aligned,up.depth] using alignedAt
    split at more <;> try contradiction
    rename_i a step
    split at more <;> try contradiction
    rename_i running
    simp [agree,valid,up.awake fresh,up.stepped running,running,ih more]
    rfl

#print axioms Extension.awake
#print axioms Extension.stepped
#print axioms Extension.ran
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
