import HostCellRelayFinal
import HostCellEntryMeter

/-! Transfer a checked continuous prefix to a different step
    allowance, preserving the depth and the entire final state.
    The last cursor may be exactly at the limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open WorkerTurn (Config Mem)
open Constructor.Entry (metered samePaid)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b d : Raw.Budget} {n : Nat}
    {c y : Config} {m u : Mem} {a : Raw.Advice} {xs : List Raw.Advice}

theorem sameStep (depth : b.depth = d.depth)
    (ok : (Raw.step Raw.machine p d a c).status = .running ∨
      (Raw.step Raw.machine p d a c).status = .returned)
    (paid : (Raw.step Raw.machine p d a c).state.ticks ≤ b.steps) :
    spent Raw.machine b c = false ∧ Raw.step Raw.machine p b a c = Raw.step Raw.machine p d a c := by
  have started := Nat.le_trans (Sequence.later a) paid
  have other : (Raw.step Raw.machine p d a c).status ≠ .switched := by
    rcases ok with running|returned <;> simp only [*,ne_eq] <;> decide
  have enough := (metered started other).mpr paid
  exact ⟨enough,samePaid (unspent ok) enough depth a⟩

theorem sameDepth (depth : b.depth = d.depth) :
    Continuous.aligned b c m = Continuous.aligned d c m := by
  simp only [Continuous.aligned,depth]

theorem continuous (depth : b.depth = d.depth) (paid : y.ticks ≤ b.steps)
    (ok : Continuous.run p f d n c m = some (y,u)) :
    Continuous.run p f b n c m = some (y,u) := by
  induction n generalizing c m with
  | zero =>
    rw [Continuous.run,sameDepth depth]
    exact ok
  | succ n ih =>
    rw [Continuous.run] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok
    obtain ⟨_,⟨⟨entry,shape⟩,_⟩,step⟩ := ok
    split at step <;> try contradiction
    rename_i s a data
    split at step <;> try contradiction
    rename_i ctrl
    have le := Continuous.Rounds.elapsed (Continuous.traced step).live
    obtain ⟨free,same⟩ := sameStep depth (.inl ctrl) (Nat.le_trans le paid)
    rw [Continuous.run]
    simp [sameDepth depth,entry,shape,free,guard,data,same,ctrl,ih step]

theorem controls (ok : EchoStart.run p d xs c = some y) :
    c.ticks ≤ y.ticks ∧ ∀ b : Raw.Budget, b.depth = d.depth → y.ticks ≤ b.steps →
      EchoStart.run p b xs c = some y := by
  induction xs generalizing c with
  | nil => cases ok; exact ⟨Nat.le_refl _,fun _ _ _ => rfl⟩
  | cons a xs ih =>
    rw [EchoStart.run] at ok
    split at ok <;> try contradiction
    rename_i go
    have rest := ih ok
    refine ⟨Nat.le_trans (Sequence.later a) rest.1,?_⟩
    intro b depth paid
    have same := (sameStep depth (.inl go) (Nat.le_trans rest.1 paid)).2
    rw [EchoStart.run,same,go]
    exact rest.2 b depth paid

theorem drops (ok : Continuous.drops p d c = some y) :
    c.ticks ≤ y.ticks ∧ ∀ b : Raw.Budget, b.depth = d.depth → y.ticks ≤ b.steps →
      Continuous.drops p b c = some y := by
  unfold Continuous.drops at ok ⊢
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact controls ok

#print axioms sameStep
#print axioms sameDepth
#print axioms continuous
#print axioms controls
#print axioms drops
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
