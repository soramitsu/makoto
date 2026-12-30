import HostMixedShutdownWorkerEarlier

/-! Replay the identical effects on an earlier clock. No slack
    is needed in the tape, stack or heap. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {c t : Config}
    {f : Func} {m u : Mem} {n i d k : Nat} {w : Start}

theorem unspent (free : spent Raw.machine b c = false) :
    spent Raw.machine b (prior d c) = false := by
  unfold spent prior at *
  dsimp only
  split at free
  · simp at free ⊢
    intro test
    have := free test
    omega
  · simp at free ⊢
    omega
  · rfl

theorem travel (paid : d ≤ c.ticks)
    (hit : Continuous.run p f b n c m = some (t,u)) :
    Continuous.run p f b n (prior d c) m = some (prior d t,u) ∧ d ≤ t.ticks := by
  induction n generalizing c m with
  | zero =>
    rw [Continuous.run] at hit ⊢
    split at hit <;> try contradiction
    rename_i valid
    have same : aligned b (prior d c) m = aligned b c m := rfl
    cases hit
    rw [same,if_pos valid]
    exact ⟨rfl,paid⟩
  | succ n ih =>
    rw [Continuous.run] at hit ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
      Bool.not_eq_true'] at hit
    obtain ⟨_,⟨⟨al,ok⟩,free⟩,rest⟩ := hit
    split at rest <;> try contradiction
    rename_i z a eff
    split at rest <;> try contradiction
    rename_i status
    obtain ⟨same,ctrl,elapsed⟩ := step (p := p) (b := b) paid a (.inl status)
    obtain ⟨done,charge⟩ := ih elapsed rest
    have al' : aligned b (prior d c) m = true := al
    have stack : (prior d c).live.stack = c.live.stack := rfl
    simp only [al',ok,unspent free,Bool.not_false,Bool.and_self,guard,ite_true,pure,
      Option.bind_eq_bind,Option.bind_some,stack,eff,same,status,ctrl,done,charge,and_self]

#print axioms unspent
#print axioms travel

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
