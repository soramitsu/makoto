import HostMixedShutdownWorkerEarlierRun
import HostCellContinuousSearch

/-! Clock slack cannot change the first pending operation.
    The extra search fuel from the earlier clock is harmless. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {c t : Config}
    {f : Func} {m u : Mem} {n i d k : Nat} {w : Start}

variable {plan : Plan}

def start (d : Nat) (w : Start) := {w with ctrl := prior d w.ctrl}

theorem samePlan (paid : d ≤ c.ticks) (hit : find p f b n i c m = some plan) (extra : Nat) :
    find p f b (n+extra) i (prior d c) m = some plan := by
  induction n generalizing c m i with
  | zero => contradiction
  | succ n ih =>
    rw [Nat.succ_add,find]
    rw [find] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.not_eq_true'] at hit
    obtain ⟨_,room,rest⟩ := hit
    have stack : (prior d c).live.stack = c.live.stack := rfl
    have actor : (prior d c).live.fid = c.live.fid := rfl
    simp only [unspent room,Bool.not_false,guard,ite_true,Option.bind_eq_bind,pure,
      Option.bind_some,stack,actor]
    have tail : ∀ (u : Mem) (a : Raw.Advice),
        (Raw.step Raw.machine p b a c).status = .running →
        find p f b n (i+1) (Raw.step Raw.machine p b a c).state u = some plan →
        (Raw.step Raw.machine p b a (prior d c)).status = .running ∧
        find p f b (n+extra) (i+1) (Raw.step Raw.machine p b a (prior d c)).state u =
          some plan := by
      intro u a status after
      obtain ⟨same,ctrl,elapsed⟩ := step (p := p) (b := b) paid a (.inl status)
      exact ⟨same.trans status,by rw [ctrl];exact ih elapsed after⟩
    split at rest <;> rename_i ok <;> simp only [ok,if_true,Bool.false_eq_true,if_false] <;>
      repeat' first | exact rest | split at rest <;> try contradiction
    all_goals
      rename_i u a eff _ status
      obtain ⟨go,done⟩ := tail u a status rest
      simp only [go,done]

theorem located (paid : d ≤ w.ctrl.ticks)
    (hit : locate p b w = some plan) : locate p b (start d w) = some plan := by
  simp only [locate,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit ⊢
  obtain ⟨f,slot,found⟩ := hit
  have room : Raw.rank b w.ctrl + 1 ≤ Raw.rank b (start d w).ctrl + 1 := by
    simp only [Raw.rank,Raw.charge,start,prior]
    omega
  obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le room
  refine ⟨f,slot,?_⟩
  rw [eq]
  exact samePlan paid found extra

#print axioms samePlan
#print axioms located

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
