import HostMixedShutdownWorkerEarlierSearch

/-! An earlier arrival preserves the live data, atomic operation
    and post-increment clock difference. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {c t : Config}
    {f : Func} {m u : Mem} {n i d k : Nat} {w : Start}

variable {a : Continuous.Counter}

def atomic (d : Nat) (a : Continuous.Counter) : Continuous.Counter :=
  ⟨start d a.before,prior d a.after⟩

theorem count (paid : d ≤ w.ctrl.ticks) (ok : Continuous.counter p b n w = some a) :
    Continuous.counter p b n (start d w) = some (atomic d a) ∧ d ≤ a.before.ctrl.ticks := by
  simp only [Continuous.counter,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok ⊢
  obtain ⟨f,slot,_,⟨here,code⟩,go⟩ := ok
  split at go <;> try contradiction
  rename_i aux
  simp only [Option.bind_eq_some_iff,Prod.exists] at go
  obtain ⟨c,m,ran,done⟩ := go
  split at done <;> try contradiction
  rename_i cur tail top
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,beq_iff_eq,
    Option.isNone_iff_eq_none] at done
  obtain ⟨stmt,next,fetch,_,⟨⟨⟨actor,enough⟩,blank⟩,empty⟩,done⟩ := done
  split at done <;> try contradiction
  rename_i hit
  split at done <;> try contradiction
  rename_i status
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at done
  obtain ⟨_,tick,rfl⟩ := done
  obtain ⟨early,age⟩ := travel paid ran
  obtain ⟨same,ctrl,_⟩ := step (p := p) (b := b) age {} (.inl status)
  have left := same.trans status
  have gap : (Raw.step Raw.machine p b {} (prior d c)).state.ticks =
      (prior d c).ticks + 1 := by
    rw [ctrl]
    simp only [prior,tick]
    omega
  refine ⟨⟨f,slot,(),⟨here,code⟩,?_⟩,age⟩
  have cell : (start d w).aux 2 = _ := aux
  rw [cell]
  simp only [Option.bind_eq_some_iff,Prod.exists]
  refine ⟨prior d c,m,early,?_⟩
  have stack : (prior d c).live.stack = .block cur :: tail := top
  rw [stack]
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,beq_iff_eq,
    Option.isNone_iff_eq_none]
  refine ⟨stmt,next,fetch,(),⟨⟨⟨actor,?_⟩,blank⟩,empty⟩,?_⟩
  · simp only [Bool.not_eq_true'] at enough ⊢
    exact unspent enough
  simp only [hit,left,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq]
  exact ⟨(),gap,by rw [ctrl];rfl⟩

#print axioms count

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
