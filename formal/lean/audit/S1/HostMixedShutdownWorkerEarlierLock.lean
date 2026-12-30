import HostMixedShutdownWorkerEarlierSearch
import HostCellContinuousPay

/-! An earlier lock is reached with the same request. Charge
    up to the largest legal callback at the later cursor. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {c t : Config}
    {f : Func} {m u : Mem} {n i d k : Nat} {w : Start}

variable {r : Continuous.Lock}

def lock (d : Nat) (r : Continuous.Lock) : Continuous.Lock :=
  ⟨start d r.node,r.request,prior d r.parent⟩

theorem request (paid : d ≤ w.ctrl.ticks) (hit : Continuous.inspect p b n w = some r) :
    Continuous.inspect p b n (start d w) = some (lock d r) ∧ d ≤ r.parent.ticks := by
  simp only [Continuous.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Calls.guarded,Option.pure_def,Bool.and_eq_true,beq_iff_eq] at hit ⊢
  obtain ⟨f,slot,_,⟨here,decl⟩,c,m,ran,go⟩ := hit
  split at go <;> try contradiction
  rename_i cur tail top
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Option.some.injEq,decide_eq_true_eq] at go
  obtain ⟨stmt,next,found,_,⟨⟨atSite,time⟩,depth⟩,req,capture,rfl⟩ := go
  obtain ⟨short,elapsed⟩ := travel paid ran
  refine ⟨⟨f,slot,(),⟨here,decl⟩,prior d c,m,short,?_⟩,Nat.le.step elapsed⟩
  have stack : (prior d c).live.stack = .block cur :: tail := top
  rw [stack]
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Option.some.injEq,decide_eq_true_eq]
  refine ⟨stmt,next,found,(),⟨⟨atSite,?_⟩,depth⟩,req,capture,?_⟩
  · change c.ticks - d + 27 ≤ b.steps
    omega
  have time' : c.ticks - d + 1 = c.ticks+1-d := by omega
  simp only [lock,start,prior,EchoLock.suspended,Buffer.update,time']

theorem resumed (paid : d ≤ r.parent.ticks) (bound : k ≤ 23) :
    Continuous.back (lock d r) k =
      start (d + (23-k)) (Continuous.back r 23) ∧
      d + (23-k) ≤ (Continuous.back r 23).ctrl.ticks := by
  have eq : r.parent.ticks-d+k = r.parent.ticks+23-(d+(23-k)) := by omega
  constructor
  · simp only [Continuous.back,lock,start,prior,EchoLock.Context.resume,Raw.Nesting.resume,eq]
  change d + (23-k) ≤ r.parent.ticks + 23
  omega

#print axioms request
#print axioms resumed

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
