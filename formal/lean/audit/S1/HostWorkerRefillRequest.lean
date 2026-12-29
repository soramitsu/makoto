import HostWorkerRefillLocate

/-! Diagnose only an exhausted mutex reservation. The short budget
    must already reach this exact shared site. Re-run the checker
    with the requested time before admitting the request. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (Contains)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

def atStep (b : Raw.Budget) (steps : Nat) : Raw.Budget := {b with steps}

def request (p : Schema.Program) (b : Raw.Budget) (w : Start) :
    Option (Nat × Nat × Lock) := do
  let .lock n ← locate p b w | none
  let f ← p.fns[7]?
  let (c,_) ← run p f b n w.ctrl w.data.host
  let fee := c.ticks + 27
  guard (b.steps < fee)
  let d ← inspect p (atStep b fee) n w
  return (fee,n,d)

structure Demand (p : Schema.Program) (b : Raw.Budget) (w : Start)
    (k n : Nat) (d : Lock) : Prop where
  plan : locate p b w = some (.lock n)
  path : ∃ f c m, p.fns[7]? = some f ∧ run p f b n w.ctrl w.data.host = some (c,m) ∧
    k = c.ticks + 27
  short : b.steps < k
  authorized : inspect p (atStep b k) n w = some d

theorem requested (ok : request p b w = some (k,n,d)) : Demand p b w k n d := by
  obtain ⟨plan,found,more⟩ := Option.bind_eq_some_iff.mp ok
  cases plan <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at more
  obtain ⟨f,slot,c,m,run,_,short,_,check,rfl,rfl,rfl⟩ := more
  exact ⟨found,⟨f,c,m,slot,run,rfl⟩,short,check⟩

theorem Demand.threshold (need : Demand p b w k n d) (up : Extension b big) :
    inspect p big n w = if k ≤ big.steps then some d else none := by
  obtain ⟨_,⟨f,c,m,slot,ran,rfl⟩,short,ready⟩ := need
  have raised : Extension b (atStep b (c.ticks + 27)) := ⟨Nat.le_of_lt short,rfl⟩
  have h := reached ready
  simp only [inspect,slot,Option.bind_eq_bind,Option.bind_some,up.ran ran,
    raised.ran ran,h.worker,h.recognized,beq_self_eq_true,Bool.and_true] at ready ⊢
  by_cases enough : c.ticks + 27 ≤ big.steps
  · simpa [enough,up.depth,atStep] using ready
  simp [enough,guard]
  split <;> try rfl
  rename_i cur _ _
  cases Raw.machine.fetch cur <;> rfl

#print axioms requested
#print axioms Demand.threshold
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
