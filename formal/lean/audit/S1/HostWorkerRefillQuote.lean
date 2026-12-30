import HostWorkerRefillDispatch

/-! A rejected turn can propose a higher step allowance only after
    the worker was issued, with the right mutex, a valid payload and
    the exact reservation shortfall. Check all of these explicitly. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (Contains)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

open Tasks.Selection (readCell readCell_iff)
open EchoLock (stats statsValue)
open EchoLock.Record (recValue)
variable {base : Mutex.Machine} {r : Table} {i : Nat}

def quote (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine)
    (r : Table) (i : Nat) : Option Nat := do
  let .live 14 w ← r.tasks.read i | none
  let .fault .invalid := base.dispatch w | none
  let (k,_,d) ← request p b w
  guard (d.request.id == 1)
  let old ← readCell r 1 .mutex 2
  guard (statsValue old)
  return k

structure Shortfall (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Machine)
    (r : Table) (i k : Nat) : Prop where
  witness : ∃ w n d rx tx, r.tasks.read i = some (.live 14 w) ∧
    base.dispatch w = .fault .invalid ∧ Demand p b w k n d ∧ d.request.id = 1 ∧
    r.cells.read 1 = some ⟨.mutex,2,stats rx tx⟩ ∧ statsValue (stats rx tx) = true

theorem quoted (ok : quote p b base r i = some k) : Shortfall p b base r i k := by
  simp only [quote,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨slot,read,more⟩ := ok
  split at more <;> try contradiction
  split at more <;> try contradiction
  rename_i fault
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,beq_iff_eq,Option.pure_def,Option.some.injEq] at more
  obtain ⟨_,n,d,demand,_,id,old,cell,_,valid,rfl⟩ := more
  have shape : ∃ rx tx, old = stats rx tx := by
    unfold statsValue at valid
    split at valid <;> try contradiction
    exact ⟨_,_,rfl⟩
  obtain ⟨rx,tx,rfl⟩ := shape
  exact ⟨_,n,d,rx,tx,read,fault,requested demand,id,readCell_iff.mp cell,valid⟩

theorem Shortfall.trigger (h : Shortfall p b base r i k) :
    b.steps < k ∧ Tasks.Step base (.running r) (.fault .invalid) := by
  obtain ⟨w,n,d,_,_,live,failed,need,_⟩ := h.witness
  exact ⟨need.short,.schedule live (by rw [failed];exact .fault)⟩

#print axioms quoted
#print axioms Shortfall.trigger
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
