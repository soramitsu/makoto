import HostTaskEchoRetry

/-! Check a real next ordinary operation after increasing the worker clock.
    Keep the control, memory, depth, tape and current cursor fixed. The
    diagnostic is independent of any scheduler safety judgment. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal Raw
open Mutex.Accept.Continuous (eng)
open Mutex.Accept.WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {q : Mutex.Start}
    {c z y : Raw.Config Window} {mem out final : Mem} {n : Nat}

def restart (p : Schema.Program) (b big : Raw.Budget) (q : Mutex.Start) :
    Option (Raw.Config Window × Mem × Raw.Config Window × Mem) := do
  guard (b.steps < big.steps && b.depth == big.depth)
  let (z,out) ← diagnose p b q
  let f ← p.fns[7]?
  let (y,final) ← Mutex.Accept.Continuous.run p f big 1 z out
  guard (z.ticks < y.ticks)
  return (z,out,y,final)

structure Restarted (p : Schema.Program) (b big : Raw.Budget) (q : Mutex.Start)
    (z : Raw.Config Window) (out : Mem) (y : Raw.Config Window) (final : Mem) : Prop where
  clock : b.steps < big.steps
  stack : b.depth = big.depth
  old : WorkerStop p b q z out
  paid : z.ticks < y.ticks
  step : ∃ f, p.fns[7]? = some f ∧ Mutex.Accept.Continuous.Path p f big 1 z out y final

theorem restarted (hit : restart p b big q = some (z,out,y,final)) :
    Restarted p b big q z out y final := by
  simp only [restart,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,⟨clock,depth⟩,_,_,cut,f,slot,_,_,moved,_,paid,rfl,rfl,rfl,rfl⟩ := hit
  exact ⟨clock,depth,workerIff.mp cut,paid,f,slot,Mutex.Accept.Continuous.traced moved⟩

theorem appendOperation (path : Live Raw.machine eng p f big n c mem z out)
    (one : Live Raw.machine eng p f big 1 z out y final) :
    Live Raw.machine eng p f big (n+1) c mem y final := by
  induction path with
  | here => exact one
  | more go _ ih => exact .more go (ih one)

theorem Restarted.replay (h : Restarted p b big q z out y final) :
    z.ticks = b.steps ∧ spent Raw.machine b z = true ∧
    (Raw.step Raw.machine p b {} z).status = .abort .steps ∧
    spent Raw.machine big z = false ∧ z.ticks < y.ticks ∧
    ∃ f n, p.fns[7]? = some f ∧
      Live Raw.machine eng p f b n q.ctrl q.data.host z out ∧
      (∀ fuel, n < fuel → drive Raw.machine eng p f b fuel q.ctrl q.data.host =
        .rejected .limit (place Raw.machine z.live.stack) (b.steps + 1)) ∧
      Live Raw.machine eng p f big n q.ctrl q.data.host z out ∧
      Live Raw.machine eng p f big 1 z out y final ∧
      Live Raw.machine eng p f big (n+1) q.ctrl q.data.host y final := by
  obtain ⟨used,abort,f,n,slot,path,limit⟩ := h.old.actual
  obtain ⟨g,found,moved⟩ := h.step
  cases Option.some.inj (slot.symm.trans found)
  have again := ordinaryPrefix (big := big) ⟨Nat.le_of_lt h.clock,(Nat.le_of_eq h.stack)⟩ path
  exact ⟨h.old.exactTime,used,abort,(h.old.larger h.clock (Nat.le_of_eq h.stack)).1,h.paid,
    f,n,slot,path,limit,again,moved.live,appendOperation again moved.live⟩

#print axioms restarted
#print axioms appendOperation
#print axioms Restarted.replay
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
