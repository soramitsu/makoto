import HostTaskAllowance

/-! Reduce the numeric termination obligation for every remaining
    scheduler action to advancing ticks and checked code targets.
    A grant pays for both tasks, a refusal only for the caller. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}
variable {q : Node obs} {inv : Contract obs} {rest : Driver obs} {o : Heap.Oracle}
    {m : Driver obs} {a : Action obs}

def moves (p : Schema.Program) (b : Raw.Budget) (m : Driver obs) (q : Node obs) :
    Action obs → Prop
  | .next v => Advance p b q v
  | .host ok k => ∀ v, ok v → Advance p b q (k v)
  | .fault _ | .ret _ => True
  | .spawn _ w k => Launch p q w ∧ ∀ id, Advance p b q (k id)
  | .join _ _ k | .intoInner _ _ _ k => ∀ v, Advance p b q (k v)
  | .newCell _ k => ∀ id, Advance p b q (k id)
  | .withLock _ _ call => ∀ v, Advance p b q (call.resume v)
  | .atomic _ t op => ∀ v, Advance p b q (op.commit (m.wrap t) v).1

theorem cheaperAt (ok : review p = .accepted) {v : Node obs} (step : Advance p b q v) :
    price b (rates p b) v < price b (rates p b) q :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (paid ok step)

theorem costs (ok : review p = .accepted) (step : moves p b m q a) :
    Tasks.Bound.spends m (price b (rates p b)) q a := by
  cases a <;> simp only [moves,Tasks.Bound.spends] at step ⊢
  · exact cheaperAt ok step
  · exact fun v h => cheaperAt ok (step v h)
  · exact ⟨cheaperAt ok (step.2 none),fun i => spawnCost ok (step.2 (some i)) step.1⟩
  all_goals exact fun v => cheaperAt ok (step v)

def Clocked (p : Schema.Program) (b : Raw.Budget) (inv : Contract obs) (rest : Driver obs) :=
  ∀ tag q, Separate q → inv.frame tag q → make p b q = none → wrapper p b q = none →
    ∀ o, moves p b (machine p b o rest) q (rest.dispatch q)

theorem remaining (ok : review p = .accepted) (steps : Clocked p b inv rest) :
    Remaining p b inv rest (rates p b) := by
  intro tag q free frame main wrap o
  exact costs ok (steps tag q free frame main wrap o)

theorem ranked (ok : review p = .accepted) (steps : Clocked p b inv rest)
    (goals : Constructor.AllGoals inv p b rest) (o : Heap.Oracle) :
    Tasks.Bound.ranked (machine p b o rest) (spec inv p b) (price b (rates p b)) :=
  rankedCalls goals (remaining ok steps)

#print axioms cheaperAt
#print axioms costs
#print axioms remaining
#print axioms ranked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
