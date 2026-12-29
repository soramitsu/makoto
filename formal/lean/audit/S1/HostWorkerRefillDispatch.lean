import HostWorkerRefillRequest

/-! An admitted lock needs the exact reservation, regardless of
    the actual callback charge. Above it the current referent
    determines a unique next table, with no choice of reply. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (Contains)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

open EchoLock (stats)
open EchoLock.Record (recValue)
variable {r : Table} {rx tx : Int}

theorem Demand.action (need : Demand p b w k n d) (up : Extension b big) :
    Rounds.action p big w =
      if k ≤ big.steps then .withLock d.request.id 2 (call p big d) else .fault .invalid := by
  rw [Rounds.action,up.located need.plan]
  simp only [dispatch,need.threshold up]
  by_cases funds : k ≤ big.steps <;> simp [funds]

theorem Demand.refused (need : Demand p b w k n d) :
    Rounds.action p b w = .fault .invalid := by
  rw [need.action (Extension.mk (Nat.le_refl _) rfl),if_neg (Nat.not_le.mpr need.short)]

theorem Demand.restored (need : Demand p b w k n d) (up : Extension b big) (funds : k ≤ big.steps)
    (old : r.cells.read d.request.id = some ⟨.mutex,2,stats rx tx⟩)
    (valid : EchoLock.statsValue (stats rx tx) = true) :
    ∃ x y ticks, let new := recValue rx tx x y
      Update p big d (stats rx tx) new ticks ∧
      ∀ (model : Mutex.Machine) (i tag : Nat) (out : Choices.State),
        Tasks.Fire model r i tag (Rounds.action p big w) out ↔
          out = .running (publish r i tag d new ticks) := by
  have ok : inspect p big n w = some d := by rw [need.threshold up,if_pos funds]
  obtain ⟨x,y,ticks,_,_,_,_,charged⟩ := Continuous.charged (reached ok) valid
  refine ⟨x,y,ticks,charged,?_⟩
  intro model i tag out
  rw [Rounds.action,up.located need.plan]
  exact unique charged ok old out

#print axioms Demand.action
#print axioms Demand.refused
#print axioms Demand.restored
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
