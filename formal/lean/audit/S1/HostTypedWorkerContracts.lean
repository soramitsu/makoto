import HostTypedWorker
import HostTypedContractsStable
namespace Makoto.S1.Cooperative.Network.Typed.Contracts
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {d : Raw.Full.Reply S U} {n : Nat}

open Raw Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan

variable [Meaning] {i : Nat} {args : List Raw.Full.Value} {code : Raw.Block}

/-- A total ordinary body can start in a nonempty scheduler. The
    bound is local to the body. Its choice, charge and result do not
    depend on the peers, seed, previous expenditure or larger budgets.
    The next selected task can depend on the pool and its seed. -/
def InPool (p : Schema.Program) (i : Nat) (f : Func) (args : List Raw.Full.Value)
    (input : Calls.Oracle) : Prop :=
  ∃ bound : Nat, ∃ out : Calls.Good,
    Promises p f args out.memory.live.store out.value ∧
    ∀ (b : Raw.Budget) (n : Nat), bound ≤ b.depth → bound ≤ b.steps → bound ≤ n →
      Calls.enter p i args b n input = .success (Calls.More.widened (b.depth - bound) out) ∧
      ∀ (codes : Codes Raw.Full.Value) (x : System Raw.Window Raw.Full.Value),
        x.pool.stop = .live → x.pool.locks = [] →
        x.stack x.pool.current.id = Raw.beginAt Raw.machine p i →
        let y := Network.run Raw.machine p {b with steps := b.steps + x.pool.spent} codes x
          (supply Raw.Full.unit out.value out.choices)
        y.pool = Network.finish codes {x.pool with spent := out.state.ticks + x.pool.spent} out.value ∧
        y.pool.stop ≠ .invalid ∧ y.stack x.pool.current.id = none ∧
        (∀ j, j ≠ x.pool.current.id → y.stack j = x.stack j)

theorem Correct.inPool (valid : Correct p) (index : p.fns[i]? = some f)
    (body : f.body = some code) (good : Static.Admissible p f args)
    (pre : Requires p f args) (total : f.mayDiverge = false) (input : Calls.Oracle) :
    InPool p i f args input := by
  obtain ⟨bound,out,post,wide⟩ := valid.stable index body good pre total input
  refine ⟨bound,out,post,?_⟩
  intro b n depth steps fuel
  have done := (wide b n depth steps fuel).1
  exact ⟨done,fun codes x live clear fresh => stored done codes x live clear fresh⟩

theorem scheduledGoals {bs : List UInt8} {t : Packet} {ids : List Nat}
    (ok : Generated.check bs = some (p,t,ids)) (pass : Receipts.Regular.permits p = true)
    (goals : Generated.AllGoals p t) (eqs : Goal.Follows p (inferInstance : Meaning))
    (index : p.fns[i]? = some f) (body : f.body = some code) (good : Static.Admissible p f args)
    (pre : Requires p f args) (total : f.mayDiverge = false) (input : Calls.Oracle) :
    InPool p i f args input := by
  have valid := (generated ok pass goals).2.2.2 _ eqs
  exact valid.inPool index body good pre total input

#print axioms Correct.inPool
#print axioms scheduledGoals
end Makoto.S1.Cooperative.Network.Typed.Contracts
