import DataPackage
import HostTypedRun

/-! Package contracts for the typed cooperative driver. The budget and read stream
    are shared by execution, both schedulers and the public postcondition. The trace
    is synthesized by the driver, with no successful-run premise on the caller. -/
namespace Makoto.S1.Cooperative.Network.Typed.Contracts
open Schema Raw Raw.Full Raw.Full.Goal

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable [Meaning] {p : Schema.Program}

def Completed (p : Schema.Program) (i : Nat) (f : Func) (args : List Raw.Full.Value)
    (input : Calls.Oracle) (b : Raw.Budget) (n : Nat) : Prop :=
  ∃ out, Calls.enter p i args b n input = .success out ∧
    Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p i args b n out input ∧
    ∀ codes seed, Scheduled p i b codes seed out ∧ Delivered p i args b n input codes seed out

/-- Every budget yields the declared result on both cursors or a resource refusal.
    A total body has sufficient finite stack and step budgets for this read stream. -/
def Correct (p : Schema.Program) : Prop :=
  ∀ (i : Nat) (f : Func) (code : Raw.Block) (args : List Raw.Full.Value) (input : Calls.Oracle),
    p.fns[i]? = some f → f.body = some code → Static.Admissible p f args → Requires p f args →
    (∀ b n, Completed p i f args input b n ∨
      ∃ site ticks, Calls.enter p i args b n input = .rejected .limit site ticks) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ n, 10 * b.steps + 4 ≤ n → Completed p i f args input b n)

theorem lift (ok : Goal.Package.Correct p) : Correct p := by
  intro i f code args input index body good pre
  obtain ⟨safe,finite⟩ := ok i f code args input index body good pre
  constructor
  · intro b n
    rcases safe b n with ⟨out,run,post,ens⟩ | rejected
    · exact Or.inl ⟨out,run,post,ens,both run⟩
    · exact Or.inr rejected
  intro total
  obtain ⟨depth,steps,done⟩ := finite total
  refine ⟨depth,steps,fun b d s n fuel => ?_⟩
  obtain ⟨out,run,post,ens⟩ := done b d s n (by
    simp [Raw.rank,Raw.charge,Raw.bill,Raw.cost,Raw.start]
    omega)
  exact ⟨out,run,post,ens,both run⟩

/-- Replay acceptance suffices even for a checker with its own evidence alphabet. -/
theorem replay {α : Type} {r : Goal.Package.Replay α} {bs : List UInt8}
    {rows : List (List α)} {fuel : Nat}
    (ok : Goal.Package.verifyAt r fuel bs rows = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Correct p := by
  obtain ⟨same,valid⟩ := Goal.Package.correct ok
  exact ⟨same,Contracts.lift valid⟩

#print axioms lift
#print axioms replay
end Makoto.S1.Cooperative.Network.Typed.Contracts
