import HostTypedContractsRegular
import DataFuelMore
import DataRankedPackage

/-! A single finite allowance for a total function, independent of later budget
    increases. The resulting scheduler answers and final ticks stay fixed. The
    online store history changes only by widening unused stack space. -/
namespace Makoto.S1.Cooperative.Network.Typed.Contracts
open Schema Raw Raw.Full Raw.Full.Goal

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program}

/-- The same typed result also follows through the ranked package checker,
    where specification recursion has its own interpretation and replay. -/
theorem ranked {α : Type} {r : Goal.Package.Replay α} {d : Goal.Package.Defined.Derivation}
    {u : Ranked.Plan} {fuel : Nat} {bs : List UInt8} {rows : List (List α)}
    (ok : Ranked.verifyAt r d u fuel bs rows = some p) :
    Ranked.AllGoals p ∧ Decoded bs p := by
  obtain ⟨same,all,model,_,ok⟩ := Ranked.correct ok
  refine ⟨all,same,model,?_⟩
  intro m eqs
  letI : Meaning := m
  exact Contracts.lift (ok eqs)

variable [Meaning] {i : Nat} {f : Func} {code : Raw.Block}
  {args : List Raw.Full.Value} {input : Calls.Oracle}

/-- Choose one reference result before choosing any larger resources,
    external status codes or scheduler seed. -/
def Stable (p : Schema.Program) (i : Nat) (f : Func) (args : List Raw.Full.Value)
    (input : Calls.Oracle) : Prop :=
  ∃ bound : Nat, ∃ out : Calls.Good,
    Promises p f args out.memory.live.store out.value ∧
    ∀ (b : Raw.Budget) (n : Nat), bound ≤ b.depth → bound ≤ b.steps → bound ≤ n →
      let wide := Calls.More.widened (b.depth - bound) out
      Calls.enter p i args b n input = .success wide ∧
        Calls.Ensures p i args b n wide input ∧
        ∀ codes seed, Scheduled p i b codes seed out ∧ Delivered p i args b n input codes seed wide

theorem Correct.stable (valid : Correct p) (index : p.fns[i]? = some f)
    (body : f.body = some code) (good : Static.Admissible p f args)
    (pre : Requires p f args) (total : f.mayDiverge = false) (input : Calls.Oracle) :
    Stable p i f args input := by
  obtain ⟨safe,finite⟩ := valid i f code args input index body good pre
  obtain ⟨depth,steps,done⟩ := finite total
  let bound := max depth (10 * steps + 4)
  let small : Raw.Budget := ⟨steps,bound⟩
  obtain ⟨out,run,post,_⟩ := done small (Nat.le_max_left ..) (Nat.le_refl _) bound
    (Nat.le_max_right ..)
  refine ⟨bound,out,post,?_⟩
  intro b n d s fuel
  have later := Calls.More.larger (u := b) (b := small) d
    (by dsimp [small,bound] at *; omega) fuel run
  refine ⟨later,?_⟩
  rcases safe b n with ⟨other,ran,_,ens,entire⟩ | ⟨site,ticks,fail⟩
  · rw [later] at ran
    cases ran
    exact ⟨ens,entire⟩
  · rw [later] at fail
    contradiction

#print axioms ranked
#print axioms Correct.stable
end Makoto.S1.Cooperative.Network.Typed.Contracts
