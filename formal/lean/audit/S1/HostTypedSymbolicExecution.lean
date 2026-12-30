import HostTypedSymbolicRows
import HostTypedSymbolicArguments
import DataFuelStream

/-! All admissible unsigned inputs, including those much larger than
    the symbolic checker budget. Raw execution returns their exact sum
    with the same source replay and both cooperative witnesses. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536
open Cooperative.Network.Typed

theorem concreteByte {v : Raw.Full.Value} {n : Int}
    (ty : fits original false 64 (.Int .U64) v = true)
    (eq : image v = .int n) : v = Full.number n .U64 := by
  cases v with
  | node kind xs =>
    cases kind <;> cases xs <;> try contradiction
    case box.cons _ _ rest => cases rest <;> contradiction
    case some.cons _ rest => cases rest <;> contradiction
    case number.nil x t =>
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ty
      obtain ⟨rfl,_⟩ := ty
      have same : x = n := by simpa [image,label,Image.int,Image.num] using congrArg Image.num eq
      rw [same]
      rfl

theorem executes {a b : Int} (good : FitsSum a b) (input : Calls.Oracle) :
    ∃ depth steps, ∀ budget : Raw.Budget, depth ≤ budget.depth → steps ≤ budget.steps →
    ∀ k, 10 * budget.steps + 4 ≤ k →
    ∃ out, Calls.streamedEntry core 0 (args a b) budget k input = .success out ∧
      out.value = Full.number (a+b) .U64 ∧
      Calls.Ensures original 0 (args a b) budget k out input ∧
      ∀ codes seed, Scheduled original 0 budget codes seed out ∧
        Cooperative.Network.Typed.Delivered original 0 (args a b) budget k input codes seed out := by
  letI : Meaning := Groups.model original ranks
  have certified := execution.2.1 _ meaning 0 (execute true true) _ (args a b) input
    rfl rfl (ready good) (precondition good)
  obtain ⟨depth,steps,run⟩ := certified.2 rfl
  refine ⟨depth,steps,fun budget dep st k fuel => ?_⟩
  obtain ⟨out,hit,post,ens,sched⟩ := run budget dep st k fuel
  rw [Calls.streamRead decoded]
  refine ⟨out,hit,?_,ens,sched⟩
  obtain ⟨f,c,s,r,beg,_,_,_,_,_,ty,_⟩ := ens
  have idx : original.fns[0]? = some f := beg.2.1
  have id : execute true true = f := Option.some.inj idx
  subst f
  exact concreteByte ty (returned meaning good post)

theorem boundary (input : Calls.Oracle) :
    ∃ b k out, Calls.streamedEntry core 0 (args (Goal.high .U64) 0) b k input = .success out ∧
      out.value = Full.number (Goal.high .U64) .U64 := by
  obtain ⟨depth,steps,ok⟩ := executes (available (Goal.high .U64) (by decide) (Int.le_refl _)) input
  obtain ⟨out,run,value,_⟩ := ok ⟨steps,depth⟩ (Nat.le_refl _) (Nat.le_refl _) _ (Nat.le_refl _)
  exact ⟨_,_,out,run,by simpa using value⟩

#print axioms concreteByte
#print axioms executes
#print axioms boundary
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
