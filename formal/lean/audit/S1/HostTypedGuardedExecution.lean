import HostTypedGuardedPacket
import DataFuelStream

/-! Every pair in the executable domain admits a run with the exact
    byte-level result, the raw replay and both scheduler witnesses.
    The returned expression uses the guarded, mutually recursive
    interpretation, including its true arithmetic preconditions. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

variable {a b : Int}

theorem ready (good : Addition.FitsSum a b) :
    Static.Admissible original (Addition.execute true true) (Addition.args a b) := by
  obtain ⟨lo,pos,bound⟩ := good
  refine ⟨rfl,?_,?_,?_⟩
  · intro i v d here decl
    match i,here with
    | 0,here => cases here; cases decl; exact Addition.fitsWord lo (by omega)
    | 1,here => cases here; cases decl; exact Addition.fitsWord pos (by omega)
    | i+2,here => simp [Addition.args] at here
  · simp [Addition.args,Value.live,Value.every,filled,Full.number]
  · simp [Addition.args,Value.owners,Kind.owns,Full.number]

theorem precondition [Meaning] (good : Addition.FitsSum a b) :
    Requires original (Addition.execute true true) (Addition.args a b) := by
  constructor
  · intro i v d t here decl slice
    match i,here with
    | 0,here => cases decl; contradiction
    | 1,here => cases decl; contradiction
    | i+2,here => simp [Addition.args] at here
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  simp only [Addition.upper,Fixture.test,Addition.plus,Addition.operand,Fixture.number,mean,meanBinary,compared,
    intOp,Addition.arg0,Addition.arg1,Image.numInt,numeric,judgedYes]
  exact good.2.2

theorem returned [M : Meaning] (eqs : Follows original M) (good : Addition.FitsSum a b)
    {s : Store} {v : Raw.Full.Value}
    (post : Promises original (Addition.execute true true) (Addition.args a b) s v) :
    image v = .int (a+b) := by
  have hit := post ⟨Addition.contract,.SpecFile,sp⟩ List.mem_cons_self
  have left : finals (Addition.execute true true) (Goal.inputs (Addition.args a b)) s 0 = .int a := Addition.arg0 (a := a) (b := b)
  have right : finals (Addition.execute true true) (Goal.inputs (Addition.args a b)) s 1 = .int b := Addition.arg1 (a := a) (b := b)
  have math : isBool original .MathInt = false := rfl
  simp only [Addition.contract,Fixture.test,Addition.result,Fixture.number,Fixture.call,Addition.operand,mean,means,
    left,right,math,if_false,Bool.false_eq_true,(sum eqs good).1,meanBinary,judgedYes] at hit
  exact hit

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

theorem executes (good : Addition.FitsSum a b) (input : Calls.Oracle) :
    ∃ depth steps, ∀ budget : Raw.Budget, depth ≤ budget.depth → steps ≤ budget.steps →
    ∀ k, 10 * budget.steps + 4 ≤ k →
    ∃ out, Calls.streamedEntry core 0 (Addition.args a b) budget k input = .success out ∧
      out.value = Full.number (a+b) .U64 ∧
      Calls.Ensures original 0 (Addition.args a b) budget k out input ∧
      ∀ codes seed, Scheduled original 0 budget codes seed out ∧
        Cooperative.Network.Typed.Delivered original 0 (Addition.args a b) budget k input codes seed out := by
  letI : Meaning := Groups.model original Addition.ranks
  have certified := execution.2.1 _ modelExists 0 (Addition.execute true true) _ (Addition.args a b) input
    rfl rfl (ready good) (precondition good)
  obtain ⟨depth,steps,run⟩ := certified.2 rfl
  refine ⟨depth,steps,fun budget dep st k fuel => ?_⟩
  obtain ⟨out,hit,post,ens,sched⟩ := run budget dep st k fuel
  rw [Calls.streamRead decoded]
  refine ⟨out,hit,?_,ens,sched⟩
  obtain ⟨f,c,s,r,beg,_,_,_,_,_,ty,_⟩ := ens
  have idx : original.fns[0]? = some f := beg.2.1
  have id : Addition.execute true true = f := Option.some.inj idx
  subst f
  exact concreteByte ty (returned modelExists good post)


#print axioms ready
#print axioms precondition
#print axioms returned
#print axioms concreteByte
#print axioms executes
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
