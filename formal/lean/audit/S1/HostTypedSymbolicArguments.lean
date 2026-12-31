import HostTypedSymbolicFixture

/-! Nonempty public precondition and exact return meaning. For every
    representable first argument there is at least one admissible
    second argument, including at the unsigned maximum. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def args (a b : Int) := [Full.number a .U64, Full.number b .U64]
def FitsSum (a b : Int) := 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ Goal.high .U64

variable {a b : Int}

theorem available (x : Int) (lo : 0 ≤ x) (hi : x ≤ Goal.high .U64) :
    FitsSum x 0 := ⟨lo,Int.le_refl _,by simpa using hi⟩

theorem fitsWord (lo : 0 ≤ a) (hi : a ≤ Goal.high .U64) :
    fits original false 64 (.Int .U64) (Full.number a .U64) = true := by
  have lt : a < 2 ^ Data.bits .U64 := by
    change a ≤ 2 ^ Data.bits .U64 - 1 at hi
    omega
  change (decide (IntTy.U64 = IntTy.U64) && decide (0 ≤ a ∧ a < 2 ^ Data.bits .U64)) = true
  exact Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true ⟨lo,lt⟩⟩

theorem ready (good : FitsSum a b) :
    Static.Admissible original (execute true true) (args a b) := by
  obtain ⟨lo,pos,bound⟩ := good
  refine ⟨rfl,?_,?_,?_⟩
  · intro i v d here decl
    match i,here with
    | 0,here => cases here; cases decl; exact fitsWord lo (by omega)
    | 1,here => cases here; cases decl; exact fitsWord pos (by omega)
    | i+2,here => simp [args] at here
  · simp [args,Value.live,Value.every,filled,Full.number]
  · simp [args,Value.owners,Kind.owns,Full.number]

theorem arg0 : Goal.inputs (args a b) 0 = .int a := by
  simp [Goal.inputs,args,Full.number,image,label,Image.int]

theorem arg1 : Goal.inputs (args a b) 1 = .int b := by
  simp [Goal.inputs,args,Full.number,image,label,Image.int]

theorem precondition [Meaning] (good : FitsSum a b) :
    Requires original (execute true true) (args a b) := by
  constructor
  · intro i v d t here decl slice
    match i,here with
    | 0,here => cases decl; contradiction
    | 1,here => cases decl; contradiction
    | i+2,here => simp [args] at here
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  simp only [upper,Fixture.test,plus,operand,Fixture.number,mean,meanBinary,compared,
    intOp,arg0,arg1,Image.numInt,numeric,judgedYes]
  exact good.2.2

theorem returned [M : Meaning] (eqs : Follows original M) (good : FitsSum a b)
    {s : Store} {v : Raw.Full.Value}
    (post : Promises original (execute true true) (args a b) s v) :
    image v = .int (a+b) := by
  have hit := post ⟨contract,.SpecFile,sp⟩ List.mem_cons_self
  have left : finals (execute true true) (Goal.inputs (args a b)) s 0 = .int a := arg0 (a := a) (b := b)
  have right : finals (execute true true) (Goal.inputs (args a b)) s 1 = .int b := arg1 (a := a) (b := b)
  have math : isBool original .MathInt = false := rfl
  simp only [contract,Fixture.test,result,Fixture.number,Fixture.call,operand,mean,means,
    left,right,math,if_false,Bool.false_eq_true,(computes eqs a b good.1).1,meanBinary,judgedYes] at hit
  exact hit

#print axioms available
#print axioms fitsWord
#print axioms ready
#print axioms precondition
#print axioms returned
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
