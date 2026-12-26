import DataGoalCalls
import DataGoalMeaning

/-! A package with a specification function. `sum` returns `n + n`. Its contract
    says that this is `double n`, and an assertion repeats it. The obligations
    are valid for every meaning that follows the definition of `double`. Such a
    meaning exists, so the conclusion does not mention one.
    `data_goal.rs` builds the same package. -/
namespace Makoto.S1.Raw.Full.Goal.Example
open Schema
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false

def double : SpecFn :=
  ⟨⟨"main","double"⟩,[0],[⟨.Source "n" 0,.MathInt,false,false,span⟩],.MathInt,[],[],
    arith .Mul (math (.Int "2")) (math (.Local 0)),false,false,true,span⟩
def doubled (n : Spec) : Spec := math (.Call 0 [n])

def sum : Func :=
  ⟨⟨"main","sum"⟩,true,false,false,false,[],[⟨0,.Value⟩],int,[named "n" false,temp 0 int],
    among "1000",[rel .Eq result (doubled (var 0))],none,[],[],
    some [at' 0 (.Let 1 (.Binary .Add (.Copy 0) (.Copy 0))),
      at' 1 (.Ghost (.Assert (rel .Eq (var 1) (doubled (var 0))).prop .Auto)),at' 2 (.Return (some (.Copy 1)))],none,false,span⟩
def stated : Program :=
  {program with specFns := [double],fns := program.fns.take 5 ++ [sum,main],entry := some 6}

theorem statedAccepted : Calls.accepts handed stated = true := by cbv
theorem statedLayered : layered stated = true := by cbv
theorem statedGrounded : grounded stated (fun _ => 0) = true := by cbv

theorem doubles [M : Meaning] (own : Follows stated M) (k : Int) : Meaning.value 0 [.int k] = .int (2*k) := by
  rw [(own 0 double [.int k] rfl).1]
  simp [double,arith,math,mean,meanBinary,View.given,label,numeric,intOp,notBool',parse2]

theorem calledVal [Meaning] {ρ : Valuation} (x : Name) : (Term.app 0 (.cons (.var x) .nil)).val stated ρ = Meaning.value 0 [ρ x] := rfl

theorem statedSettled [M : Meaning] (own : Follows stated M) : Settled stated := by
  intro i f found body
  match i,found with
  | 0,found | 1,found | 2,found | 3,found | 4,found => cases found; cases body
  | 5,found | 6,found =>
    cases found
    refine sorted (by cbv) fun gs made => ?_
    cbv at made
    cases made
    intro g inside
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    repeat' rcases inside with rfl | inside
    all_goals try subst inside
    all_goals
      intro ρ fit hyps
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Term.holdsEq,calledVal] at hyps ⊢
      revert ρ
      linear
    all_goals
      simp only [doubles own,Image.int,Image.node.injEq,Label.int.injEq,and_true] at *
      omega
  | i+7,found => simp [stated,program] at found

/-- For every small number there are a depth and a number of steps from which
    each run returns its double. The statement mentions no meaning. -/
theorem summing {bytes : List UInt8} (read : decode bytes = some stated) (n : Int) (hn : 0 ≤ n ∧ n ≤ 1000) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 5 (sum.body.getD []),[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.entry bytes 5 [number n .I32] b fuel = .success out ∧ out.value = number (2*n) .I32 := by
  let M := meaning stated fun _ => 0
  have own : Follows stated M := meaningFollows statedGrounded
  have pre : Requires stated sum [number n .I32] := by
    refine ⟨.flat (by rfl),?_⟩
    intro c inside
    simp only [sum,among,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl <;>
      simp [rel,var,math,mean,meanBinary,inputs,number,image,label,parse0,parse1000,judgedYes,compared,intOp,isBool]
    all_goals omega
  obtain ⟨depth,steps,all⟩ := totalBytesStack read handedLend statedAccepted (statedSettled own) (layeredSound statedLayered)
    (fid := 5) rfl rfl rfl (oneAdmits (f := sum) n (by omega) rfl rfl) pre
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,ok,post,f,c,s,r,begins,_,_,_,_,live,shape,_⟩ := all b deep long fuel enough
  refine ⟨out,ok,?_⟩
  have index := begins.2.1
  cases (show some sum = some f from index)
  have post := post _ (.head _)
  rw [finalsPlain (by decide)] at post
  have int' : isBool stated .MathInt = false := by cbv
  have post : image out.value = .int (2*n) := by
    simpa [doubled,means,doubles own,rel,var,math,result,mean,meanBinary,inputs,number,image,label,judgedYes,int'] using post
  exact onlyNumber shape live post

theorem runsSum : ∃ q, Calls.enter stated 5 [number 21 .I32] ⟨40,2⟩ 40 = .success q ∧ q.value = number 42 .I32 := ⟨_,by cbv,rfl⟩

#print axioms statedSettled
#print axioms summing
#print axioms runsSum
end Makoto.S1.Raw.Full.Goal.Example
