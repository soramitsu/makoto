import DataGoalCalls

/-! A package with an exclusive slice. `writes` writes to the first element of a
    slice of any length, and `keeps` lends an array of its own to it. All
    obligations are valid. A caller from outside may lend any slice that is not
    empty and not longer than the limit of the obligations.
    `data_goal.rs` builds the same package. -/
namespace Makoto.S1.Raw.Full.Goal.Example
open Schema
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

def row : Ty := .Slice int
def seen : Spec := ⟨.View ⟨.Local 0,row,span⟩,.Seq int,span⟩
def head' : Spec := math (.Lift ⟨.SeqIndex seen (math (.Int "0")),int,span⟩)
def usize0 : Operand := .Const (.Int "0" .Usize)

def writes : Func :=
  ⟨⟨"main","writes"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.Value⟩],.Unit,
    [⟨.Source "s" 0,row,false,false,span⟩,named "x" false,temp 0 (.Int .Usize)],
    [rel .Lt (math (.Int "0")) (math (.SeqLen seen))],[rel .Eq head' (var 1)],none,[],[],
    some [at' 0 (.BoundsCheck 2 usize0 ⟨0,[]⟩),at' 1 (.Assign ⟨0,[.Index 2]⟩ (.Copy 1)),at' 2 (.Return none)],none,false,span⟩
def keeps : Func :=
  ⟨⟨"main","keeps"⟩,true,false,false,false,[],[⟨0,.Value⟩],int,
    [named "n" false,⟨.Source "own" 0,four,false,true,span⟩,temp 0 four,temp 1 (.Int .Usize),temp 2 int],
    [],[adds "0"],none,[],[],
    some [at' 0 (.Let 2 (.Repeat zero' 4)),at' 1 (.Assign ⟨1,[]⟩ (.Copy 2)),at' 2 (.Call none (.Fn 5) [.Mut ⟨1,[]⟩,.Value (.Copy 0)] []),
      at' 3 (.BoundsCheck 3 usize0 ⟨1,[]⟩),at' 4 (.Let 4 (.Load ⟨1,[.Index 3]⟩)),at' 5 (.Return (some (.Copy 4)))],none,false,span⟩
def rows : Program := {program with fns := program.fns.take 5 ++ [writes,keeps,main],entry := some 7}

theorem rowsAccepted : Calls.accepts handed rows = true := by cbv
theorem rowsLayered : layered rows = true := by cbv
theorem rowsMost : most rows int = 18446744073709551615 := by cbv

theorem fitRow {p : Program} {t : Ty} {d : Image} (fit : Fit p false (.Slice t) d) : ∃ xs, d = .node .list xs := by
  cases fit; exact ⟨_,rfl⟩

theorem rowsSettled : Settled rows := by
  intro i f found body
  match i,found with
  | 0,found | 1,found | 2,found | 3,found | 4,found => cases found; cases body
  | 5,found | 6,found | 7,found =>
    cases found
    refine sorted (by cbv) fun gs made => ?_
    cbv at made
    cases made
    intro g inside
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    repeat' rcases inside with rfl | inside
    all_goals try subst inside
    all_goals lists
    all_goals try omega
    all_goals try grind [nthReplace]
    all_goals rename_i hyps
    all_goals first
      | (obtain ⟨-,-,some',rfl,-,-,eq,-⟩ := hyps
         rw [eq,partsOf,nthReplace (by omega) (by omega) (by omega),if_pos rfl]; done)
      | (obtain ⟨-,-,-,-,-,-,-,one,same,rfl,-,-,read,-⟩ := hyps
         rw [← same,partsOf] at one
         rw [one] at read
         simpa only [Image.numInt,Int.add_zero] using congrArg Image.num read)
  | i+8,found => simp [rows,program] at found

/-- For every number there are a depth and a number of steps from which each
    run of the caller returns it. -/
theorem keeping {bytes : List UInt8} (read : decode bytes = some rows) (n : Int) (hn : -2147483648 ≤ n ∧ n ≤ 2147483647) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 6 (keeps.body.getD []),[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.entry bytes 6 [number n .I32] b fuel = .success out ∧ out.value = number n .I32 := by
  obtain ⟨depth,steps,all⟩ := totalBytesStack read handedLend rowsAccepted rowsSettled (layeredSound rowsLayered) (fid := 6) rfl rfl rfl
    (oneAdmits (f := keeps) n hn rfl rfl) ⟨.flat (by rfl),nofun⟩
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,ok,post,f,c,s,r,begins,_,_,_,_,live,shape,_⟩ := all b deep long fuel enough
  refine ⟨out,ok,?_⟩
  have index := begins.2.1
  cases (show some keeps = some f from index)
  have post := post _ (.head _)
  rw [finalsPlain (by decide)] at post
  have post : image out.value = .int n := by
    simpa [adds,rel,arith,var,math,result,mean,meanBinary,inputs,number,image,label,judgedYes,numeric,intOp,notBool',parse0] using post
  exact onlyNumber shape live post

/-- A slice of numbers. -/
def numbers (xs : List Int) : Value := .node .array (xs.map (number · .I32))

theorem numbersOwn (xs : List Int) : (numbers xs).owners = [] := by
  simp only [numbers,Value.owners,Kind.owns]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Value.owners,Kind.owns,number]

/-- Called from outside with any slice of numbers that is not empty and not
    longer than the limit, `writes` leaves the number in its first element. -/
theorem writing {bytes : List UInt8} (read : decode bytes = some rows) (xs : List Int) (x : Int)
    (hxs : ∀ n ∈ xs, -2147483648 ≤ n ∧ n ≤ 2147483647) (hx : -2147483648 ≤ x ∧ x ≤ 2147483647)
    (some' : 0 < xs.length) (short : xs.length ≤ 18446744073709551615) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 5 (writes.body.getD []),[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.entry bytes 5 [numbers xs,number x .I32] b fuel = .success out ∧
          (nth (.int 0) (image (slot out.memory.live.store 0)).children 0).num = x := by
  have pre : Requires rows writes [numbers xs,number x .I32] := by
    refine ⟨fun k v d ty here decl slice => ?_,fun c inside => ?_⟩
    · match k,here with
      | 0,here =>
        cases here; cases decl; cases slice
        rw [rowsMost]
        show (xs.map (number · .I32)).length ≤ _
        simpa using short
      | 1,here => cases decl; cases slice
      | k+2,here => simp at here
    · simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at inside
      subst inside
      simp [rel,seen,math,mean,meanBinary,inputs,numbers,image,label,parse0,judgedYes,compared,intOp,isBool,some']
  have good : Static.Admissible rows writes [numbers xs,number x .I32] := by
    refine ⟨rfl,?_,?_,?_⟩
    · intro i v d here decl
      match i,here with
      | 0,here =>
        cases here; cases decl
        simp [fits,numbers,number,row,int,Data.inRange,Data.bits,Data.signed]
        exact ⟨by omega,fun n inside => by have := hxs n inside; omega⟩
      | 1,here =>
        cases here; cases decl
        simp [fits,named,number,int,Data.inRange,Data.bits,Data.signed]; omega
      | i+2,here => simp at here
    · simp [Value.live,Value.every,filled,numbers,number]
    · simp [Value.owners,Kind.owns,numbersOwn,number]
  obtain ⟨depth,steps,all⟩ := totalBytesStack read handedLend rowsAccepted rowsSettled (layeredSound rowsLayered) (fid := 5) rfl rfl rfl good pre
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,ok,post,_⟩ := all b deep long fuel enough
  refine ⟨out,ok,?_⟩
  have post := post _ (.head _)
  have int' : isBool rows .MathInt = false := by cbv
  have now : finals writes (inputs [numbers xs,number x .I32]) out.memory.live.store 0 = image (slot out.memory.live.store 0) := rfl
  have last : finals writes (inputs [numbers xs,number x .I32]) out.memory.live.store 1 = .int x := by
    simp [finals,writes,exclusive,inputs,number,image,label]
  simp [rel,head',seen,var,math,mean,meanBinary,judgedYes,numeric,intOp,int',parse0,now,last] at post
  have zero : default rows int = .int 0 := by cbv
  rw [← zero,post]; rfl

theorem runsKeeps : ∃ q, Calls.enter rows 6 [number 5 .I32] ⟨40,2⟩ 40 = .success q ∧ q.value = number 5 .I32 := ⟨_,by cbv,rfl⟩

#print axioms rowsSettled
#print axioms keeping
#print axioms writing
#print axioms runsKeeps
end Makoto.S1.Raw.Full.Goal.Example
