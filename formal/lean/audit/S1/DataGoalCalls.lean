import DataGoalCases
import DataGoalLevel
import DataGoalRule

/-! A package whose functions call each other. `bump` adds one, `twice` calls
    it two times, and `down` calls itself until it reaches zero. All their
    obligations are valid. In a second package `twice` lacks its bounds: the
    precondition of `bump` is then a false obligation, and a run faults. In a
    third one a function lends its parameter twice, and in a fourth one the
    loans are exclusive and the callee writes to them.
    `data_goal.rs` builds the same packages. -/
namespace Makoto.S1.Raw.Full.Goal.Example
open Schema
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

def among (hi : String) : List Clause := [rel .Le (math (.Int "0")) (var 0),rel .Le (var 0) (math (.Int hi))]
def adds (n : String) : Clause := rel .Eq result (arith .Add (var 0) (math (.Int n)))

def bump : Func :=
  ⟨⟨"main","bump"⟩,true,false,false,false,[],[⟨0,.Value⟩],int,[named "n" false,temp 0 int],
    among "100",[adds "1"],none,[],[],some nextCode,none,false,span⟩

def twiceCode : Block :=
  [at' 0 (.Call (some 1) (.Fn 5) [.Value (.Copy 0)] []),at' 1 (.Call (some 2) (.Fn 5) [.Value (.Copy 1)] []),
   at' 2 (.Return (some (.Copy 2)))]
def twice (bounds : List Clause) : Func :=
  ⟨⟨"main","twice"⟩,true,false,false,false,[],[⟨0,.Value⟩],int,[named "n" false,temp 0 int,temp 1 int],
    bounds,[adds "2"],none,[],[],some twiceCode,none,false,span⟩

def downCode : Block :=
  [at' 0 (.Let 1 (.Binary .Eq (.Copy 0) zero')),at' 1 (.If (.Copy 1) [at' 2 (.Return (some zero'))] []),
   at' 3 (.Let 2 (.Binary .Sub (.Copy 0) one')),at' 4 (.Call (some 3) (.Fn 7) [.Value (.Copy 2)] []),
   at' 5 (.Return (some (.Copy 3)))]
def down : Func :=
  ⟨⟨"main","down"⟩,true,false,false,false,[],[⟨0,.Value⟩],int,[named "n" false,temp 0 .Bool,temp 1 int,temp 2 int],
    [rel .Le (math (.Int "0")) (var 0)],[rel .Eq result (math (.Int "0"))],none,[var 0],[],some downCode,none,false,span⟩

def linked (bounds : List Clause) : Program :=
  {program with fns := program.fns.take 5 ++ [bump,twice bounds,down,main],entry := some 8}
def chain : Program := linked (among "99")
def loose : Program := linked []

@[cbv_eval] theorem parse2 : "2".toInt? = some 2 := Int.toInt?_repr 2
@[cbv_eval] theorem parse99 : "99".toInt? = some 99 := Int.toInt?_repr 99

theorem chainAccepted : Calls.accepts handed chain = true := by cbv
theorem looseAccepted : Calls.accepts handed loose = true := by cbv

theorem bits {p : Program} {ρ : Valuation} {q : Bool} : (Term.node .Bool (.bool q) .nil).val p ρ = .bool q := rfl

/-- Obligations over I32 and Bool of any program as statements about integers. -/
macro "linear" : tactic => `(tactic|
  (intro ρ fit hyps
   simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,fitInt,fitBool,Var.name] at fit
   simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Term.holdsAnd,Term.holdsOr,Term.holdsLe,Term.holdsEq,
     Term.holdsLt,Term.holdsNot,Term.valVar,Term.valInt,Term.valBin,Term.valTest,numeric,bits,Image.numInt] at hyps ⊢
   repeat (first
     | (obtain ⟨_,eq⟩ := fit; simp only [eq,Image.numInt,intIs,boolIs,judgedIs] at hyps ⊢; clear eq)
     | (obtain ⟨⟨_,eq⟩,fit⟩ := fit; simp only [eq,Image.numInt,intIs,boolIs,judgedIs] at hyps ⊢; clear eq)
     | (obtain ⟨_,fit⟩ := fit))
   try (first | omega | grind)))

theorem bumpWalk : (walk chain bump).isSome = true := by cbv
theorem twiceWalk : (walk chain (twice (among "99"))).isSome = true := by cbv
theorem downWalk : (walk chain down).isSome = true := by cbv
theorem mainWalk : (walk chain main).isSome = true := by cbv

theorem bumpValid : ∀ gs, walk chain bump = some gs → ∀ g ∈ gs, g.Valid chain := by
  intro gs made
  cbv at made
  cases made
  intro g inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals try subst inside
  all_goals linear

theorem twiceValid : ∀ gs, walk chain (twice (among "99")) = some gs → ∀ g ∈ gs, g.Valid chain := by
  intro gs made
  cbv at made
  cases made
  intro g inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals try subst inside
  all_goals linear

theorem downValid : ∀ gs, walk chain down = some gs → ∀ g ∈ gs, g.Valid chain := by
  intro gs made
  cbv at made
  cases made
  intro g inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals try subst inside
  all_goals linear

theorem mainValid : ∀ gs, walk chain main = some gs → ∀ g ∈ gs, g.Valid chain := by
  intro gs made
  cbv at made
  cases made
  simp

theorem sorted {p : Program} {f : Func} (some' : (walk p f).isSome = true)
    (valid : ∀ gs, walk p f = some gs → ∀ g ∈ gs, g.Valid p) : ∃ gs, goals p f = some gs ∧ ∀ o ∈ gs, o.Valid p := by
  obtain ⟨gs,made⟩ := Option.isSome_iff_exists.mp some'
  exact ⟨_,by rw [goals,made]; rfl,fun g inside => valid gs made g ((List.mergeSort_perm _ _).mem_iff.mp inside)⟩

theorem chainSettled : Settled chain := by
  intro i f found body
  match i,found with
  | 0,found | 1,found | 2,found | 3,found | 4,found => cases found; cases body
  | 5,found => cases found; exact sorted bumpWalk bumpValid
  | 6,found => cases found; exact sorted twiceWalk twiceValid
  | 7,found => cases found; exact sorted downWalk downValid
  | 8,found => cases found; exact sorted mainWalk mainValid
  | i+9,found => simp [chain,linked,program] at found

theorem chainProved : Proved chain := fun i f found body =>
  have ⟨gs,made,valid⟩ := chainSettled i f found body
  ⟨gs,made,fun o inside _ => valid o inside⟩

/-- `twice` calls a function before it, and `down` only itself. -/
theorem chainLayered : layered chain = true := by cbv

theorem oneAdmits {p : Program} {f : Func} {m : ParamMode} (n : Int) (fit : -2147483648 ≤ n ∧ n ≤ 2147483647)
    (params : f.params = [⟨0,m⟩]) (first : f.locals[0]? = some (named "n" false)) : Static.Admissible p f [number n .I32] := by
  refine ⟨by simp [params],?_,?_,?_⟩
  · intro i v d here decl
    match i,here with
    | 0,here =>
      cases here; rw [first] at decl; cases decl
      simp [fits,number,named,int,Data.inRange,Data.bits,Data.signed]; omega
    | i+1,here => simp at here
  · simp [Value.live,Value.every,filled,number]
  · simp [Value.owners,Kind.owns,number]

theorem notBool' : isBool chain .MathInt = false := by cbv

/-- For every number from 0 to 99, each run returns the sum, or it ran out of
    depth, steps or fuel. -/
theorem adding {bytes : List UInt8} (read : decode bytes = some chain) (n : Int) (hn : 0 ≤ n ∧ n ≤ 99) (b : Budget) (fuel : Nat) :
    (∃ out, Calls.entry bytes 6 [number n .I32] b fuel = .success out ∧ out.value = number (n+2) .I32) ∨
      ∃ i ticks, Calls.entry bytes 6 [number n .I32] b fuel = .rejected .limit i ticks := by
  have pre : Requires chain (twice (among "99")) [number n .I32] := by
    refine ⟨.flat (by rfl),?_⟩
    intro c inside
    simp only [twice,among,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl <;>
      simp [rel,var,math,mean,meanBinary,inputs,number,image,label,parse0,parse99,judgedYes,compared,intOp,isBool]
    all_goals omega
  have good := oneAdmits (p := chain) (f := twice (among "99")) n (by omega) rfl rfl
  rcases fromBytesStack (b := b) (n := fuel) read handedLend chainAccepted chainProved (fid := 6) rfl rfl good pre with ⟨out,done,post,more⟩ | stop
  · refine .inl ⟨out,done,?_⟩
    obtain ⟨f,c,s,r,begins,_,_,_,_,live,shape,_⟩ := more
    have index := begins.2.1
    cases (show some (twice (among "99")) = some f from index)
    have post := post (adds "2") (.head _)
    rw [finalsPlain (by decide)] at post
    have post : image out.value = .int (n+2) := by
      simpa [adds,rel,arith,var,math,result,mean,meanBinary,inputs,number,image,label,judgedYes,numeric,intOp,notBool',parse2] using post
    exact onlyNumber shape live post
  · exact .inr stop

/-- For every number that is not negative there are a depth and a number of
    steps from which each run of the recursive function returns zero. -/
theorem descending {bytes : List UInt8} (read : decode bytes = some chain) (n : Int) (hn : 0 ≤ n ∧ n ≤ 2147483647) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 7 downCode,[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.entry bytes 7 [number n .I32] b fuel = .success out ∧ out.value = number 0 .I32 := by
  have pre : Requires chain down [number n .I32] := by
    refine ⟨.flat (by rfl),?_⟩
    intro c inside
    simp only [down,List.mem_cons,List.not_mem_nil,or_false] at inside
    subst inside
    simp [rel,var,math,mean,meanBinary,inputs,number,image,label,parse0,judgedYes,compared,intOp,isBool]
    omega
  obtain ⟨depth,steps,all⟩ := totalBytesStack read handedLend chainAccepted chainSettled (layeredSound chainLayered) (fid := 7) rfl rfl rfl
    (oneAdmits (f := down) n (by omega) rfl rfl) pre
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,ok,post,f,c,s,r,begins,_,_,_,_,live,shape,_⟩ := all b deep long fuel enough
  refine ⟨out,ok,?_⟩
  have index := begins.2.1
  cases (show some down = some f from index)
  have post := post _ (.head _)
  rw [finalsPlain (by decide)] at post
  have post : image out.value = .int 0 := by
    simpa [rel,math,result,mean,meanBinary,number,image,label,judgedYes,numeric,intOp,notBool',parse0] using post
  exact onlyNumber shape live post

/-- Runs that end with a value. -/
theorem runsTwice : ∃ q, Calls.enter chain 6 [number 5 .I32] ⟨40,2⟩ 40 = .success q ∧ q.value = number 7 .I32 := ⟨_,by cbv,rfl⟩
theorem runsDown : ∃ q, Calls.enter chain 7 [number 3 .I32] ⟨40,4⟩ 60 = .success q ∧ q.value = number 0 .I32 := ⟨_,by cbv,rfl⟩

/-- Without its bounds `twice` has a false obligation, the precondition of its
    first call. -/
theorem looseFalse : ∃ gs, goals loose (twice []) = some gs ∧ ∃ g ∈ gs, g.cls = .precondition ∧ ¬g.Valid loose := by
  obtain ⟨gs,made⟩ := Option.isSome_iff_exists.mp (show (walk loose (twice [])).isSome = true by cbv)
  refine ⟨_,by rw [goals,made]; rfl,?_⟩
  cbv at made
  cases made
  refine ⟨_,(List.mergeSort_perm _ _).mem_iff.mpr (.head _),rfl,fun all => ?_⟩
  have := all (fun _ => .int (-1))
  simp [Term.holds,Term.sem,fitInt,Var.name,numeric,compared] at this

/-- A run of it at the largest number is the fault in `bump`. -/
theorem looseFaults : Calls.enter loose 6 [full] ⟨40,2⟩ 40 = .rejected .overflow 0 2 := by cbv

/-! Two functions that call each other before they do anything else. They have
    no obligations, and the run below uses up its depth. So the check of the
    levels is needed. -/

def passes (name : String) (other : Nat) : Func :=
  ⟨⟨"main",name⟩,true,false,false,false,[],[⟨0,.Value⟩],int,[named "n" false,temp 0 int],[],[],none,[],[],
    some [at' 0 (.Call (some 1) (.Fn other) [.Value (.Copy 0)] []),at' 1 (.Return (some (.Copy 1)))],none,false,span⟩
def ring : Program := {program with fns := program.fns.take 5 ++ [passes "ping" 6,passes "pong" 5,main],entry := some 7}

theorem ringAccepted : Calls.accepts handed ring = true := by cbv
theorem ringRefused : layered ring = false := by cbv
theorem ringSettled : Settled ring := by
  intro i f found body
  match i,found with
  | 0,found | 1,found | 2,found | 3,found | 4,found => cases found; cases body
  | 5,found | 6,found | 7,found =>
    cases found
    refine sorted (by cbv) fun gs made => ?_
    cbv at made
    cases made
    simp
  | i+8,found => simp [ring,program] at found
theorem ringStops : Calls.enter ring 5 [number 1 .I32] ⟨20,1000⟩ 2000 = .rejected .limit 0 21 := by cbv

/-! Shared loans. `both` lends its pair two times to `peek`, which adds one to
    the first field. -/

def pairTy : Ty := .Struct 0
def first : Spec := math (.Lift (⟨.Field ⟨.Local 0,pairTy,span⟩ 0,int,span⟩))
def amongFirst : List Clause := [rel .Le (math (.Int "0")) first,rel .Le first (math (.Int "100"))]
def namedPair : LocalDecl := ⟨.Source "q" 0,pairTy,false,false,span⟩

def peek : Func :=
  ⟨⟨"main","peek"⟩,true,false,false,false,[],[⟨0,.Ref⟩],int,[namedPair,temp 0 int,temp 1 int],
    amongFirst,[rel .Eq result (arith .Add first (math (.Int "1")))],none,[],[],
    some [at' 0 (.Let 1 (.Load ⟨0,[.Field 0]⟩)),at' 1 (.Let 2 (.Binary .Add (.Copy 1) one')),at' 2 (.Return (some (.Copy 2)))],none,false,span⟩
def both : Func :=
  ⟨⟨"main","both"⟩,true,false,false,false,[],[⟨0,.Value⟩],int,[namedPair,temp 0 int,temp 1 int,temp 2 int],
    amongFirst,[rel .Eq result (arith .Add (arith .Add first first) (math (.Int "2")))],none,[],[],
    some [at' 0 (.Call (some 1) (.Fn 5) [.Shared ⟨0,[]⟩] []),at' 1 (.Call (some 2) (.Fn 5) [.Shared ⟨0,[]⟩] []),
      at' 2 (.Let 3 (.Binary .Add (.Copy 1) (.Copy 2))),at' 3 (.Return (some (.Copy 3)))],none,false,span⟩
def lent : Program := {program with fns := program.fns.take 5 ++ [peek,both,main],entry := some 7}

theorem lentAccepted : Calls.accepts handed lent = true := by cbv
theorem lentRefused : Calls.accepts Calls.values lent = false := by cbv
theorem lentLayered : layered lent = true := by cbv

theorem lentSettled : Settled lent := by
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
    all_goals linear
    -- The value that `peek` reads is the field of its pair.
    all_goals
      rename_i hyps
      obtain ⟨a,b,c,eq,d⟩ := hyps
      have num := congrArg Image.num eq
      simp only [Image.numInt] at num
      omega
  | i+8,found => simp [lent,program] at found

def pairOf (n : Int) (q : Bool) : Value := .node (.record 0) [number n .I32,bit q]

/-- For every pair there are a depth and a number of steps from which each run
    returns twice the first field and two more. -/
theorem lending {bytes : List UInt8} (read : decode bytes = some lent) (n : Int) (q : Bool) (hn : 0 ≤ n ∧ n ≤ 100) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 6 (both.body.getD []),[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.entry bytes 6 [pairOf n q] b fuel = .success out ∧ out.value = number (2*n+2) .I32 := by
  have pre : Requires lent both [pairOf n q] := by
    refine ⟨.flat (by rfl),?_⟩
    intro c inside
    simp only [both,amongFirst,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl <;>
      simp [rel,first,pairOf,bit,math,mean,meanBinary,inputs,number,image,label,parse0,parse100,judgedYes,compared,intOp,isBool]
    all_goals omega
  have good : Static.Admissible lent both [pairOf n q] := by
    refine ⟨rfl,?_,?_,?_⟩
    · intro i v d here decl
      match i,here with
      | 0,here =>
        cases here; cases decl
        cases q <;> simp [fits,namedPair,pairTy,pairOf,bit,number,int,lent,program,types,Data.inRange,Data.bits,Data.signed] <;> omega
      | i+1,here => simp at here
    · simp [Value.live,Value.every,filled,pairOf,bit,number]
    · simp [Value.owners,Kind.owns,pairOf,bit,number]
  obtain ⟨depth,steps,all⟩ := totalBytesStack read handedLend lentAccepted lentSettled (layeredSound lentLayered) (fid := 6) rfl rfl rfl good pre
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,ok,post,f,c,s,r,begins,_,_,_,_,live,shape,_⟩ := all b deep long fuel enough
  refine ⟨out,ok,?_⟩
  have index := begins.2.1
  cases (show some both = some f from index)
  have post := post _ (.head _)
  rw [finalsPlain (by decide)] at post
  have post : image out.value = .int (2*n+2) := by
    have := post
    simp [rel,arith,first,pairOf,bit,math,result,mean,meanBinary,inputs,number,image,label,judgedYes,numeric,intOp,notBool',parse2] at this
    rw [this]; congr 1; omega
  exact onlyNumber shape live post

theorem runsBoth : ∃ q, Calls.enter lent 6 [pairOf 5 true] ⟨40,2⟩ 40 = .success q ∧ q.value = number 12 .I32 := ⟨_,by cbv,rfl⟩

/-! Exclusive loans. `lifts` lends its variable two times to `raise`, which
    adds one to it. -/

def raise : Func :=
  ⟨⟨"main","raise"⟩,true,false,false,false,[],[⟨0,.RefMut⟩],.Unit,[named "n" false,temp 0 int],
    among "1000",[rel .Eq (var 0) (arith .Add (math (.Old (var 0))) (math (.Int "1")))],none,[],[],
    some [at' 0 (.Let 1 (.Binary .Add (.Copy 0) one')),at' 1 (.Assign ⟨0,[]⟩ (.Copy 1)),at' 2 (.Return none)],none,false,span⟩
def lifts : Func :=
  ⟨⟨"main","lifts"⟩,true,false,false,false,[],[⟨0,.Value⟩],int,[named "n" false,⟨.Source "x" 0,int,false,true,span⟩],among "100",[adds "2"],none,[],[],
    some [at' 0 (.Assign ⟨1,[]⟩ (.Copy 0)),at' 1 (.Call none (.Fn 5) [.Mut ⟨1,[]⟩] []),at' 2 (.Call none (.Fn 5) [.Mut ⟨1,[]⟩] []),
      at' 3 (.Return (some (.Copy 1)))],none,false,span⟩
def grown : Program := {program with fns := program.fns.take 5 ++ [raise,lifts,main],entry := some 7}

@[cbv_eval] theorem parse1000 : "1000".toInt? = some 1000 := Int.toInt?_repr 1000

theorem grownAccepted : Calls.accepts handed grown = true := by cbv
theorem grownRefused : Calls.accepts Calls.values grown = false := by cbv
theorem grownLayered : layered grown = true := by cbv

theorem grownSettled : Settled grown := by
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
    all_goals linear
  | i+8,found => simp [grown,program] at found

/-- For every small number there are a depth and a number of steps from which
    each run of the caller returns the number that the two loans left. -/
theorem lifting {bytes : List UInt8} (read : decode bytes = some grown) (n : Int) (hn : 0 ≤ n ∧ n ≤ 100) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 6 (lifts.body.getD []),[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.entry bytes 6 [number n .I32] b fuel = .success out ∧ out.value = number (n+2) .I32 := by
  have pre : Requires grown lifts [number n .I32] := by
    refine ⟨.flat (by rfl),?_⟩
    intro c inside
    simp only [lifts,among,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl <;>
      simp [rel,var,math,mean,meanBinary,inputs,number,image,label,parse0,parse100,judgedYes,compared,intOp,isBool]
    all_goals omega
  obtain ⟨depth,steps,all⟩ := totalBytesStack read handedLend grownAccepted grownSettled (layeredSound grownLayered) (fid := 6) rfl rfl rfl
    (oneAdmits (f := lifts) n (by omega) rfl rfl) pre
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,ok,post,f,c,s,r,begins,_,_,_,_,live,shape,_⟩ := all b deep long fuel enough
  refine ⟨out,ok,?_⟩
  have index := begins.2.1
  cases (show some lifts = some f from index)
  have post := post _ (.head _)
  rw [finalsPlain (by decide)] at post
  have post : image out.value = .int (n+2) := by
    simpa [adds,rel,arith,var,math,result,mean,meanBinary,inputs,number,image,label,judgedYes,numeric,intOp,notBool',parse2] using post
  exact onlyNumber shape live post

/-- Called from outside, `raise` leaves the next number in its parameter. -/
theorem raising {bytes : List UInt8} (read : decode bytes = some grown) (n : Int) (hn : 0 ≤ n ∧ n ≤ 1000) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 5 (raise.body.getD []),[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.entry bytes 5 [number n .I32] b fuel = .success out ∧ (image (slot out.memory.live.store 0)).num = n+1 := by
  have pre : Requires grown raise [number n .I32] := by
    refine ⟨.flat (by rfl),?_⟩
    intro c inside
    simp only [raise,among,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl <;>
      simp [rel,var,math,mean,meanBinary,inputs,number,image,label,parse0,parse1000,judgedYes,compared,intOp,isBool]
    all_goals omega
  obtain ⟨depth,steps,all⟩ := totalBytesStack read handedLend grownAccepted grownSettled (layeredSound grownLayered) (fid := 5) rfl rfl rfl
    (oneAdmits (f := raise) n (by omega) rfl rfl) pre
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,ok,post,_⟩ := all b deep long fuel enough
  refine ⟨out,ok,?_⟩
  have post := post _ (.head _)
  have now : finals raise (inputs [number n .I32]) out.memory.live.store 0 = image (slot out.memory.live.store 0) := rfl
  have int' : isBool grown .MathInt = false := by cbv
  have post : finals raise (inputs [number n .I32]) out.memory.live.store 0 = .int (n+1) := by
    simpa [rel,arith,var,math,mean,meanBinary,inputs,number,image,label,judgedYes,numeric,intOp,int',parse1] using post
  rw [← now,post]; rfl

theorem runsLifts : ∃ q, Calls.enter grown 6 [number 5 .I32] ⟨40,2⟩ 40 = .success q ∧ q.value = number 7 .I32 := ⟨_,by cbv,rfl⟩
theorem runsRaise : ∃ q, Calls.enter grown 5 [number 5 .I32] ⟨40,2⟩ 40 = .success q ∧ slot q.memory.live.store 0 = number 6 .I32 :=
  ⟨_,by cbv,rfl⟩

#print axioms grownSettled
#print axioms lifting
#print axioms raising
#print axioms runsRaise
#print axioms lentSettled
#print axioms lending
#print axioms runsBoth
#print axioms chainSettled
#print axioms ringSettled
#print axioms adding
#print axioms descending
#print axioms runsDown
#print axioms looseFalse
#print axioms looseFaults
end Makoto.S1.Raw.Full.Goal.Example
