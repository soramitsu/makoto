import DataGoalSound

/-! Functions of one package. The nested loops of the first multiply two
    numbers by counting. All its obligations are valid. The second has a false
    obligation and faults. Three functions on aggregates follow in
    `DataGoalCases.lean`. `data_goal.rs` builds the same package. -/
namespace Makoto.S1.Raw.Full.Goal.Example
open Schema
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

def span : Span := ⟨4294967295,0,0⟩
def int : Ty := .Int .I32
def named (n : String) (changes : Bool) : LocalDecl := ⟨.Source n 0,int,false,changes,span⟩
def temp (n : Nat) (t : Ty) : LocalDecl := ⟨.Temp n,t,false,false,span⟩
def at' (n : Nat) (k : StmtKind) : Stmt := ⟨k,n,span⟩
def zero' : Operand := .Const (.Int "0" .I32)
def one' : Operand := .Const (.Int "1" .I32)

def math (k : SpecKind) : Spec := ⟨k,.MathInt,span⟩
def var (l : Nat) : Spec := math (.Lift ⟨.Local l,int,span⟩)
def result : Spec := math (.Lift ⟨.Result,int,span⟩)
def rel (op : SpecBinOp) (a b : Spec) : Clause := ⟨⟨.Binary op a b,.Bool,span⟩,.Inline,span⟩
def arith (op : SpecBinOp) (a b : Spec) : Spec := math (.Binary op a b)

/-! Locals: `n` 0, `m` 1, `i` 2, `s` 3, `j` 4, then temporaries. -/

def inner : List Stmt :=
  [at' 7 (.Let 7 (.Binary .Add (.Copy 3) one')),at' 8 (.Assign ⟨3,[]⟩ (.Copy 7)),
   at' 9 (.Let 8 (.Binary .Add (.Copy 4) one')),at' 10 (.Assign ⟨4,[]⟩ (.Copy 8))]
def outer : List Stmt :=
  [at' 4 (.Assign ⟨4,[]⟩ zero'),
   at' 5 (.While [at' 6 (.Let 6 (.Binary .Lt (.Copy 4) (.Copy 1)))] (.Copy 6)
    [rel .Le (math (.Int "0")) (var 4),rel .Le (var 4) (var 1),
     rel .Eq (var 3) (arith .Add (arith .Mul (var 2) (var 1)) (var 4))]
    [arith .Sub (var 1) (var 4)] inner false),
   at' 11 (.Let 9 (.Binary .Add (.Copy 2) one')),at' 12 (.Assign ⟨2,[]⟩ (.Copy 9))]
def code : Block :=
  [at' 0 (.Assign ⟨2,[]⟩ zero'),at' 1 (.Assign ⟨3,[]⟩ zero'),
   at' 2 (.While [at' 3 (.Let 5 (.Binary .Lt (.Copy 2) (.Copy 0)))] (.Copy 5)
    [rel .Le (math (.Int "0")) (var 2),rel .Le (var 2) (var 0),rel .Eq (var 3) (arith .Mul (var 2) (var 1))]
    [arith .Sub (var 0) (var 2)] outer false),
   at' 13 (.Return (some (.Copy 3)))]

def product : Func :=
  ⟨⟨"main","product"⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.Value⟩],int,
    [named "n" false,named "m" false,named "i" true,named "s" true,named "j" true,temp 0 .Bool,temp 1 .Bool,
     temp 2 int,temp 3 int,temp 4 int],
    [rel .Le (math (.Int "0")) (var 0),rel .Le (var 0) (math (.Int "100")),
     rel .Le (math (.Int "0")) (var 1),rel .Le (var 1) (math (.Int "100"))],
    [rel .Eq result (arith .Mul (var 0) (var 1))],none,[],[],some code,none,false,span⟩

def nextCode : Block := [at' 0 (.Let 1 (.Binary .Add (.Copy 0) one')),at' 1 (.Return (some (.Copy 1)))]
def next : Func :=
  ⟨⟨"main","next"⟩,true,false,false,false,[],[⟨0,.Value⟩],int,[named "n" false,temp 0 int],
    [],[rel .Eq result (arith .Add (var 0) (math (.Int "1")))],none,[],[],some nextCode,none,false,span⟩

/-! Aggregates. `fill` writes one number to each element of an array. `area`
    takes the payload of one variant. `pick` reads at an unchecked index. -/

def four : Ty := .Array int 4
def size : Ty := .Int .Usize
def lit (n : String) : Operand := .Const (.Int n .Usize)
def plain (k : SpecKind) (t : Ty) : Spec := ⟨k,t,span⟩
def index' : Spec := math (.Lift (plain (.Local 2) size))

/-- `∀ k in 0..n, a[k] == v` -/
def filled' (id : Nat) (a : SpecKind) (n : Spec) : Clause :=
  ⟨plain (.Forall [⟨id,"k",.MathInt,some (math (.Int "0"),n)⟩]
    (plain (.Binary .Eq (plain (.SeqIndex (plain (.View (plain a four)) (.Seq int)) (math (.Bound id))) int) (plain (.Local 0) int)) .Bool)) .Bool,
    .Inline,span⟩

def put : List Stmt :=
  [at' 5 (.BoundsCheck 4 (.Copy 2) ⟨1,[]⟩),at' 6 (.Assign ⟨1,[.Index 4]⟩ (.Copy 0)),
   at' 7 (.Let 5 (.Binary .Add (.Copy 2) (lit "1"))),at' 8 (.Assign ⟨2,[]⟩ (.Copy 5))]
def fillCode : Block :=
  [at' 0 (.Let 6 (.Repeat zero' 4)),at' 1 (.Assign ⟨1,[]⟩ (.Copy 6)),at' 2 (.Assign ⟨2,[]⟩ (lit "0")),
   at' 3 (.While [at' 4 (.Let 3 (.Binary .Lt (.Copy 2) (lit "4")))] (.Copy 3)
    [rel .Le index' (math (.Int "4")),filled' 1 (.Local 1) index'] [arith .Sub (math (.Int "4")) index'] put false),
   at' 9 (.Return (some (.Copy 1)))]
def fill : Func :=
  ⟨⟨"main","fill"⟩,true,false,false,false,[],[⟨0,.Value⟩],four,
    [named "v" false,⟨.Source "a" 0,four,false,true,span⟩,⟨.Source "i" 0,size,false,true,span⟩,temp 0 .Bool,temp 1 size,temp 2 size,
     temp 3 four],
    [],[filled' 0 .Result (math (.Int "4"))],none,[],[],some fillCode,none,false,span⟩

def maybe : Ty := .Option int
def figure : Ty := .Enum 3
def areaCode : Block :=
  [at' 0 (.Switch (.Copy 0)
    [⟨.Bind 1 [some 1],[at' 1 (.Let 3 (.Some (.Copy 1))),at' 2 (.Assign ⟨2,[]⟩ (.Copy 3))]⟩,
     ⟨.Wildcard,[at' 3 (.Let 4 .None),at' 4 (.Assign ⟨2,[]⟩ (.Copy 4))]⟩]),
   at' 5 (.Return (some (.Copy 2)))]
def area : Func :=
  ⟨⟨"main","area"⟩,true,false,false,false,[],[⟨0,.Value⟩],maybe,
    [⟨.Source "s" 0,figure,false,false,span⟩,named "w" false,⟨.Source "x" 0,maybe,false,true,span⟩,temp 0 maybe,temp 1 maybe],[],
    [⟨plain (.Forall [⟨0,"k",int,none⟩] (plain (.Binary .Implies
       (plain (.Binary .Eq (plain (.Local 0) figure) (plain (.Variant 3 1 [plain (.Bound 0) int]) figure)) .Bool)
       (plain (.Binary .Eq (plain .Result maybe) (plain (.Some (plain (.Bound 0) int)) maybe)) .Bool)) .Bool)) .Bool,.Inline,span⟩,
     ⟨plain (.Binary .Implies (plain (.Binary .Ne (math (.Tag (plain (.Local 0) figure))) (math (.Int "1"))) .Bool)
       (plain (.Binary .Eq (plain .Result maybe) (plain .None maybe)) .Bool)) .Bool,.Inline,span⟩],
    none,[],[],some areaCode,none,false,span⟩

def pickCode : Block :=
  [at' 0 (.BoundsCheck 2 (.Copy 1) ⟨0,[]⟩),at' 1 (.Let 3 (.Load ⟨0,[.Index 2]⟩)),at' 2 (.Return (some (.Copy 3)))]
def pick : Func :=
  ⟨⟨"main","pick"⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.Value⟩],int,
    [⟨.Source "a" 0,four,false,false,span⟩,⟨.Source "i" 0,size,false,false,span⟩,temp 0 size,temp 1 int],[],[],none,[],[],
    some pickCode,none,false,span⟩

def types : List TypeDef :=
  let byte := Ty.Int .U8
  [.Struct ⟨⟨"main","Pair"⟩,[⟨"a",int⟩,⟨"b",.Bool⟩],true,false,none,span⟩,
   .Struct ⟨⟨"main","Nest"⟩,[⟨"p",.Struct 0⟩,⟨"xs",.Array byte 3⟩,⟨"o",maybe⟩],true,false,none,span⟩,
   .Enum ⟨⟨"main","Color"⟩,["Red","Green","Blue"],[],none,span⟩,
   .Enum ⟨⟨"main","Shape"⟩,["Dot","Line","Rect","Tagged"],[[],[int],[int,byte],[.Struct 0,.Option byte]],none,span⟩,
   .Struct ⟨⟨"main","Own"⟩,[⟨"v",.Box int⟩,⟨"n",int⟩],false,false,none,span⟩,
   .Struct ⟨⟨"main","Cell"⟩,[⟨"v",.Box int⟩],false,true,none,span⟩]

def print (name : String) (xs : List Param) (ls : List LocalDecl) (i : Intrinsic) : Func :=
  ⟨⟨"@builtin",name⟩,true,false,false,false,[],xs,.Unit,ls,[],[],none,[],[.Io],none,some i,false,span⟩
def shown (name : String) (t : Ty) (i : Intrinsic) : Func := print name [⟨0,.Value⟩] [⟨.Source "x" 0,t,false,false,span⟩] i
def main : Func :=
  ⟨⟨"main","main"⟩,true,false,false,false,[],[],.Unit,[],[],[],none,[],[],some [at' 0 (.Return none)],none,false,span⟩

def program : Program := ⟨"goals",["src/main.mkt"],types,[],[],[],
  [shown "print_int" (.Int .I64) .PrintInt,shown "print_uint" (.Int .U64) .PrintUint,shown "print_bool" .Bool .PrintBool,
   print "print_str" [] [] .PrintStr,print "println" [] [] .Println,product,next,fill,area,pick,main],[],some 10⟩

/-! Reading of the literals, for evaluation. -/

@[cbv_eval] theorem parse0 : "0".toInt? = some 0 := Int.toInt?_repr 0
@[cbv_eval] theorem parse1 : "1".toInt? = some 1 := Int.toInt?_repr 1
@[cbv_eval] theorem parse4 : "4".toInt? = some 4 := Int.toInt?_repr 4
@[cbv_eval] theorem parse100 : "100".toInt? = some 100 := Int.toInt?_repr 100

theorem accepted : Static.accepts program = true := by cbv

/-! Obligations over I32 and Bool as statements about integers. -/

theorem fitInt {p : Program} {t : IntTy} {d : Image} : Fit p false (.Int t) d ↔ ∃ n, d = .int n := by
  constructor
  · rintro (_|_); exact ⟨_,rfl⟩
  · rintro ⟨n,rfl⟩; exact .int (by simp)

theorem fitBool {p : Program} {d : Image} : Fit p false .Bool d ↔ ∃ q, d = .bool q := by
  constructor
  · rintro (_|_); exact ⟨_,rfl⟩
  · rintro ⟨q,rfl⟩; exact .bool

theorem intIs {a b : Int} : Image.int a = Image.int b ↔ a = b := by simp [Image.int]
theorem boolIs {a b : Bool} : Image.bool a = Image.bool b ↔ a = b := by simp [Image.bool]
theorem judgedIs {q : Bool} {P : Prop} : Image.bool q = judged P ↔ (q = true ↔ P) := by
  cases q <;> simp [judged,Image.bool]
theorem truth {ρ : Valuation} : (Term.yes).val program ρ = .bool true ∧ (Term.no).val program ρ = .bool false := ⟨rfl,rfl⟩

macro "arithmetic" : tactic => `(tactic|
  (intro ρ fit hyps
   simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,fitInt,fitBool,Var.name] at fit
   simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Term.holdsAnd,Term.holdsLe,Term.holdsEq,
     Term.holdsLt,Term.holdsNot,Term.valVar,Term.valInt,Term.valBin,Term.valTest,numeric,truth.1,truth.2,Image.numInt] at hyps ⊢
   repeat (first
     | (obtain ⟨_,eq⟩ := fit; simp only [eq,Image.numInt,intIs,boolIs,judgedIs] at hyps ⊢; clear eq)
     | (obtain ⟨⟨_,eq⟩,fit⟩ := fit; simp only [eq,Image.numInt,intIs,boolIs,judgedIs] at hyps ⊢; clear eq)
     | (obtain ⟨_,fit⟩ := fit))))

theorem small {i m : Int} (a : 0 ≤ i) (b : i ≤ 100) (c : 0 ≤ m) (d : m ≤ 100) : 0 ≤ i*m ∧ i*m ≤ 10000 :=
  ⟨Int.mul_nonneg a c,Int.mul_le_mul b d c (by decide)⟩

/-! The product. -/

theorem productWalk : (walk program product).isSome = true := by cbv

/-- Every obligation holds, for all values of its variables. -/
theorem productValid : ∀ gs, walk program product = some gs → ∀ g ∈ gs, g.Valid program := by
  intro gs made
  cbv at made
  cases made
  intro g inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals try subst inside
  all_goals arithmetic
  all_goals try omega
  all_goals try grind
  all_goals
    rename_i n m _ _ i _ _ _ _ _ _ hyps
    have := small (i := i) (m := m) (by omega) (by omega) (by omega) (by omega)
    omega

def operands (n m : Int) : List Value := [number n .I32,number m .I32]

theorem productAdmits (n m : Int) (hn : 0 ≤ n ∧ n ≤ 100) (hm : 0 ≤ m ∧ m ≤ 100) :
    Static.Admissible program product (operands n m) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i v d here decl
    match i,here,decl with
    | 0,here,decl => cases here; cases decl; simp [fits,number,named,int,Data.inRange,Data.bits,Data.signed]; omega
    | 1,here,decl => cases here; cases decl; simp [fits,number,named,int,Data.inRange,Data.bits,Data.signed]; omega
    | i+2,here,_ => simp [operands] at here
  · simp [operands,Value.live,Value.every,filled,number]
  · simp [operands,Value.owners,Kind.owns,number]

theorem productRequires (n m : Int) (hn : 0 ≤ n ∧ n ≤ 100) (hm : 0 ≤ m ∧ m ≤ 100) :
    Requires program product (operands n m) := by
  refine ⟨.flat (by rfl),?_⟩
  intro c inside
  simp only [product,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl <;>
    simp [rel,var,math,mean,meanBinary,inputs,operands,number,image,label,parse0,parse100,judgedYes,compared,intOp,isBool]
  all_goals omega

theorem notBool : isBool program .MathInt = false := by cbv

theorem onlyNumber {p : Program} {t : IntTy} {v : Value} {k : Int} (shape : fits p false 64 (.Int t) v = true)
    (live : v.live = true) (eq : image v = .int k) : v = number k t := by
  cases Static.fitsHas shape with
  | gap => simp [Value.live,Value.every,filled,empty] at live
  | number =>
    simp only [image,label,Option.getD_some,Image.int,Image.node.injEq,Label.int.injEq,List.map_nil,and_true] at eq
    subst eq; rfl

/-- For every pair of numbers from 0 to 100 there is a number of steps from
    which each run returns their product. -/
theorem multiplies {bytes : List UInt8} (read : decode bytes = some program) (n m : Int)
    (hn : 0 ≤ n ∧ n ≤ 100) (hm : 0 ≤ m ∧ m ≤ 100) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine 5 code,[],0⟩ : Config Window) < fuel →
        ∃ out, entry bytes 5 (operands n m) b fuel = .success out ∧ out.value = number (n*m) .I32 := by
  obtain ⟨gs,made⟩ := Option.isSome_iff_exists.mp productWalk
  obtain ⟨steps,all⟩ := total read accepted (fid := 5) rfl rfl (by rw [goals,made]; rfl)
    (fun g inside => productValid gs made g ((List.mergeSort_perm _ _).mem_iff.mp inside)) rfl
    (productAdmits n m hn hm) (productRequires n m hn hm)
  refine ⟨steps,fun b depth enough fuel more => ?_⟩
  obtain ⟨out,done,post,f,c,s,begins,_,_,_,_,live,shape,_⟩ := all b depth enough fuel more
  refine ⟨out,done,?_⟩
  have index := begins.2.1
  cases (show some product = some f from index)
  have post := post _ (.head _)
  rw [finalsPlain (by decide)] at post
  have post : image out.value = .int (n*m) := by
    simpa [rel,arith,var,math,result,mean,meanBinary,inputs,operands,number,image,label,judgedYes,numeric,intOp,notBool] using post
  exact onlyNumber shape live post

/-! The sum. -/

def full : Value := number 2147483647 .I32

/-- One obligation of the second function is false. -/
theorem nextFalse : ∃ gs, goals program next = some gs ∧ ∃ g ∈ gs, g.cls = .overflow ∧ ¬g.Valid program := by
  have made : ∃ gs, walk program next = some gs := Option.isSome_iff_exists.mp (by cbv)
  obtain ⟨gs,made⟩ := made
  refine ⟨_,by rw [goals,made]; rfl,?_⟩
  cbv at made
  cases made
  refine ⟨_,(List.mergeSort_perm _ _).mem_iff.mpr (.head _),rfl,fun all => ?_⟩
  have := all (fun _ => .int 2147483647)
  simp [Term.holds,Term.sem,fitInt,Var.name,numeric,compared] at this

/-- A run at the largest number is that fault. -/
theorem nextFaults : enter program 6 [full] ⟨9,1⟩ 40 = .rejected .overflow 0 1 := by cbv

theorem nextUnsafe : ¬Clean (Promises program next [full]) (enter program 6 [full] ⟨9,1⟩ 40) := by
  rw [nextFaults]; simp [Clean]

#print axioms productValid
#print axioms multiplies
#print axioms nextFalse
#print axioms nextFaults
end Makoto.S1.Raw.Full.Goal.Example
