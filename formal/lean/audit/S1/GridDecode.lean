import GridDecodePlans

/-! Decode both countdown loops and a checked byte test. Every index
has its own addition, and each range is checked before the loan uses
its two resulting slots. The inner reset belongs to the outer body. -/
namespace Makoto.S1.Grid
open Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def readIndex (n dst site : Nat) : Schema.Stmt → Option Index
  | ⟨.Let x (.Binary .Add (.Copy i) (.Const (.Int v .Usize))),s,_⟩ => do
    let e := Index.mk (i == n+6) (← Owned.decimal false v)
    guard (x == dst && s == site && i == e.source n)
    return e
  | _ => none

theorem index_source {n dst site : Nat} {stmt : Schema.Stmt} {e : Index}
    (ok : readIndex n dst site stmt = some e) :
    ∃ v span, stmt = ⟨.Let dst (.Binary .Add (.Copy (e.source n)) (.Const (.Int v .Usize))),
      site,span⟩ ∧ Owned.decimal false v = some e.offset := by
  unfold readIndex at ok
  split at ok
  · rename_i _ _ v _ span
    obtain ⟨_,value,result⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,check,result⟩ := Option.bind_eq_some_iff.mp result
    cases Option.some.inj result
    simp only [guard,Bool.and_eq_true,beq_iff_eq] at check
    split at check
    · rename_i ids
      exact ⟨v,span,by rw [ids.1.1,ids.1.2,← ids.2],value⟩
    · contradiction
  · contradiction

private def readArg (n dst site : Nat) : Schema.Stmt → Schema.Stmt → Schema.Stmt → Option Arg
  | a,b,⟨.RangeCheck ⟨p,[]⟩ (.Copy l) (.Copy h) u v,c,_⟩ => do
    guard (c == site+2 && l == dst && h == dst+1 && u == dst+2 && v == dst+3)
    return ⟨p,← readIndex n dst site a,← readIndex n (dst+1) (site+1) b⟩
  | _,_,_ => none

-- The root count determines the allocator's x operand, while the base
-- identifies the two index operands. A deeper loop can shift just the latter.
def readSiteFrom (n base dst site : Nat) : List Schema.Stmt → Option Call
  | [a,b,c,d,e,f,g,h,i,⟨.Call none (.Fn 5)
        [.Mut ⟨p,[.Range l u]⟩,.Shared ⟨q,[.Range m v]⟩,
         .Mut ⟨r,[.Range k w]⟩,.Value (.Move z)] [],s,_⟩] => do
    let x ← readArg base (dst+2) (site+2) a b c
    let y ← readArg base (dst+6) (site+5) d e f
    let t ← readArg base (dst+10) (site+8) g h i
    guard (s == site+11 && z == dst+1 && p == x.root && q == y.root && r == t.root)
    guard (l == dst+4 && u == dst+5 && m == dst+8 && v == dst+9 && k == dst+12 && w == dst+13)
    let call : Call := ⟨x,y,t⟩
    guard (call.Bounded n)
    return call
  | _ => none

private def readSite (n dst site : Nat) := readSiteFrom n n dst site

def readArmFrom (n base dst site : Nat) : List Schema.Stmt → Option Call
  | [⟨.Call (some opt) (.Fn 8) [.Value (.Copy x)] [],a,_⟩,
     ⟨.Switch (.Move test) [⟨.Bind 1 [some z],body⟩,⟨.None,[]⟩],b,_⟩] => do
    guard (a == site && b == site+1 && x == n+1 && opt == dst && test == opt && z == dst+1)
    readSiteFrom n base dst site body
  | _ => none

private def readArm (n dst site : Nat) := readArmFrom n n dst site

private def readGuard (n : Nat) :
    List Schema.Stmt → Option (Nat × Index × Nat × Call × Call)
  | [add,⟨.BoundsCheck d (.Copy a) ⟨root,[]⟩,11,_⟩,
     ⟨.Let b (.Load ⟨r,[.Index i]⟩),12,_⟩,
     ⟨.Let f (.Binary .Lt (.Copy c) (.Const (.Int t .U8))),13,_⟩,
     ⟨.If (.Copy test) yes no,14,_⟩] => do
    let index ← readIndex n (n+9) 10 add
    guard (a == n+9 && d == n+10 && r == root && i == d && b == n+11)
    guard (c == b && f == n+12 && test == f)
    return (root,index,← Owned.decimal false t,← readArm n (n+13) 15 yes,← readArm n (n+27) 27 no)
  | _ => none

def readLoop (seed counter site : Nat) :
    List Schema.Stmt → Option (Nat × List Schema.Stmt)
  | [⟨.Let dst (.Use (.Copy src)),s,_⟩,
     ⟨.While [⟨.Let flag (.Binary .Gt (.Copy i) (.Const (.Int "0" .Usize))),a,_⟩]
      (.Copy test) invs measure
      (⟨.Let sub (.Binary .Sub (.Copy j) (.Const (.Int "1" .Usize))),b,_⟩ ::
       ⟨.Assign ⟨k,[]⟩ (.Copy v),c,_⟩ :: rest) false,w,_⟩] => do
    guard (s == site && w == site+1 && a == site+2 && b == site+3 && c == site+4)
    guard (src == seed && dst == counter && i == counter && flag == counter+1 && test == flag)
    guard (j == counter && sub == counter+2 && k == counter && v == sub)
    guard (Multi.rank counter measure)
    return (← Multi.upper counter invs,rest)
  | _ => none

def root : Schema.LocalDecl × Nat → Option Nat
  | (⟨.Source name 0,.Array (.Int .U8) m,false,false,_⟩,i) =>
    if name == "p" ++ toString i then some m else none
  | _ => none

def readPost (sizes : List Nat) (clause : Schema.Clause) : Option (Nat × Nat) := do
  let .Binary .Eq ⟨.SeqLen ⟨.View ⟨.Local i,_,_⟩,_,_⟩,_,_⟩ _ := clause.prop.kind | none
  return (i,← Multi.post i (← sizes[i]?) clause)

def armLocals (t shadow : Nat) : List Schema.LocalDecl → Bool
  | ⟨.Temp j,.Option (.Box (.Int .U8)),false,false,_⟩ ::
    ⟨.Source "z" z,.Box (.Int .U8),false,false,_⟩ :: rest =>
    j == t && z == shadow && rest.length == 12 && rest.zipIdx.all fun
      | (⟨.Temp k,.Int .Usize,false,false,_⟩,i) => k == t+1+i
      | _ => false
  | _ => false

private def localsOK : List Schema.LocalDecl → Bool
  | ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
    ⟨.Source "x" 0,.Int .U8,false,false,_⟩ ::
    ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ ::
    ⟨.Source "n" 0,.Int .Usize,false,true,_⟩ ::
    ⟨.Temp 0,.Bool,false,false,_⟩ :: ⟨.Temp 1,.Int .Usize,false,false,_⟩ ::
    ⟨.Source "k" 0,.Int .Usize,false,true,_⟩ ::
    ⟨.Temp 2,.Bool,false,false,_⟩ :: ⟨.Temp 3,.Int .Usize,false,false,_⟩ ::
    ⟨.Temp 4,.Int .Usize,false,false,_⟩ :: ⟨.Temp 5,.Int .Usize,false,false,_⟩ ::
    ⟨.Temp 6,.Int .U8,false,false,_⟩ :: ⟨.Temp 7,.Bool,false,false,_⟩ :: rest =>
    armLocals 8 0 (rest.take 14) && armLocals 21 1 (rest.drop 14)
  | _ => false

private def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] && fill.decreases.isEmpty)
  let n := fill.params.length - 3
  let [⟨i,.Value⟩,⟨x,.Value⟩,⟨j,.Value⟩] := fill.params.drop n | none
  guard (i == n && x == n+1 && j == n+2)
  guard ((fill.params.take n).zipIdx.all fun
    | (⟨a,.RefMut⟩,b) => a == b
    | _ => false)
  guard (localsOK (fill.locals.drop n))
  let sizes ← (fill.locals.take n).zipIdx.mapM root
  let [a,b] := fill.requires | none
  let l ← Multi.upper i [a]
  let m ← Multi.upper j [b]
  let posts ← fill.ensures.mapM (readPost sizes)
  let some [init,loop,⟨.Return none,39,_⟩] := fill.body | none
  let (v,outer) ← readLoop i (n+3) 0 [init,loop]
  let (w,inner) ← readLoop j (n+6) 5 outer
  let (r,index,t,yes,no) ← readGuard n inner
  return ⟨sizes,l,m,v,w,r,index,t,yes,no,posts⟩

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Chain.signature (← p.fns[5]?) && Bridge.unitEntry (← p.fns[7]?))
  guard (Cross.allocator (← p.fns[8]?))
  caller (← p.fns[6]?)

private def Checked (p : Schema.Program) (q : Shape) :=
  q.Bounded ∧ p.fns.length = 9 ∧ Connected p q ∧
    Chain.putBody ((p.fns[5]?).bind (·.body)) = true

private instance (p : Schema.Program) (q : Shape) : Decidable (Checked p q) := by
  unfold Checked Connected
  infer_instance

def interpret (p : Schema.Program) : Option Shape := do
  let q ← inspect p
  if Checked p q then some q else none

def decode (j : NativeProof.CoreJson.J) : Option Shape :=
  (Schema.decode j).bind interpret

variable {p : Schema.Program} {q : Shape} {raw : CoreBytes.Bytes}

private theorem checked (h : interpret p = some q) : Checked p q := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
  split at ok
  · rename_i valid
    cases ok
    exact valid
  · contradiction

theorem bounded (h : interpret p = some q) : q.Bounded := (checked h).1

theorem put_body (h : interpret p = some q) :
    Chain.putBody ((p.fns[5]?).bind (·.body)) = true := (checked h).2.2.2

theorem projected (h : CoreBytes.Projected raw decode q) :
    ∃ p, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧ p.fns.length = 9 := by
  obtain ⟨depth,j,bytes,ok⟩ := h
  obtain ⟨p,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨p,⟨depth,j,bytes,seen⟩,done,(checked done).2.1⟩

theorem connected (h : CoreBytes.Projected raw decode q) :
    ∃ p, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧ Connected p q := by
  obtain ⟨p,seen,ok,_⟩ := projected h
  exact ⟨p,seen,ok,(checked ok).2.2.1⟩

namespace Controls

private def sp : Schema.Span := ⟨0,0,1⟩

-- Five array roots. The countdowns are at 8 and 11, unlike the
-- initial parameters at 5 and 7.
private def add (dst site src : Nat) (x : String) : Schema.Stmt :=
  ⟨.Let dst (.Binary .Add (.Copy src) (.Const (.Int x .Usize))),site,sp⟩

private def pair (dst site root : Nat) : Schema.Stmt :=
  ⟨.RangeCheck ⟨root,[]⟩ (.Copy dst) (.Copy (dst+1)) (dst+2) (dst+3),site,sp⟩

private def attempt (i j k : Nat) (off : String) :=
  readArg 5 20 17 (add 20 17 i off) (add 21 18 j "3") (pair k 19 4)

theorem endpoints :
    attempt 8 11 20 "0" = some ⟨4,⟨false,0⟩,⟨true,3⟩⟩ ∧
    attempt 11 8 20 "1" = some ⟨4,⟨true,1⟩,⟨false,3⟩⟩ ∧
    attempt 8 11 20 "00" = none ∧ attempt 5 11 20 "0" = none ∧
    attempt 8 7 20 "0" = none ∧ attempt 8 11 21 "0" = none := by decide +kernel

private def span (dst site root i j : Nat) (lo hi : String) : List Schema.Stmt :=
  [add dst site i lo,add (dst+1) (site+1) j hi,pair dst (site+2) root]

private def g : Call :=
  ⟨⟨4,⟨false,0⟩,⟨true,3⟩⟩,⟨3,⟨true,1⟩,⟨true,2⟩⟩,⟨1,⟨true,2⟩,⟨false,4⟩⟩⟩

private def body (dst site r hi : Nat) (box : Schema.Operand) : List Schema.Stmt :=
  span (dst+2) (site+2) r 8 11 "0" "3" ++ span (dst+6) (site+5) 3 11 11 "1" "2" ++
    span (dst+10) (site+8) 1 11 8 "2" "4" ++
    [⟨.Call none (.Fn 5) [.Mut ⟨r,[.Range (dst+4) (dst+5)]⟩,
      .Shared ⟨3,[.Range (dst+8) hi]⟩,.Mut ⟨1,[.Range (dst+12) (dst+13)]⟩,
      .Value box] [],site+11,sp⟩]

theorem ownership :
    readSite 5 18 15 (body 18 15 4 27 (.Move 19)) = some g ∧
    readSite 5 18 15 (body 18 15 3 27 (.Move 19)) = none ∧
    readSite 5 18 15 (body 18 15 1 27 (.Move 19)) = none ∧
    readSite 5 18 15 (body 18 15 5 27 (.Move 19)) = none ∧
    readSite 5 18 15 (body 18 15 4 25 (.Move 19)) = none ∧
    readSite 5 18 15 (body 18 15 4 27 (.Copy 19)) = none ∧
    readSite 5 32 27 (body 32 27 4 41 (.Move 19)) = none := by decide +kernel

private def arm (dst site : Nat) : List Schema.Stmt :=
  [⟨.Call (some dst) (.Fn 8) [.Value (.Copy 6)] [],site,sp⟩,
   ⟨.Switch (.Move dst)
     [⟨.Bind 1 [some (dst+1)],body dst site 4 (dst+9) (.Move (dst+1))⟩,⟨.None,[]⟩],site+1,sp⟩]

private def trial (base r idx x flag dst site : Nat) :=
  readGuard 5
    [add 14 10 base "1",⟨.BoundsCheck 15 (.Copy 14) ⟨2,[]⟩,11,sp⟩,
     ⟨.Let 16 (.Load ⟨r,[.Index idx]⟩),12,sp⟩,
     ⟨.Let 17 (.Binary .Lt (.Copy x) (.Const (.Int "128" .U8))),13,sp⟩,
     ⟨.If (.Copy flag) (arm 18 15) (arm dst site),14,sp⟩]

theorem guard_paths :
    trial 8 2 15 16 17 32 27 = some (2,⟨false,1⟩,128,g,g) ∧
    trial 11 2 15 16 17 32 27 = some (2,⟨true,1⟩,128,g,g) ∧
    trial 7 2 15 16 17 32 27 = none ∧ trial 8 1 15 16 17 32 27 = none ∧
    trial 8 2 14 16 17 32 27 = none ∧ trial 8 2 15 6 17 32 27 = none ∧
    trial 8 2 15 16 12 32 27 = none ∧ trial 8 2 15 16 17 18 27 = none ∧
    trial 8 2 15 16 17 32 15 = none := by decide +kernel

private def lift (i : Nat) : Schema.Spec :=
  ⟨.Lift ⟨.Local i,.Int .Usize,sp⟩,.MathInt,sp⟩

private def inner (seed test inv rank sub write : Nat) :=
  (readLoop 7 11 5
    [⟨.Let 11 (.Use (.Copy seed)),5,sp⟩,
     ⟨.While [⟨.Let 12 (.Binary .Gt (.Copy test) (.Const (.Int "0" .Usize))),7,sp⟩]
      (.Copy 12) [⟨⟨.Binary .Le (lift inv) ⟨.Int "3",.MathInt,sp⟩,.Bool,sp⟩,.Inline,sp⟩]
      [lift rank] [⟨.Let 13 (.Binary .Sub (.Copy sub) (.Const (.Int "1" .Usize))),8,sp⟩,
        ⟨.Assign ⟨write,[]⟩ (.Copy 13),9,sp⟩] false,6,sp⟩]).map Prod.fst

theorem countdowns :
    inner 7 11 11 11 11 11 = some 3 ∧ inner 5 11 11 11 11 11 = none ∧
    inner 7 8 11 11 11 11 = none ∧ inner 7 11 8 11 11 11 = none ∧
    inner 7 11 11 8 11 11 = none ∧ inner 7 11 11 11 8 11 = none ∧
    inner 7 11 11 11 11 8 = none := by decide +kernel

private def locals (temp shadow : Nat) : List Schema.LocalDecl :=
  ⟨.Temp temp,.Option (.Box (.Int .U8)),false,false,sp⟩ ::
  ⟨.Source "z" shadow,.Box (.Int .U8),false,false,sp⟩ ::
  (List.range 12).map fun i => ⟨.Temp (temp+1+i),.Int .Usize,false,false,sp⟩

theorem temporaries :
    armLocals 21 1 (locals 21 1) = true ∧ armLocals 21 1 (locals 21 0) = false ∧
    armLocals 21 1 (locals 20 1) = false ∧ armLocals 21 1 (locals 21 1).tail = false := by
  decide +kernel

private def exampleShape : Shape :=
  ⟨[4,5,6,7,8],2,3,2,3,2,⟨true,1⟩,128,g,{g with c := {g.c with root := 0}},[]⟩

theorem sparse :
    exampleShape.Bounded ∧ exampleShape.cuts = [0,1,4] ∧
    ¬ ({exampleShape with root := 5} : Shape).Bounded ∧
    ({exampleShape with threshold := 0} : Shape).Bounded ∧
    ¬ ({exampleShape with threshold := 256} : Shape).Bounded ∧
    ¬ ({exampleShape with index := ⟨false,2^64⟩} : Shape).Bounded := by decide +kernel

end Controls

end Makoto.S1.Grid
