import NestDecodePlans
import GridDecode

/-! Read one group of locals per countdown. Both the back edge and the
running sum refer to that level's own slots. A comparison reads two
checked elements. Short-circuit branches compute a second comparison
on one edge and bind the same result slot on both edges. -/
namespace Makoto.S1.Nest
open Windows

private def readLayer (r d : Nat) : List Schema.Stmt → Option (Layer × List Schema.Stmt)
  | code@([⟨.Let _ (.Use (.Copy seed)),_,_⟩,_]) => do
    guard (seed == r || seed == r+2)
    let (cap,body) ← Grid.readLoop seed (r+4+4*d) (1+6*d) code
    let ⟨.Let sum (.Binary .Add (.Copy prev) (.Copy n)),site,_⟩ :: rest := body | none
    guard (prev == r+3+4*d && n == r+4+4*d && sum == r+7+4*d && site == 6+6*d)
    return (⟨seed == r+2,cap⟩,rest)
  | _ => none

-- Structural recursion on the declarations bounds the traversal without
-- imposing a depth limit. Each new level has four locals and two temps.
private def readLayers (r : Nat) : Nat → List Schema.LocalDecl → List Schema.Stmt →
    Option (List Layer × List Schema.LocalDecl × List Schema.Stmt)
  | d,⟨.Source n 0,.Int .Usize,false,true,_⟩ ::
      ⟨.Temp a,.Bool,false,false,_⟩ :: ⟨.Temp b,.Int .Usize,false,false,_⟩ ::
      ⟨.Source h 0,.Int .Usize,false,false,_⟩ :: locals,code => do
    guard (n == "n" ++ toString d && h == "h" ++ toString (d+1) && a == 2*d && b == 2*d+1)
    let (layer,body) ← readLayer r d code
    let (layers,tail,leaf) ← readLayers r (d+1) locals body
    return (layer::layers,tail,leaf)
  | _,locals,code => some ([],locals,code)

def readLoad (r d dst site : Nat) :
    Schema.Stmt → Schema.Stmt → Schema.Stmt → Option Load
  | add,⟨.BoundsCheck x (.Copy a) ⟨root,[]⟩,s,_⟩,
    ⟨.Let b (.Load ⟨p,[.Index i]⟩),t,_⟩ => do
    let index ← Grid.readIndex (r+4*d-3) dst site add
    guard (s == site+1 && t == site+2 && a == dst && x == dst+1 && b == dst+2)
    guard (p == root && i == x)
    return ⟨root,index⟩
  | _,_,_ => none

theorem load_source {r d dst site : Nat} {add check load : Schema.Stmt} {a : Load}
    (ok : readLoad r d dst site add check load = some a) :
    ∃ v span, add = ⟨.Let dst (.Binary .Add (.Copy (source a.index r d)) (.Const (.Int v .Usize))),
      site,span⟩ ∧ Owned.decimal false v = some a.index.offset := by
  unfold readLoad at ok
  split at ok
  · obtain ⟨_,idx,result⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp result
    cases Option.some.inj result
    exact Grid.index_source idx
  · contradiction

private def readComparison (r d dst site : Nat) :
    List Schema.Stmt → Option (Load × Load × Bool)
  | [a,b,c,x,y,z,⟨.Let flag (.Binary op (.Copy i) (.Copy j)),s,_⟩] => do
    let left ← readLoad r d dst site a b c
    let right ← readLoad r d (dst+3) (site+3) x y z
    let gt ← match op with | .Lt => some false | .Gt => some true | _ => none
    guard (s == site+6 && i == dst+2 && j == dst+5 && flag == dst+6)
    return (left,right,gt)
  | _ => none

private def readExtra (r d dst site : Nat) : Schema.Stmt → Option Extra
  | ⟨.If (.Copy test) yes no,s,_⟩ => do
    guard (test == dst+6 && s == site+7)
    let either := yes.length == 1
    let (skip,rhs) := if either then (yes,no) else (no,yes)
    let [⟨.Let x (.Use (.Const (.Bool bit))),a,_⟩] := skip | none
    guard (x == dst+7 && bit == either && a == site + (if either then 8 else 16))
    let start := site + (if either then 9 else 8)
    let (left,right,gt) ← readComparison r d (dst+8) start (rhs.take 7)
    let [⟨.Let y (.Use (.Copy flag)),b,_⟩] := rhs.drop 7 | none
    guard (y == x && flag == dst+14 && b == start+7)
    return ⟨either,left,right,gt⟩
  | _ => none

private def readGuard (r d : Nat) (code : List Schema.Stmt) :
    Option (Load × Load × Bool × Grid.Call × Grid.Call × Option Extra) := do
  let dst := r+4+4*d
  let site := 1+6*d
  let (left,right,gt) ← readComparison r d dst site (code.take 7)
  let (extra,branch) ← match code.drop 7 with
    | [s] => some (none,s)
    | [test,s] => (readExtra r d dst site test).map fun e => (some e,s)
    | _ => none
  let ⟨.If (.Copy flag) yes no,t,_⟩ := branch | none
  let first := dst + (if extra.isSome then 15 else 7)
  let next := site + (if extra.isSome then 18 else 8)
  guard (flag == dst + (if extra.isSome then 7 else 6) && t+1 == next)
  let pass ← Grid.readArmFrom r (r+4*d-3) first next yes
  let fail ← Grid.readArmFrom r (r+4*d-3) (first+14) (next+12) no
  return (left,right,gt,pass,fail,extra)

private def compareLocals (t : Nat) : List Schema.LocalDecl → Bool
  | [⟨.Temp a,.Int .Usize,false,false,_⟩,⟨.Temp b,.Int .Usize,false,false,_⟩,
     ⟨.Temp c,.Int .U8,false,false,_⟩,⟨.Temp x,.Int .Usize,false,false,_⟩,
     ⟨.Temp y,.Int .Usize,false,false,_⟩,⟨.Temp z,.Int .U8,false,false,_⟩,
     ⟨.Temp f,.Bool,false,false,_⟩] =>
    a == t && b == t+1 && c == t+2 && x == t+3 && y == t+4 && z == t+5 && f == t+6
  | _ => false

private def guardLocals (t : Nat) (extra : Option Extra) (locals : List Schema.LocalDecl) : Bool :=
  let arms := fun (u : Nat) (rest : List Schema.LocalDecl) =>
    Grid.armLocals u 0 (rest.take 14) && Grid.armLocals (u+13) 1 (rest.drop 14)
  compareLocals t (locals.take 7) &&
    match extra,locals.drop 7 with
    | none,rest => arms (t+7) rest
    | some _,⟨.Temp f,.Bool,false,false,_⟩ :: rest =>
      f == t+7 && compareLocals (t+8) (rest.take 7) && arms (t+15) (rest.drop 7)
    | _,_ => false

private def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] && fill.decreases.isEmpty)
  let r := fill.params.length - 3
  let [⟨i,.Value⟩,⟨x,.Value⟩,⟨j,.Value⟩] := fill.params.drop r | none
  guard (i == r && x == r+1 && j == r+2)
  guard ((fill.params.take r).zipIdx.all fun
    | (⟨a,.RefMut⟩,b) => a == b
    | _ => false)
  let ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "x" 0,.Int .U8,false,false,_⟩ ::
      ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "h0" 0,.Int .Usize,false,false,_⟩ :: locals := fill.locals.drop r | none
  let sizes ← (fill.locals.take r).zipIdx.mapM Grid.root
  let [a,b] := fill.requires | none
  let l ← Multi.upper i [a]
  let m ← Multi.upper j [b]
  let posts ← fill.ensures.mapM (Grid.readPost sizes)
  let some [⟨.Let h (.Use (.Const (.Int "0" .Usize))),0,_⟩,init,loop,⟨.Return none,last,_⟩] :=
    fill.body | none
  let (layers,tail,leaf) ← readLayers r 0 locals [init,loop]
  let d := layers.length
  let (left,right,gt,yes,no,extra) ← readGuard r d leaf
  let q : Shape := ⟨sizes,l,m,layers,left,right,gt,yes,no,posts,extra⟩
  guard (h == r+3 && last == 33+6*d+q.extraSites && guardLocals (2*d) extra tail)
  return q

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

private def lift (i : Nat) : Schema.Spec :=
  ⟨.Lift ⟨.Local i,.Int .Usize,sp⟩,.MathInt,sp⟩

private def loop (n site seed rank prev addend : Nat) (rest : List Schema.Stmt) : List Schema.Stmt :=
  [⟨.Let n (.Use (.Copy seed)),site,sp⟩,
   ⟨.While [⟨.Let (n+1) (.Binary .Gt (.Copy n) (.Const (.Int "0" .Usize))),site+2,sp⟩]
    (.Copy (n+1)) [⟨⟨.Binary .Le (lift n) ⟨.Int "3",.MathInt,sp⟩,.Bool,sp⟩,.Inline,sp⟩]
    [lift rank] (⟨.Let (n+2) (.Binary .Sub (.Copy n) (.Const (.Int "1" .Usize))),site+3,sp⟩ ::
      ⟨.Assign ⟨n,[]⟩ (.Copy (n+2)),site+4,sp⟩ ::
      ⟨.Let (n+3) (.Binary .Add (.Copy prev) (.Copy addend)),site+5,sp⟩ :: rest) false,site+1,sp⟩]

private def locals (d t : Nat) (h : String) : List Schema.LocalDecl :=
  [⟨.Source ("n" ++ toString d) 0,.Int .Usize,false,true,sp⟩,
   ⟨.Temp t,.Bool,false,false,sp⟩,⟨.Temp (t+1),.Int .Usize,false,false,sp⟩,
   ⟨.Source h 0,.Int .Usize,false,false,sp⟩]

private def trial (seed rank prev addend t : Nat) (h : String) :=
  (readLayers 3 0 (locals 0 0 "h1" ++ locals 1 t h)
    (loop 7 1 3 7 6 7 (loop 11 7 seed rank prev addend []))).map Prod.fst

theorem layers :
    trial 5 11 10 11 2 "h2" = some [⟨false,3⟩,⟨true,3⟩] ∧
    trial 3 11 10 11 2 "h2" = some [⟨false,3⟩,⟨false,3⟩] ∧
    trial 7 11 10 11 2 "h2" = none ∧ trial 5 7 10 11 2 "h2" = none ∧
    trial 5 11 6 11 2 "h2" = none ∧ trial 5 11 10 7 2 "h2" = none ∧
    trial 5 11 10 11 0 "h2" = none ∧ trial 5 11 10 11 2 "h1" = none := by decide +kernel

private def add (dst site src : Nat) (x : String) : Schema.Stmt :=
  ⟨.Let dst (.Binary .Add (.Copy src) (.Const (.Int x .Usize))),site,sp⟩

private def probe (src root index : Nat) :=
  readLoad 3 2 15 13 (add 15 13 src "1")
    ⟨.BoundsCheck 16 (.Copy 15) ⟨0,[]⟩,14,sp⟩
    ⟨.Let 17 (.Load ⟨root,[.Index index]⟩),15,sp⟩

theorem loads :
    probe 14 0 16 = some ⟨0,⟨true,1⟩⟩ ∧ probe 11 0 16 = some ⟨0,⟨false,1⟩⟩ ∧
    probe 10 0 16 = none ∧ probe 7 0 16 = none ∧ probe 14 1 16 = none ∧
    probe 14 0 15 = none := by decide +kernel

private def span (dst site root src : Nat) : List Schema.Stmt :=
  [add dst site src "0",add (dst+1) (site+1) 11 "4",
   ⟨.RangeCheck ⟨root,[]⟩ (.Copy dst) (.Copy (dst+1)) (dst+2) (dst+3),site+2,sp⟩]

private def arm (dst site src z : Nat) : List Schema.Stmt :=
  let body := span (dst+2) (site+2) 0 src ++ span (dst+6) (site+5) 1 14 ++
    span (dst+10) (site+8) 2 14 ++
    [⟨.Call none (.Fn 5) [.Mut ⟨0,[.Range (dst+4) (dst+5)]⟩,
      .Shared ⟨1,[.Range (dst+8) (dst+9)]⟩,.Mut ⟨2,[.Range (dst+12) (dst+13)]⟩,
      .Value (.Move z)] [],site+11,sp⟩]
  [⟨.Call (some dst) (.Fn 8) [.Value (.Copy 4)] [],site,sp⟩,
   ⟨.Switch (.Move dst) [⟨.Bind 1 [some (dst+1)],body⟩,⟨.None,[]⟩],site+1,sp⟩]

private def path (op : Schema.BinOp) (a b test site src z : Nat) :=
  readGuard 3 2
    [add 15 13 14 "1",⟨.BoundsCheck 16 (.Copy 15) ⟨0,[]⟩,14,sp⟩,
     ⟨.Let 17 (.Load ⟨0,[.Index 16]⟩),15,sp⟩,
     add 18 16 11 "2",⟨.BoundsCheck 19 (.Copy 18) ⟨1,[]⟩,17,sp⟩,
     ⟨.Let 20 (.Load ⟨1,[.Index 19]⟩),18,sp⟩,
     ⟨.Let 21 (.Binary op (.Copy a) (.Copy b)),19,sp⟩,
     ⟨.If (.Copy test) (arm 22 21 14 23) (arm 36 site src z),20,sp⟩]

private def arg (r : Nat) : Grid.Arg := ⟨r,⟨true,0⟩,⟨false,4⟩⟩
private def g : Grid.Call := ⟨arg 0,arg 1,arg 2⟩
private def a : Load := ⟨0,⟨true,1⟩⟩
private def b : Load := ⟨1,⟨false,2⟩⟩

theorem guards :
    path .Lt 17 20 21 33 14 37 = some (a,b,false,g,g,none) ∧
    path .Gt 17 20 21 33 14 37 = some (a,b,true,g,g,none) ∧
    path .Le 17 20 21 33 14 37 = none ∧ path .Lt 20 17 21 33 14 37 = none ∧
    path .Lt 17 17 21 33 14 37 = none ∧ path .Lt 17 20 12 33 14 37 = none ∧
    path .Lt 17 20 21 21 14 37 = none ∧ path .Lt 17 20 21 33 10 37 = none ∧
    path .Lt 17 20 21 33 14 23 = none := by
  repeat' apply And.intro
  all_goals rfl

private def exampleShape : Shape :=
  ⟨[8,9,10],2,3,[⟨false,3⟩,⟨true,3⟩],a,b,false,g,g,[],none⟩

theorem topology :
    exampleShape.Bounded ∧ exampleShape.cuts = [0,2] ∧
    exampleShape.plans.map Prod.fst = [21,32,33,44] ∧
    ¬ ({exampleShape with layers := []} : Shape).Bounded ∧
    ¬ ({exampleShape with layers := [⟨true,2^64⟩]} : Shape).Bounded ∧
    ¬ ({exampleShape with right := {b with root := 0}} : Shape).Bounded ∧
    ¬ ({exampleShape with left := {a with root := 3}} : Shape).Bounded := by decide +kernel

private def extra (either : Bool) : Extra :=
  ⟨either,⟨2,⟨false,1⟩⟩,⟨3,⟨true,2⟩⟩,true⟩

-- First comparison at site 7, first branch at 14. The compiler assigns
-- the constant arm site 15 for disjunction, site 23 for conjunction.
private def short (either bit : Bool) (start skip test flag slot : Nat) :=
  let rhs : List Schema.Stmt :=
    [add 20 start 8 "1",⟨.BoundsCheck 21 (.Copy 20) ⟨2,[]⟩,start+1,sp⟩,
     ⟨.Let 22 (.Load ⟨2,[.Index 21]⟩),start+2,sp⟩,
     add 23 (start+3) 11 "2",⟨.BoundsCheck 24 (.Copy 23) ⟨3,[]⟩,start+4,sp⟩,
     ⟨.Let 25 (.Load ⟨3,[.Index 24]⟩),start+5,sp⟩,
     ⟨.Let 26 (.Binary .Gt (.Copy 22) (.Copy 25)),start+6,sp⟩,
     ⟨.Let slot (.Use (.Copy flag)),start+7,sp⟩]
  let fixed : List Schema.Stmt := [⟨.Let 19 (.Use (.Const (.Bool bit))),skip,sp⟩]
  let (yes,no) := if either then (fixed,rhs) else (rhs,fixed)
  readExtra 4 1 12 7 ⟨.If (.Copy test) yes no,14,sp⟩

theorem short_decode :
    short false false 15 23 18 26 19 = some (extra false) ∧
    short true true 16 15 18 26 19 = some (extra true) ∧
    short false true 15 23 18 26 19 = none ∧ short true false 16 15 18 26 19 = none ∧
    short false false 16 23 18 26 19 = none ∧ short true true 16 23 18 26 19 = none ∧
    short false false 15 23 19 26 19 = none ∧ short true true 16 15 18 18 19 = none ∧
    short true true 16 15 18 26 18 = none := by decide +kernel

private def combined : Shape :=
  {exampleShape with sizes := [8,9,10,11], extra := some (extra false)}

private def comparison (t : Nat) : List Schema.LocalDecl :=
  [⟨.Temp t,.Int .Usize,false,false,sp⟩,⟨.Temp (t+1),.Int .Usize,false,false,sp⟩,
   ⟨.Temp (t+2),.Int .U8,false,false,sp⟩,⟨.Temp (t+3),.Int .Usize,false,false,sp⟩,
   ⟨.Temp (t+4),.Int .Usize,false,false,sp⟩,⟨.Temp (t+5),.Int .U8,false,false,sp⟩,
   ⟨.Temp (t+6),.Bool,false,false,sp⟩]

private def allocation (t z : Nat) : List Schema.LocalDecl :=
  ⟨.Temp t,.Option (.Box (.Int .U8)),false,false,sp⟩ ::
  ⟨.Source "z" z,.Box (.Int .U8),false,false,sp⟩ ::
  (List.range 12).map fun i => ⟨.Temp (t+1+i),.Int .Usize,false,false,sp⟩

private def layout (f rhs first second : Nat) :=
  guardLocals 4 combined.extra (comparison 4 ++
    [⟨.Temp f,.Bool,false,false,sp⟩] ++ comparison rhs ++ allocation first 0 ++ allocation second 1)

theorem short_layout :
    layout 11 12 19 32 = true ∧ layout 10 12 19 32 = false ∧ layout 11 11 19 32 = false ∧
    layout 11 12 11 32 = false ∧ layout 11 12 19 24 = false ∧
    combined.Bounded ∧ combined.plans.map Prod.fst = [31,42,43,54] ∧
    (combined.plans.map (·.2.dst)) = [some 31,none,some 45,none] ∧
    ¬ ({combined with left := (extra false).right} : Shape).Bounded ∧
    ¬ ({combined with right := (extra false).left} : Shape).Bounded := by decide +kernel

end Controls

end Makoto.S1.Nest
