import ForestDecodePlans

/-! Parse variable-arity callers with nested mixed calls. The arguments
retain the actual additions, checked range slots and root identities.
Statement numbering and allocation of local slots advance through the
untaken arm as well as the executed arm. -/
namespace Makoto.S1.Forest
open Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private def readArg (index dst site : Nat) : Schema.Stmt → Schema.Stmt → Schema.Stmt → Option Arg
  | ⟨.Let x (.Binary .Add (.Copy i) (.Const (.Int lo .Usize))),a,_⟩,
    ⟨.Let y (.Binary .Add (.Copy j) (.Const (.Int hi .Usize))),b,_⟩,
    ⟨.RangeCheck ⟨p,[]⟩ (.Copy l) (.Copy h) u v,c,_⟩ => do
    guard (a == site && b == site+1 && c == site+2 && i == index && j == index)
    guard (x == dst && y == dst+1 && l == x && h == y && u == dst+2 && v == dst+3)
    return ⟨p,← Owned.decimal false lo,← Owned.decimal false hi⟩
  | _,_,_ => none

private def readSite (n index dst site : Nat) : List Schema.Stmt → Option Call
  | [a,b,c,d,e,f,g,h,i,⟨.Call none (.Fn 5)
        [.Mut ⟨p,[.Range l u]⟩,.Shared ⟨q,[.Range m v]⟩,
         .Mut ⟨r,[.Range k w]⟩,.Value (.Move z)] [],s,_⟩] => do
    let x ← readArg index (dst+2) (site+2) a b c
    let y ← readArg index (dst+6) (site+5) d e f
    let t ← readArg index (dst+10) (site+8) g h i
    guard (s == site+11 && z == dst+1 && p == x.root && q == y.root && r == t.root)
    guard (l == dst+4 && u == dst+5 && m == dst+8 && v == dst+9 && k == dst+12 && w == dst+13)
    let call : Call := ⟨x,y,t⟩
    guard (call.Bounded n)
    return call
  | _ => none

-- Each nonempty node needs at least one local. No fixed depth limit.
private def readCode (n index : Nat) : Nat → Nat → Nat → List Schema.Stmt → Option Code
  | _,_,_,[] => some .done
  | fuel+1,dst,site,
      ⟨.Call (some opt) (.Fn 8) [.Value (.Copy x)] [],a,_⟩ ::
      ⟨.Switch (.Move test) [⟨.Bind 1 [some z],body⟩,⟨.None,[]⟩],b,_⟩ :: rest => do
    guard (a == site && b == site+1 && x == n+1 && opt == dst && test == opt && z == dst+1)
    return .call (← readSite n index dst site body) (← readCode n index fuel (dst+14) (site+12) rest)
  | fuel+1,dst,site,
      ⟨.Let flag (.Binary .Lt (.Copy i) (.Const (.Int cap .Usize))),a,_⟩ ::
      ⟨.If (.Copy test) yes no,b,_⟩ :: rest => do
    guard (a == site && b == site+1 && i == index && flag == dst && test == flag)
    let y ← readCode n index fuel (dst+1) (site+2) yes
    let z ← readCode n index fuel (dst+1+y.slots) (site+2+y.sites) no
    let more ← readCode n index fuel (dst+1+y.slots+z.slots) (site+2+y.sites+z.sites) rest
    return .branch (← Owned.decimal false cap) y z more
  | _,_,_,_ => none

private inductive Local where
  | flag | result | box | word

private def marks : Code → List Local
  | .done => []
  | .call _ more => .result :: .box :: (List.replicate 12 .word ++ marks more)
  | .branch _ yes no more => .flag :: (marks yes ++ marks no ++ marks more)

private def localsOK : Nat → Nat → List Local → List Schema.LocalDecl → Bool
  | _,_,[],[] => true
  | t,z,.flag :: ms,⟨.Temp j,.Bool,false,false,_⟩ :: rest
  | t,z,.result :: ms,⟨.Temp j,.Option (.Box (.Int .U8)),false,false,_⟩ :: rest
  | t,z,.word :: ms,⟨.Temp j,.Int .Usize,false,false,_⟩ :: rest =>
    j == t && localsOK (t+1) z ms rest
  | t,z,.box :: ms,⟨.Source "z" j,.Box (.Int .U8),false,false,_⟩ :: rest =>
    j == z && localsOK t (z+1) ms rest
  | _,_,_,_ => false

private def again (n site : Nat) : Option Schema.Stmt → Bool
  | some ⟨.Call none (.Fn 6) args [],s,_⟩ =>
    s == site && args.length == n+2 &&
    ((args.take n).zipIdx.all fun
      | (.Mut ⟨j,[]⟩,i) => j == i
      | _ => false) &&
    match args.drop n with
    | [.Value (.Copy j),.Value (.Copy x)] => j == n+3 && x == n+1
    | _ => false
  | _ => false

private def finish (sizes : List Nat) (posts : List (Nat × Nat)) (form : Form) (last : Nat)
    (locals : List Schema.LocalDecl) (stmts : List Schema.Stmt) : Option Shape := do
  let n := sizes.length
  let (index,dst,site,t) := match form with
    | .straight _ => (n,n+2,0,0)
    | .loop .. => (n+2,n+5,5,2)
    | .recur _ => (n+3,n+4,3,1)
  let recursive := match form with | .recur _ => true | _ => false
  let code ← readCode n index locals.length dst site (if recursive then stmts.dropLast else stmts)
  guard (localsOK t 0 (marks code) locals)
  let next := site + code.sites
  guard (if recursive then again n next stmts.getLast? && last == next+1 else last == next)
  return ⟨sizes,form,code,posts⟩

private def root : Schema.LocalDecl × Nat → Option Nat
  | (⟨.Source name 0,.Array (.Int .U8) m,false,false,_⟩,i) =>
    if name == "p" ++ toString i then some m else none
  | _ => none

-- Resolve the named argument first. Multi.post checks the full typed
-- length expression, including its declared array size and origin.
private def readPost (sizes : List Nat) (clause : Schema.Clause) : Option (Nat × Nat) := do
  let .Binary .Eq ⟨.SeqLen ⟨.View ⟨.Local i,_,_⟩,_,_⟩,_,_⟩ _ := clause.prop.kind | none
  let n ← sizes[i]?
  return (i,← Multi.post i n clause)

private def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc])
  let n := fill.params.length - 2
  let [⟨i,.Value⟩,⟨x,.Value⟩] := fill.params.drop n | none
  guard (i == n && x == n+1)
  guard ((fill.params.take n).zipIdx.all fun
    | (⟨j,.RefMut⟩,k) => j == k
    | _ => false)
  let sizes ← (fill.locals.take n).zipIdx.mapM root
  let posts ← fill.ensures.mapM (readPost sizes)
  let ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "x" 0,.Int .U8,false,false,_⟩ :: locals := fill.locals.drop n | none
  let l ← Multi.upper n fill.requires
  let body ← fill.body
  let some ⟨.Return none,last,_⟩ := body.getLast? | none
  match body.dropLast with
  | [⟨.Let v (.Use (.Copy j)),0,_⟩,⟨.While
      [⟨.Let flag (.Binary .Gt (.Copy k) (.Const (.Int "0" .Usize))),2,_⟩] (.Copy test)
      invs measure (⟨.Let sub (.Binary .Sub (.Copy a) (.Const (.Int "1" .Usize))),3,_⟩ ::
        ⟨.Assign ⟨b,[]⟩ (.Copy c),4,_⟩ :: code) false,1,_⟩] =>
    let ⟨.Source "n" 0,.Int .Usize,false,true,_⟩ :: ⟨.Temp 0,.Bool,false,false,_⟩ ::
        ⟨.Temp 1,.Int .Usize,false,false,_⟩ :: rest := locals | none
    guard (v == n+2 && j == n && flag == n+3 && k == v && test == flag)
    guard (sub == n+4 && a == v && b == v && c == sub)
    guard (fill.decreases.isEmpty && Multi.rank v measure)
    finish sizes posts (.loop l (← Multi.upper v invs)) last rest code
  | [⟨.Let flag (.Binary .Gt (.Copy j) (.Const (.Int "0" .Usize))),0,_⟩,
     ⟨.If (.Copy test) (⟨.Let sub (.Binary .Sub (.Copy a) (.Const (.Int "1" .Usize))),2,_⟩ ::
        code) [],1,_⟩] =>
    let ⟨.Temp 0,.Bool,false,false,_⟩ :: ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ ::
        rest := locals | none
    guard (flag == n+2 && j == n && test == flag && sub == n+3 && a == n)
    guard (Multi.rank n fill.decreases)
    finish sizes posts (.recur l) last rest code
  | code =>
    guard fill.decreases.isEmpty
    finish sizes posts (.straight l) last locals code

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
    Chain.putBody ((p.fns[5]?).bind (·.body)) = true ∧
    ∀ item ∈ q.posts, item.1 < q.sizes.length

private instance (p : Schema.Program) (q : Shape) : Decidable (Checked p q) := by
  unfold Checked Connected
  infer_instance

def interpret (p : Schema.Program) : Option Shape := do
  let q ← inspect p
  if Checked p q then some q else none

def decode (j : NativeProof.CoreJson.J) : Option Shape :=
  (Schema.decode j).bind interpret

private theorem checked {p : Schema.Program} {q : Shape} (h : interpret p = some q) : Checked p q := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
  split at ok
  · rename_i valid
    cases ok
    exact valid
  · contradiction

theorem bounded {p : Schema.Program} {q : Shape} (h : interpret p = some q) : q.Bounded :=
  (checked h).1

theorem posts_bound {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    ∀ item ∈ q.posts, item.1 < q.sizes.length :=
  (checked h).2.2.2.2

theorem put_body {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    ∃ a b c d e f g i, (p.fns[5]?).bind (·.body) =
      some [⟨.BoundsCheck 4 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,0,a⟩,
            ⟨.BoundsCheck 5 (.Const (.Int "0" .Usize)) ⟨1,[]⟩,1,b⟩,
            ⟨.Let 6 (.Load ⟨1,[.Index 5]⟩),2,c⟩,⟨.Assign ⟨0,[.Index 4]⟩ (.Copy 6),3,d⟩,
            ⟨.BoundsCheck 7 (.Const (.Int "0" .Usize)) ⟨2,[]⟩,4,e⟩,
            ⟨.Let 8 (.Unbox (.Move 3)),5,f⟩,⟨.Assign ⟨2,[.Index 7]⟩ (.Copy 8),6,g⟩,
            ⟨.Return none,7,i⟩] := by
  have ok := (checked h).2.2.2.1
  unfold Chain.putBody at ok
  split at ok
  · rename_i body
    exact ⟨_,_,_,_,_,_,_,_,body⟩
  · contradiction

theorem projected {raw : CoreBytes.Bytes} {q : Shape} (h : CoreBytes.Projected raw decode q) :
    ∃ p, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧ p.fns.length = 9 := by
  obtain ⟨depth,j,bytes,ok⟩ := h
  obtain ⟨p,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨p,⟨depth,j,bytes,seen⟩,done,(checked done).2.1⟩

theorem connected {raw : CoreBytes.Bytes} {q : Shape} (h : CoreBytes.Projected raw decode q) :
    ∃ p, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧ Connected p q := by
  obtain ⟨p,seen,ok,_⟩ := projected h
  exact ⟨p,seen,ok,(checked ok).2.2.1⟩

namespace Controls

private def sp : Schema.Span := ⟨0,0,1⟩

private def lengthClause (i n : Nat) (v : String) : Schema.Clause :=
  ⟨⟨.Binary .Eq ⟨.SeqLen ⟨.View ⟨.Local i,.Array (.Int .U8) n,sp⟩,.Seq (.Int .U8),sp⟩,
     .MathInt,sp⟩ ⟨.Int v,.MathInt,sp⟩,.Bool,sp⟩,.Inline,sp⟩

theorem postconditions :
    [lengthClause 2 6 "6",lengthClause 0 4 "4",lengthClause 2 6 "7"].mapM
      (readPost [4,5,6]) = some [(2,6),(0,4),(2,7)] ∧
    readPost [4,5,6] (lengthClause 3 6 "6") = none ∧
    readPost [4,5,6] (lengthClause 2 5 "6") = none ∧
    readPost [4,5,6] (lengthClause 2 6 "06") = none := by decide +kernel

private def add (dst site k : Nat) (x : String) : Schema.Stmt :=
  ⟨.Let dst (.Binary .Add (.Copy k) (.Const (.Int x .Usize))),site,sp⟩

private def span (dst site root k : Nat) (lo hi : String) : List Schema.Stmt :=
  [add dst site k lo,add (dst+1) (site+1) k hi,
   ⟨.RangeCheck ⟨root,[]⟩ (.Copy dst) (.Copy (dst+1)) (dst+2) (dst+3),site+2,sp⟩]

private def body (dst site root hi : Nat) (box : Schema.Operand) : List Schema.Stmt :=
  span (dst+2) (site+2) root 5 "0" "3" ++ span (dst+6) (site+5) 3 5 "1" "2" ++
    span (dst+10) (site+8) 1 5 "2" "4" ++
    [⟨.Call none (.Fn 5) [.Mut ⟨root,[.Range (dst+4) (dst+5)]⟩,
      .Shared ⟨3,[.Range (dst+8) hi]⟩,.Mut ⟨1,[.Range (dst+12) (dst+13)]⟩,
      .Value box] [],site+11,sp⟩]

private def g : Call := ⟨⟨4,0,3⟩,⟨3,1,2⟩,⟨1,2,4⟩⟩

private def tryArg (k l h : Nat) (lo : String) :=
  readArg 5 9 2 (add 9 2 5 lo) (add 10 3 k "3")
    ⟨.RangeCheck ⟨4,[]⟩ (.Copy l) (.Copy h) 11 12,4,sp⟩

theorem endpoints :
    tryArg 5 9 10 "0" = some g.a ∧ tryArg 5 9 10 "00" = none ∧
    tryArg 6 9 10 "0" = none ∧ tryArg 5 9 9 "0" = none ∧ tryArg 5 10 9 "0" = none ∧
    ¬ ({g.a with hi := 2^64} : Arg).Bounded 5 := by decide +kernel

theorem paths :
    readSite 5 5 7 0 (body 7 0 4 16 (.Move 8)) = some g ∧
    readSite 5 5 7 0 (body 7 0 5 16 (.Move 8)) = none ∧
    readSite 5 5 7 0 (body 7 0 3 16 (.Move 8)) = none ∧
    readSite 5 5 7 0 (body 7 0 1 16 (.Move 8)) = none ∧
    readSite 5 5 7 0 (body 7 0 4 14 (.Move 8)) = none ∧
    readSite 5 5 7 0 (body 7 0 4 16 (.Move 7)) = none ∧
    readSite 5 5 7 0 (body 7 0 4 16 (.Copy 8)) = none := by decide +kernel

private def attempt (dst site : Nat) : List Schema.Stmt :=
  [⟨.Call (some dst) (.Fn 8) [.Value (.Copy 6)] [],site,sp⟩,
   ⟨.Switch (.Move dst)
     [⟨.Bind 1 [some (dst+1)],body dst site 4 (dst+9) (.Move (dst+1))⟩,⟨.None,[]⟩],site+1,sp⟩]

private def trial (arm site after next : Nat) :=
  readCode 5 5 3 7 0
    (⟨.Let 7 (.Binary .Lt (.Copy 5) (.Const (.Int "2" .Usize))),0,sp⟩ ::
     ⟨.If (.Copy 7) (attempt 8 2) (attempt arm site),1,sp⟩ :: attempt after next)

private def exampleCode := Code.branch 2 (.call g .done) (.call g .done) (.call g .done)

theorem branches :
    trial 22 14 36 26 = some exampleCode ∧
    trial 8 14 36 26 = none ∧ trial 22 2 36 26 = none ∧
    trial 22 14 22 26 = none ∧ trial 22 14 36 14 = none ∧
    exampleCode.plans 5 7 0 =
      [(2,allocPlan 5 8),(13,g.plan 8),(14,allocPlan 5 22),(25,g.plan 22),
       (26,allocPlan 5 36),(37,g.plan 36)] := by decide +kernel

private def temp (t shadow : Nat) : List Schema.LocalDecl :=
  ⟨.Temp t,.Option (.Box (.Int .U8)),false,false,sp⟩ ::
  ⟨.Source "z" shadow,.Box (.Int .U8),false,false,sp⟩ ::
  (List.range 12).map fun i => ⟨.Temp (t+1+i),.Int .Usize,false,false,sp⟩

private def temps (t shadow : Nat) :=
  localsOK 0 0 (marks exampleCode) (⟨.Temp 0,.Bool,false,false,sp⟩ ::
    (temp 1 0 ++ temp t shadow ++ temp 27 2))

theorem temporaries :
    temps 14 1 = true ∧ temps 14 0 = false ∧ temps 13 1 = false := by decide +kernel

-- Multiple writes of roots 4 and 1 across a branch give one version
-- per written root, in slot order. Root 3 is only borrowed shared.
theorem sparse : cuts 6 exampleCode = [1,4] := by decide +kernel

private def recur (args : List Nat) (j : Nat) :=
  again 5 41 (some ⟨.Call none (.Fn 6) ((args.map fun i => Schema.Arg.Mut ⟨i,[]⟩) ++
    [.Value (.Copy j),.Value (.Copy 6)]) [],41,sp⟩)

theorem countdown :
    recur [0,1,2,3,4] 8 = true ∧ recur [0,1,2,4,3] 8 = false ∧
    recur [0,1,2,3,3] 8 = false ∧ recur [0,1,2,3] 8 = false ∧
    recur [0,1,2,3,4] 5 = false := by decide +kernel

end Controls

end Makoto.S1.Forest
