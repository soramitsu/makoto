import WeightedDecodePlans
import NestDecode

/-! Decode all four arithmetic bindings of each layer before the
nested body. A Boolean tree is a comparison followed by zero or more
negations and short-circuit joins. Each join has an entire right tree
on one path and a matching constant on the other. -/
namespace Makoto.S1.Weighted
open Windows

private def readLayer (r d : Nat) : List Schema.Stmt → Option (Layer × List Schema.Stmt)
  | code@([⟨.Let _ (.Use (.Copy seed)),_,_⟩,_]) => do
    guard (seed == r || seed == r+2)
    let n := r+4+7*d
    let site := 1+9*d
    let (cap,body) ← Grid.readLoop seed n site code
    let ⟨.Let k (.Use (.Copy cur)),a,_⟩ ::
        ⟨.Let w (.Binary .Mul (.Copy i) (.Const (.Int weight .Usize))),b,_⟩ ::
        ⟨.Let offset (.Binary .Add (.Copy prev) (.Const (.Int bias .Usize))),c,_⟩ ::
        ⟨.Let sum (.Binary .Add (.Copy x) (.Copy y)),e,_⟩ :: rest := body | none
    guard (a == site+5 && b == site+6 && c == site+7 && e == site+8)
    guard (cur == n && k == n+3 && i == k && w == n+4)
    guard (prev+1 == n && offset == n+5 && x == offset && y == w && sum == n+6)
    return (⟨seed == r+2,cap,← Owned.decimal false weight,← Owned.decimal false bias⟩,rest)
  | _ => none

private def readLayers (r : Nat) : Nat → List Schema.LocalDecl → List Schema.Stmt →
    Option (List Layer × List Schema.LocalDecl × List Schema.Stmt)
  | d,⟨.Source n 0,.Int .Usize,false,true,_⟩ ::
      ⟨.Temp a,.Bool,false,false,_⟩ :: ⟨.Temp t,.Int .Usize,false,false,_⟩ ::
      ⟨.Source k 0,.Int .Usize,false,false,_⟩ :: ⟨.Source w 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source b 0,.Int .Usize,false,false,_⟩ :: ⟨.Source h 0,.Int .Usize,false,false,_⟩ ::
      locals,code => do
    let suffix := toString d
    guard (n == "n" ++ suffix && k == "k" ++ suffix && w == "w" ++ suffix && b == "b" ++ suffix)
    guard (h == "h" ++ toString (d+1) && a == 2*d && t == 2*d+1)
    let (layer,body) ← readLayer r d code
    let (layers,tail,leaf) ← readLayers r (d+1) locals body
    return (layer::layers,tail,leaf)
  | _,locals,code => some ([],locals,code)

-- Relative to Nest, each layer introduces three extra named locals.
def readLoad (r d dst site : Nat) := Nest.readLoad (r+3*d) d dst site

theorem load_source {r d dst site : Nat} {add check load : Schema.Stmt} {a : Nest.Load}
    (ok : readLoad r d dst site add check load = some a) :
    ∃ v span, add = ⟨.Let dst (.Binary .Add (.Copy (source a.index r d)) (.Const (.Int v .Usize))),
      site,span⟩ ∧ Owned.decimal false v = some a.index.offset := by
  simpa only [Nest.source,source,show r+3*d+4*d = r+7*d by omega] using
    Nest.load_source (r := r+3*d) (d := d) ok

private def readPair (r d dst site : Nat) : List Schema.Stmt → Option Guard
  | [a,b,c,x,y,z,⟨.Let flag (.Binary op (.Copy i) (.Copy j)),s,_⟩] => do
    let left ← readLoad r d dst site a b c
    let right ← readLoad r d (dst+3) (site+3) x y z
    let cmp ← match op with
      | .Lt => some Cmp.lt
      | .Gt => some Cmp.gt
      | .Le => some Cmp.le
      | .Ge => some Cmp.ge
      | .Eq => some Cmp.eq
      | .Ne => some Cmp.ne
      | _ => none
    guard (s == site+6 && i == dst+2 && j == dst+5 && flag == dst+6)
    return .cmp left right cmp
  | _ => none

-- Each suffix operator consumes at least one declared temporary.
-- On a join, the result slot is allocated before the conditional RHS.
private def suffixTree (r d : Nat) : Nat → Nat → Nat → Guard → List Schema.Stmt → Option Guard
  | _,_,_,a,[] => some a
  | fuel+1,dst,site,a,⟨.Let out (.Unary .Not (.Copy i)),s,_⟩ :: rest => do
    guard (s == site+a.sites && i == dst+a.result && out == dst+a.slots)
    suffixTree r d fuel dst site (.neg a) rest
  | fuel+1,dst,site,a,⟨.If (.Copy i) yes no,s,_⟩ :: rest => do
    guard (s == site+a.sites && i == dst+a.result)
    let either := yes.length == 1
    let (skip,rhs) := if either then (yes,no) else (no,yes)
    let [⟨.Let x (.Use (.Const (.Bool bit))),j,_⟩] := skip | none
    let some ⟨.Let y (.Use (.Copy flag)),k,_⟩ := rhs.getLast? | none
    guard (x == dst+a.slots && y == x && bit == either)
    let start := s + (if either then 2 else 1)
    let first ← readPair r d (x+1) start (rhs.dropLast.take 7)
    let b ← suffixTree r d fuel (x+1) start first (rhs.dropLast.drop 7)
    guard (flag == x+1+b.result && k == start+b.sites && j == (if either then s+1 else k+1))
    suffixTree r d fuel dst site (.join either a b) rest
  | _,_,_,_,_ => none

private def readTree (r d dst site fuel : Nat) (code : List Schema.Stmt) : Option Guard := do
  let first ← readPair r d dst site (code.take 7)
  suffixTree r d fuel dst site first (code.drop 7)

private def readGuard (r d fuel : Nat) (code : List Schema.Stmt) :
    Option (Guard × Grid.Call × Grid.Call) := do
  let dst := r+4+7*d
  let site := 1+9*d
  let some ⟨.If (.Copy flag) yes no,t,_⟩ := code.getLast? | none
  let tree ← readTree r d dst site fuel code.dropLast
  guard (flag == dst+tree.result && t == site+tree.sites)
  let first := dst+tree.slots
  let pass ← Grid.readArmFrom r (r+7*d-3) first (t+1) yes
  let fail ← Grid.readArmFrom r (r+7*d-3) (first+14) (t+13) no
  return (tree,pass,fail)

private def flagLocal (t : Nat) : List Schema.LocalDecl → Option (List Schema.LocalDecl)
  | ⟨.Temp j,.Bool,false,false,_⟩ :: rest => if t == j then some rest else none
  | _ => none

private def treeLocals : Guard → Nat → List Schema.LocalDecl → Option (List Schema.LocalDecl)
  | .cmp ..,t,⟨.Temp a,.Int .Usize,false,false,_⟩ :: ⟨.Temp b,.Int .Usize,false,false,_⟩ ::
      ⟨.Temp c,.Int .U8,false,false,_⟩ :: ⟨.Temp x,.Int .Usize,false,false,_⟩ ::
      ⟨.Temp y,.Int .Usize,false,false,_⟩ :: ⟨.Temp z,.Int .U8,false,false,_⟩ :: rest => do
    guard (a == t && b == t+1 && c == t+2 && x == t+3 && y == t+4 && z == t+5)
    flagLocal (t+6) rest
  | .neg a,t,locals => do
    flagLocal (t+a.slots) (← treeLocals a t locals)
  | .join _ a b,t,locals => do
    let tail ← flagLocal (t+a.slots) (← treeLocals a t locals)
    treeLocals b (t+a.slots+1) tail
  | _,_,_ => none

private def guardLocals (t : Nat) (g : Guard) (locals : List Schema.LocalDecl) : Bool :=
  match treeLocals g t locals with
  | none => false
  | some rest => Grid.armLocals (t+g.slots) 0 (rest.take 14) &&
    Grid.armLocals (t+g.slots+13) 1 (rest.drop 14)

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
  let (tree,yes,no) ← readGuard r d tail.length leaf
  let q : Shape := ⟨sizes,l,m,layers,tree,yes,no,posts⟩
  guard (h == r+3 && last == 26+9*d+tree.sites && guardLocals (2*d) tree tail)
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

private def loop (op : Schema.BinOp) (src prior term : Nat) (w : String) : List Schema.Stmt :=
  [⟨.Let 7 (.Use (.Copy 5)),1,sp⟩,
   ⟨.While [⟨.Let 8 (.Binary .Gt (.Copy 7) (.Const (.Int "0" .Usize))),3,sp⟩]
    (.Copy 8) [⟨⟨.Binary .Le (lift 7) ⟨.Int "3",.MathInt,sp⟩,.Bool,sp⟩,.Inline,sp⟩]
    [lift 7] [⟨.Let 9 (.Binary .Sub (.Copy 7) (.Const (.Int "1" .Usize))),4,sp⟩,
      ⟨.Assign ⟨7,[]⟩ (.Copy 9),5,sp⟩,⟨.Let 10 (.Use (.Copy 7)),6,sp⟩,
      ⟨.Let 11 (.Binary op (.Copy src) (.Const (.Int w .Usize))),7,sp⟩,
      ⟨.Let 12 (.Binary .Add (.Copy prior) (.Const (.Int "2" .Usize))),8,sp⟩,
      ⟨.Let 13 (.Binary .Add (.Copy 12) (.Copy term)),9,sp⟩] false,2,sp⟩]

private def trial (op : Schema.BinOp) (src prior term : Nat) (w name : String) :=
  let locals : List Schema.LocalDecl :=
    [⟨.Source "n0" 0,.Int .Usize,false,true,sp⟩,
     ⟨.Temp 0,.Bool,false,false,sp⟩,⟨.Temp 1,.Int .Usize,false,false,sp⟩,
     ⟨.Source "k0" 0,.Int .Usize,false,false,sp⟩,⟨.Source name 0,.Int .Usize,false,false,sp⟩,
     ⟨.Source "b0" 0,.Int .Usize,false,false,sp⟩,⟨.Source "h1" 0,.Int .Usize,false,false,sp⟩]
  (readLayers 3 0 locals (loop op src prior term w)).map Prod.fst

theorem coefficients :
    trial .Mul 10 6 11 "4" "w0" = some [⟨true,3,4,2⟩] ∧
    trial .Mul 10 6 11 "0" "w0" = some [⟨true,3,0,2⟩] ∧
    trial .MulWrap 10 6 11 "4" "w0" = none ∧ trial .Mul 7 6 11 "4" "w0" = none ∧
    trial .Mul 10 7 11 "4" "w0" = none ∧ trial .Mul 10 6 10 "4" "w0" = none ∧
    trial .Mul 10 6 11 "04" "w0" = none ∧ trial .Mul 10 6 11 "4" "b0" = none := by
  decide +kernel

-- All six reads use the same root. The left and right indices use
-- the accumulated sum and the copied counter, respectively.
private def add (dst site src : Nat) : Schema.Stmt :=
  ⟨.Let dst (.Binary .Add (.Copy src) (.Const (.Int "1" .Usize))),site,sp⟩

private def pair (dst site src : Nat) (op : Schema.BinOp := .Lt) : List Schema.Stmt :=
  [add dst site src,⟨.BoundsCheck (dst+1) (.Copy dst) ⟨0,[]⟩,site+1,sp⟩,
   ⟨.Let (dst+2) (.Load ⟨0,[.Index (dst+1)]⟩),site+2,sp⟩,
   add (dst+3) (site+3) 10,⟨.BoundsCheck (dst+4) (.Copy (dst+3)) ⟨0,[]⟩,site+4,sp⟩,
   ⟨.Let (dst+5) (.Load ⟨0,[.Index (dst+4)]⟩),site+5,sp⟩,
   ⟨.Let (dst+6) (.Binary op (.Copy (dst+2)) (.Copy (dst+5))),site+6,sp⟩]

private def tree (neg branch rhs src inner out : Nat) (skip : Bool) : List Schema.Stmt :=
  let body := pair 23 20 13 ++
    [⟨.If (.Copy 29) (pair 31 rhs src ++ [⟨.Let 30 (.Use (.Copy inner)),35,sp⟩])
      [⟨.Let 30 (.Use (.Const (.Bool skip))),36,sp⟩],27,sp⟩,
     ⟨.Let 22 (.Use (.Copy out)),37,sp⟩]
  pair 14 10 13 ++
    [⟨.Let 21 (.Unary .Not (.Copy neg)),17,sp⟩,
     ⟨.If (.Copy branch) [⟨.Let 22 (.Use (.Const (.Bool true))),19,sp⟩] body,18,sp⟩]

private def cmp : Guard := .cmp ⟨0,⟨true,1⟩⟩ ⟨0,⟨false,1⟩⟩ .lt
private def expr : Guard := .join true (.neg cmp) (.join false cmp cmp)
private def parse := readTree 3 1 14 10 24

theorem comparisons :
    parse (pair 14 10 13 .Le) = some (.cmp ⟨0,⟨true,1⟩⟩ ⟨0,⟨false,1⟩⟩ .le) ∧
    parse (pair 14 10 13 .Ge) = some (.cmp ⟨0,⟨true,1⟩⟩ ⟨0,⟨false,1⟩⟩ .ge) ∧
    parse (pair 14 10 13 .Eq) = some (.cmp ⟨0,⟨true,1⟩⟩ ⟨0,⟨false,1⟩⟩ .eq) ∧
    parse (pair 14 10 13 .Ne) = some (.cmp ⟨0,⟨true,1⟩⟩ ⟨0,⟨false,1⟩⟩ .ne) ∧
    parse (pair 14 10 13 .Add) = none := by
  decide +kernel

theorem nested :
    parse (tree 20 21 28 13 37 30 false) = some expr ∧
    parse (tree 19 21 28 13 37 30 false) = none ∧
    parse (tree 20 20 28 13 37 30 false) = none ∧
    parse (tree 20 21 29 13 37 30 false) = none ∧
    parse (tree 20 21 28 11 37 30 false) = none ∧
    parse (tree 20 21 28 13 29 30 false) = none ∧
    parse (tree 20 21 28 13 37 37 false) = none ∧
    parse (tree 20 21 28 13 37 30 true) = none := by
  decide +kernel

theorem traversal :
    checks (loop .Mul 10 6 11 "4" ++ tree 20 21 28 13 37 30 false) =
      controls expr 0 [⟨true,3,4,2⟩] ∧
    checks (tree 20 21 29 13 37 30 false) ≠ expr.checksAt 10 ∧ expr.Bounded 1 ∧
    ¬ expr.Bounded 0 ∧ expr.result = 8 ∧ expr.slots = 24 ∧ expr.sites = 28 := by
  decide +kernel

private def comparison (t : Nat) : List Schema.LocalDecl :=
  [⟨.Temp t,.Int .Usize,false,false,sp⟩,⟨.Temp (t+1),.Int .Usize,false,false,sp⟩,
   ⟨.Temp (t+2),.Int .U8,false,false,sp⟩,⟨.Temp (t+3),.Int .Usize,false,false,sp⟩,
   ⟨.Temp (t+4),.Int .Usize,false,false,sp⟩,⟨.Temp (t+5),.Int .U8,false,false,sp⟩,
   ⟨.Temp (t+6),.Bool,false,false,sp⟩]

private def arrangement (branch rhs : Nat) :=
  let flag := fun t => Schema.LocalDecl.mk (.Temp t) .Bool false false sp
  (treeLocals expr 2 (comparison 2 ++ [flag 9,flag branch] ++ comparison 11 ++
    [flag 18] ++ comparison rhs)).map List.length

theorem temporaries :
    arrangement 10 19 = some 0 ∧ arrangement 9 19 = none ∧ arrangement 10 18 = none := by
  decide +kernel

end Controls

end Makoto.S1.Weighted
