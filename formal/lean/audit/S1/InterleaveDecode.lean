import InterleaveDecodePlans
import ForestDecode
import GridDecode

/-! A loop opens a new index scope. Its body uses the scaled index
and its continuation uses the saved enclosing index. All statements
advance site and slot numbers, including the body of a zero-trip loop. -/
namespace Makoto.S1.Interleave
open Windows

-- Every nonempty node consumes at least one local declaration.
private def readCode (n : Nat) :
    Nat → Nat → Nat → Nat → List Schema.Stmt → Option Code
  | _,_,_,_,[] => some .done
  | fuel+1,index,dst,site,
      ⟨.Call (some opt) (.Fn 8) [.Value (.Copy x)] [],a,_⟩ ::
      ⟨.Switch (.Move test) [⟨.Bind 1 [some z],body⟩,⟨.None,[]⟩],b,_⟩ :: rest => do
    guard (a == site && b == site+1 && x == n+1 && opt == dst && test == opt && z == dst+1)
    let g ← Forest.readSite n index dst site body
    return .call g (← readCode n fuel index (dst+14) (site+12) rest)
  | fuel+1,index,dst,site,init@(⟨.Let _ (.Use (.Copy seed)),_,_⟩) :: loop :: rest => do
    guard (seed == n || seed == n+2)
    let (cap,inner) ← Grid.readLoop seed dst site [init,loop]
    let ⟨.Let key (.Binary .Mul (.Copy counter) (.Copy scale)),s,_⟩ :: nested := inner | none
    guard (s == site+5 && key == dst+3 && counter == dst && scale == n+3)
    let (acc,nested) ← match nested with
      | ⟨.Let sum (.Binary .Add (.Copy parent) (.Copy w)),t,_⟩ :: tail => do
        guard (sum == dst+4 && t == site+6 && parent == index && w == key)
        pure (true,tail)
      | _ => pure (false,nested)
    let body ← readCode n fuel (key+acc.toNat) (dst+4+acc.toNat) (site+6+acc.toNat) nested
    let more ← readCode n fuel index (dst+4+acc.toNat+body.slots) (site+6+acc.toNat+body.sites) rest
    return .loop (seed == n+2) cap acc body more
  | _,_,_,_,_ => none

private inductive Chunk where
  | call | loop (acc : Bool)

private def layout : Code → List Chunk
  | .done => []
  | .call _ more => .call :: layout more
  | .loop _ _ acc body more => .loop acc :: (layout body ++ layout more)

-- Temporary numbers, z shadows and loop ordinals advance independently.
private def localsOK : List Chunk → Nat → Nat → Nat → List Schema.LocalDecl → Bool
  | [],_,_,_,[] => true
  | .call::ms,t,z,d,xs =>
    Grid.armLocals t z (xs.take 14) && localsOK ms (t+13) (z+1) d (xs.drop 14)
  | .loop acc::ms,t,z,d,⟨.Source n 0,.Int .Usize,false,true,_⟩ ::
      ⟨.Temp a,.Bool,false,false,_⟩ :: ⟨.Temp b,.Int .Usize,false,false,_⟩ ::
      ⟨.Source key 0,.Int .Usize,false,false,_⟩ :: xs =>
    let suffix := toString d
    n == "n" ++ suffix && a == t && b == t+1 &&
      (if acc then
        match xs with
        | ⟨.Source k 0,.Int .Usize,false,false,_⟩ :: tail =>
          key == "w" ++ suffix && k == "k" ++ suffix && localsOK ms (t+2) z (d+1) tail
        | _ => false
      else key == "k" ++ suffix && localsOK ms (t+2) z (d+1) xs)
  | _,_,_,_,_ => false

private def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] && fill.decreases.isEmpty)
  let n := fill.params.length - 4
  let [⟨i,.Value⟩,⟨x,.Value⟩,⟨j,.Value⟩,⟨scale,.Value⟩] := fill.params.drop n | none
  guard (i == n && x == n+1 && j == n+2 && scale == n+3)
  guard ((fill.params.take n).zipIdx.all fun
    | (⟨a,.RefMut⟩,b) => a == b
    | _ => false)
  let ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "x" 0,.Int .U8,false,false,_⟩ ::
      ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "scale" 0,.Int .Usize,false,false,_⟩ :: locals := fill.locals.drop n | none
  let sizes ← (fill.locals.take n).zipIdx.mapM Grid.root
  let [a,b,c] := fill.requires | none
  let l ← Multi.upper i [a]
  let m ← Multi.upper j [b]
  let maxScale ← Multi.upper scale [c]
  let posts ← fill.ensures.mapM (Grid.readPost sizes)
  let body ← fill.body
  let some ⟨.Return none,last,_⟩ := body.getLast? | none
  let code ← readCode n locals.length i (n+4) 0 body.dropLast
  guard (last == code.sites && localsOK (layout code) 0 0 0 locals)
  return ⟨sizes,l,m,maxScale,code,posts⟩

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

private def loop (n site seed scale : Nat) (op : Schema.BinOp)
    (body : List Schema.Stmt) : List Schema.Stmt :=
  [⟨.Let n (.Use (.Copy seed)),site,sp⟩,
   ⟨.While [⟨.Let (n+1) (.Binary .Gt (.Copy n) (.Const (.Int "0" .Usize))),site+2,sp⟩]
    (.Copy (n+1)) [⟨⟨.Binary .Le (lift n) ⟨.Int "3",.MathInt,sp⟩,.Bool,sp⟩,.Inline,sp⟩]
    [lift n] (⟨.Let (n+2) (.Binary .Sub (.Copy n) (.Const (.Int "1" .Usize))),site+3,sp⟩ ::
      ⟨.Assign ⟨n,[]⟩ (.Copy (n+2)),site+4,sp⟩ ::
      ⟨.Let (n+3) (.Binary op (.Copy n) (.Copy scale)),site+5,sp⟩ :: body) false,site+1,sp⟩]

private def span (dst site root i : Nat) : List Schema.Stmt :=
  [⟨.Let dst (.Binary .Add (.Copy i) (.Const (.Int "0" .Usize))),site,sp⟩,
   ⟨.Let (dst+1) (.Binary .Add (.Copy i) (.Const (.Int "1" .Usize))),site+1,sp⟩,
   ⟨.RangeCheck ⟨root,[]⟩ (.Copy dst) (.Copy (dst+1)) (dst+2) (dst+3),site+2,sp⟩]

private def attempt (dst site i z : Nat) : List Schema.Stmt :=
  let body := span (dst+2) (site+2) 0 i ++ span (dst+6) (site+5) 1 i ++
    span (dst+10) (site+8) 2 i ++
    [⟨.Call none (.Fn 5) [.Mut ⟨0,[.Range (dst+4) (dst+5)]⟩,
      .Shared ⟨1,[.Range (dst+8) (dst+9)]⟩,.Mut ⟨2,[.Range (dst+12) (dst+13)]⟩,
      .Value (.Move z)] [],site+11,sp⟩]
  [⟨.Call (some dst) (.Fn 8) [.Value (.Copy 4)] [],site,sp⟩,
   ⟨.Switch (.Move dst) [⟨.Bind 1 [some (dst+1)],body⟩,⟨.None,[]⟩],site+1,sp⟩]

private def g : Forest.Call := ⟨⟨0,0,1⟩,⟨1,0,1⟩,⟨2,0,1⟩⟩

private def code : Code :=
  .loop false 3 false (.loop true 3 false (.call g .done) (.call g .done)) (.call g .done)

-- At the three successive calls the index must be k1, k0, then i.
private def sample (seed scale inner outer top z site : Nat) :=
  loop 7 0 3 6 .Mul (loop 11 6 seed scale .Mul (attempt 15 12 inner 16) ++
    attempt 29 24 outer z) ++ attempt 43 site top 44

private def parse := readCode 3 50 3 7 0

private def carried (op : Schema.BinOp) (parent product site : Nat) :=
  loop 7 0 3 6 .Mul (loop 11 6 5 6 .Mul
    (⟨.Let 15 (.Binary op (.Copy parent) (.Copy product)),site,sp⟩ :: attempt 16 13 15 17))

theorem sum_source :
    parse (carried .Add 10 14 12) = some
      (.loop false 3 false (.loop true 3 true (.call g .done) .done) .done) ∧
    parse (carried .Add 3 14 12) = none ∧ parse (carried .Add 10 11 12) = none ∧
    parse (carried .Add 10 14 11) = none ∧ parse (carried .AddWrap 10 14 12) = none := by
  decide +kernel

theorem indices :
    parse (sample 5 6 14 10 3 30 36) = some code ∧
    parse (sample 6 6 14 10 3 30 36) = none ∧ parse (sample 5 5 14 10 3 30 36) = none ∧
    parse (sample 5 6 10 10 3 30 36) = none ∧ parse (sample 5 6 14 14 3 30 36) = none ∧
    parse (sample 5 6 14 10 10 30 36) = none ∧ parse (sample 5 6 14 10 3 16 36) = none ∧
    parse (sample 5 6 14 10 3 30 24) = none ∧
    parse (loop 7 0 3 6 .MulWrap []) = none := by decide +kernel

theorem traversal :
    checks (sample 5 6 14 10 3 30 36) = code.checksAt 0 ∧
    checks (sample 5 6 14 10 3 30 24) ≠ code.checksAt 0 ∧
    (code.plans 3 7 0).map Prod.fst = [12,23,24,35,36,47] ∧
    (code.plans 3 7 0).map (·.2.dst) = [some 15,none,some 29,none,some 43,none] := by
  decide +kernel

private def layer (t d : Nat) : List Schema.LocalDecl :=
  [⟨.Source ("n" ++ toString d) 0,.Int .Usize,false,true,sp⟩,
   ⟨.Temp t,.Bool,false,false,sp⟩,⟨.Temp (t+1),.Int .Usize,false,false,sp⟩,
   ⟨.Source ("k" ++ toString d) 0,.Int .Usize,false,false,sp⟩]

private def allocation (t z : Nat) : List Schema.LocalDecl :=
  ⟨.Temp t,.Option (.Box (.Int .U8)),false,false,sp⟩ ::
  ⟨.Source "z" z,.Box (.Int .U8),false,false,sp⟩ ::
  (List.range 12).map fun i => ⟨.Temp (t+1+i),.Int .Usize,false,false,sp⟩

private def locals (loopId tmp box : Nat) :=
  localsOK (layout code) 0 0 0 (layer 0 0 ++ layer 2 loopId ++
    allocation 4 0 ++ allocation tmp 1 ++ allocation 30 box)

theorem shadows :
    locals 1 17 2 = true ∧ locals 0 17 2 = false ∧ locals 1 18 2 = false ∧
    locals 1 17 1 = false := by decide +kernel

end Controls

end Makoto.S1.Interleave
