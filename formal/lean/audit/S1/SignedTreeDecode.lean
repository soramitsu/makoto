import SignedTreeEval
import GridDecode
import SignedSliceDecode

/-! Recover the counter depth and earlier signed operand of every operation.
Range operands must be the six checked casts, in loan order. -/
namespace Makoto.S1.SignedTree
open Windows
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def reference (q : Shape) (src : Nat) : Option Nat := do
  let i := if src < q.base then src-6 else q.factors.length+(src-q.start)
  guard (src == q.slot i)
  return i

def operation (q : Shape) (stmt : Schema.Stmt) (i : Nat) : Option Op := do
  let ⟨.Let dst rv,j,_⟩ := stmt | none
  guard (dst == q.start+i && j == 5*q.loops.length+i)
  match rv with
  | .Cast (.Copy src) .I64 false =>
    let k := (src-q.base)/3
    guard (src == q.base+3*k)
    return .count k
  | .Binary .Add (.Copy x) (.Copy y) => return .add (← reference q x) (← reference q y)
  | .Binary .Sub (.Copy x) (.Copy y) => return .sub (← reference q x) (← reference q y)
  | .Binary .Mul (.Copy x) (.Copy y) => return .mul (← reference q x) (← reference q y)
  | .Binary .Div (.Copy x) (.Copy y) => return .div (← reference q x) (← reference q y)
  | .Binary .Rem (.Copy x) (.Copy y) => return .rem (← reference q x) (← reference q y)
  | _ => none

def conversion (q : Shape) (stmt : Schema.Stmt) (i : Nat) : Option Nat := do
  let ⟨.Let dst (.Cast (.Copy src) .Usize false),j,_⟩ := stmt | none
  guard (dst == q.first+i && j == 5*q.loops.length+q.ops.length+i)
  reference q src

def window (q : Shape) (i : Nat) : Schema.Stmt → Bool
  | ⟨.RangeCheck ⟨r,[]⟩ (.Copy x) (.Copy y) a b,j,_⟩ =>
    r == i && x == q.first+2*i && y == q.first+2*i+1 && a == q.dst+2+2*i &&
      b == q.dst+3+2*i && j == q.site+2+i
  | _ => false

def tail (q : Shape) : List Schema.Stmt → Bool
  | [⟨.Call (some opt) (.Fn 8) [.Value (.Copy 4)] [],a,_⟩,
     ⟨.Switch (.Move test) [⟨.Bind 1 [some z],[p,r,t,⟨.Call none (.Fn 5)
       [.Mut ⟨0,[.Range aa ab]⟩,.Shared ⟨1,[.Range ba bb]⟩,.Mut ⟨2,[.Range ca cb]⟩,
        .Value (.Move owner)] [],c,_⟩]⟩,⟨.None,[]⟩],b,_⟩] =>
    a == q.site && b == q.site+1 && c == q.site+5 &&
    opt == q.dst && test == opt && z == opt+1 && owner == z &&
    window q 0 p && window q 1 r && window q 2 t &&
    aa == q.dst+2 && ab == q.dst+3 && ba == q.dst+4 && bb == q.dst+5 &&
    ca == q.dst+6 && cb == q.dst+7
  | _ => false

def readLoops (q : Shape) (d : Nat) (body : List Schema.Stmt) :
    Nat → Option (List Bool × List Schema.Stmt)
  | 0 => none
  | fuel+1 => do
    let [⟨.Let _ (.Use (.Copy seed)),_,_⟩,_] := body | return ([],body)
    let flag := seed == 5
    let (n,inner) ← Grid.readLoop (if flag then 5 else 3) (q.base+3*d) (5*d) body
    guard (n == SignedTree.seed flag q.u q.v)
    let (flags,rest) ← readLoops q (d+1) inner fuel
    return (flag::flags,rest)

def limits : Nat → List Schema.Clause → Option (List SignedSlice.Bounds)
  | _,[] => some []
  | i,a::b::rest => do return (← SignedSlice.limits i a b)::(← limits (i+1) rest)
  | _,_ => none

def vars (q : Shape) (ls : List Schema.LocalDecl) : Bool :=
  ls.length == q.dst+8 &&
  (match ls.drop 3 with
  | ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
    ⟨.Source "x" 0,.Int .U8,false,false,_⟩ ::
    ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ :: _ => true
  | _ => false) &&
  ((ls.drop 6).take q.factors.length).zipIdx.all (fun
    | (⟨.Source name 0,.Int .I64,false,false,_⟩,i) => name == "c" ++ toString i
    | _ => false) &&
  (List.range q.loops.length).all (fun i =>
    match ls.drop (q.base+3*i) with
    | ⟨.Source name 0,.Int .Usize,false,true,_⟩ ::
      ⟨.Temp j,.Bool,false,false,_⟩ :: ⟨.Temp k,.Int .Usize,false,false,_⟩ :: _ =>
      name == "n" ++ toString i && j == 2*i && k == 2*i+1
    | _ => false) &&
  ((ls.drop q.start).take q.ops.length).zipIdx.all (fun
    | (⟨.Source name 0,.Int .I64,false,false,_⟩,i) => name == "a" ++ toString i
    | _ => false) &&
  ((ls.drop q.first).take 6).zipIdx.all (fun
    | (⟨.Source name 0,.Int .Usize,false,false,_⟩,i) => name == "k" ++ toString i
    | _ => false) &&
  match ls.drop q.dst with
  | ⟨.Temp j,.Option (.Box (.Int .U8)),false,false,_⟩ ::
    ⟨.Source "z" 0,.Box (.Int .U8),false,false,_⟩ :: rest =>
    j == 2*q.loops.length && rest.zipIdx.all fun
      | (⟨.Temp k,.Int .Usize,false,false,_⟩,i) => k == j+1+i
      | _ => false
  | _ => false

private def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] &&
    fill.decreases.isEmpty && fill.ensures.isEmpty)
  let [n0,n1,n2] ← (fill.locals.take 3).zipIdx.mapM Grid.root | none
  let a::b::rest := fill.requires | none
  let u ← Multi.upper 3 [a]
  let v ← Multi.upper 5 [b]
  let factors ← limits 6 rest
  let initial : Shape := ⟨n0,n1,n2,u,v,[],factors,[],⟨0,0,0,0,0,0⟩⟩
  guard (fill.params.length == initial.base && fill.params.zipIdx.all fun
    | (⟨i,.RefMut⟩,j) => i == j && i < 3
    | (⟨i,.Value⟩,j) => i == j && i ≥ 3
    | _ => false)
  let body ← fill.body
  let some ⟨.Return none,last,_⟩ := body.getLast? | none
  let (loops,xs) ← readLoops initial 0 body.dropLast fill.locals.length
  let q := {initial with loops}
  let ops ← (xs.take (xs.length-8)).zipIdx.mapM (fun (s,i) => operation q s i)
  let q := {q with ops}
  let [a,b,d,e,f,g] ← ((xs.drop ops.length).take 6).zipIdx.mapM
    (fun (s,i) => conversion q s i) | none
  let q := {q with ends := ⟨a,b,d,e,f,g⟩}
  guard (tail q (xs.drop (ops.length+6)) && last == q.site+6 && vars q fill.locals)
  return q

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7 && p.fns.length == 9)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Chain.signature (← p.fns[5]?) &&
    Bridge.unitEntry (← p.fns[7]?) && Cross.allocator (← p.fns[8]?))
  caller (← p.fns[6]?)

private def Accept (p : Schema.Program) (q : Shape) :=
  q.Bounded ∧ Connected q p ∧ Chain.putBody ((p.fns[5]?).bind (·.body)) = true

private instance (p : Schema.Program) (q : Shape) : Decidable (Accept p q) := by
  unfold Accept Connected
  infer_instance

def interpret (p : Schema.Program) : Option Shape := do
  let q ← inspect p
  if Accept p q then some q else none

def decode (j : NativeProof.CoreJson.J) : Option Shape :=
  (Schema.decode j).bind interpret

private theorem checked {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    Accept p q := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
  split at ok
  · cases ok
    assumption
  contradiction

theorem helper_body {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    Chain.putBody ((p.fns[5]?).bind (·.body)) = true := (checked h).2.2

theorem projected {bytes : CoreBytes.Bytes} {q : Shape}
    (source : CoreBytes.Projected bytes decode q) :
    q.Bounded ∧ ∃ p, CoreBytes.Projected bytes Schema.decode p ∧
      interpret p = some q ∧ Connected q p := by
  obtain ⟨depth,j,raw,seen⟩ := source
  obtain ⟨p,read,h⟩ := Option.bind_eq_some_iff.mp seen
  exact ⟨(checked h).1,p,⟨depth,j,raw,read⟩,h,(checked h).2.1⟩

-- Recover the innermost statements and their two distinct operand tables
-- from an accepted function. The loop parser runs before either table.
def Shape.skeleton (q : Shape) : Shape := {q with loops := [],ops := [],ends := ⟨0,0,0,0,0,0⟩}

def Parsed (p : Schema.Program) (q : Shape) (xs : List Schema.Stmt) :=
  (∃ fill body, p.fns[6]? = some fill ∧ fill.body = some body ∧
    readLoops q.skeleton 0 body.dropLast fill.locals.length = some (q.loops,xs)) ∧
  (xs.take (xs.length-8)).zipIdx.mapM (fun (s,i) => operation q s i) = some q.ops ∧
  ((xs.drop q.ops.length).take 6).zipIdx.mapM (fun (s,i) => conversion q s i) =
    some [q.ends.a,q.ends.b,q.ends.d,q.ends.e,q.ends.f,q.ends.g] ∧
  tail q (xs.drop (q.ops.length+6)) = true

theorem parsed {p : Schema.Program} {q : Shape} (seen : interpret p = some q) :
    ∃ xs, Parsed p q xs := by
  obtain ⟨_,read,ok⟩ := Option.bind_eq_some_iff.mp seen
  split at ok
  · cases ok
    unfold inspect at read
    simp only [Bind.bind,Option.bind_eq_some_iff] at read
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,fill,site,seen⟩ := read
    unfold caller at seen
    simp only [Bind.bind,Option.bind_eq_some_iff] at seen
    obtain ⟨_,_,_,_,r⟩ := seen
    split at r
    · split at r
      · simp only [Option.bind_eq_some_iff] at r
        obtain ⟨_,_,_,_,_,_,_,_,body,source,t⟩ := r
        split at t
        · simp only [Option.bind_eq_some_iff] at t
          obtain ⟨⟨loops,xs⟩,spine,ops,code,ends,casts,u⟩ := t
          split at u
          · obtain ⟨_,check,out⟩ := Option.bind_eq_some_iff.mp u
            cases out
            have accept := check
            unfold guard at accept
            split at accept
            · rename_i good
              simp only [Bool.and_eq_true] at good
              exact ⟨xs,⟨fill,body,site,source,spine⟩,code,casts,good.1.1⟩
            contradiction
          contradiction
        contradiction
      contradiction
    contradiction
  contradiction

end Makoto.S1.SignedTree
