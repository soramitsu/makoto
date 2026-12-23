import WovenSyntax
import GridDecode
import SignedSliceDecode

/-! Decode both counters, operand slots, range aliases, post-call load
and the guarded arm. Check both call bindings against the Core adapter. -/
namespace Makoto.S1.Woven
open Windows
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private def window (index site dst : Nat) : Schema.Stmt × Nat → Option Nat
  | (⟨.RangeCheck ⟨r,[]⟩ (.Copy i) (.Const (.Int high .Usize)) x y,s,_⟩,j) => do
    guard (r == j && i == index && x == ScatterMix.slots dst j && y == x+1 && s == site+2+j)
    Owned.decimal false high
  | _ => none

def readPair (n index site dst : Nat) : List Schema.Stmt → Option (List Nat)
  | [⟨.Call (some d) (.Fn 8) [.Value (.Copy x)] [],a,_⟩,
     ⟨.Switch (.Move scr) [⟨.Bind 1 [some z],yes⟩,⟨.None,[]⟩],b,_⟩] => do
    guard (d == dst && x == n+1 && a == site && scr == d && z == d+1 && b == site+1)
    let [⟨.Call none (.Fn 5) args [],s,_⟩] := yes.drop n | none
    guard (s == site+2+n && args.length == n+1)
    (yes.take n).zipIdx.mapM (window index site dst)
  | _ => none

def arithmetic (n : Nat) : List Schema.Stmt → Bool
  | [⟨.Let a (.Cast (.Copy x) .I64 false),10,_⟩,⟨.Let b (.Cast (.Copy y) .I64 false),11,_⟩,
     ⟨.Let d (.Binary .Sub (.Copy i) (.Copy j)),12,_⟩,
     ⟨.Let h (.Binary .Add (.Copy e) (.Copy c)),13,_⟩,
     ⟨.Let k (.Cast (.Copy v) .Usize false),14,_⟩,
     ⟨.Let m (.Cast (.Copy w) .Usize false),15,_⟩] =>
    a == n+10 && b == a+1 && d == a+2 && h == a+3 && k == a+4 && m == a+5 &&
    x == n+4 && y == n+7 && i == a && j == b && e == d && c == n+3 && v == h && w == c
  | _ => false

def fork (q : Shape) : List Schema.Stmt → Option Nat
  | [⟨.BoundsCheck key (.Copy k) ⟨1,[]⟩,a,_⟩,
     ⟨.Let byte (.Load ⟨1,[.Index i]⟩),b,_⟩,
     ⟨.Let f (.Binary .Lt (.Copy v) (.Const (.Int cap .U8))),c,_⟩,
     ⟨.If (.Copy t) yes [],d,_⟩] => do
    guard (key == q.flag && k == q.n+14 && byte == key+1 && i == key && f == key+2 &&
      v == byte && t == f && a == 19+q.n && b == a+1 && c == a+2 && d == a+3)
    guard ((← readPair q.n (q.n+15) (23+q.n) q.second yes) == q.ends)
    Owned.decimal false cap
  | _ => none

private def temps (t n z : Nat) : List Schema.LocalDecl → Bool
  | ⟨.Temp j,.Option (.Box (.Int .U8)),false,false,_⟩ ::
    ⟨.Source "z" s,.Box (.Int .U8),false,false,_⟩ :: tail =>
    j == t && s == z && tail.length == 2*n && tail.zipIdx.all fun
      | (⟨.Temp k,.Int .Usize,false,false,_⟩,i) => k == j+1+i
      | _ => false
  | _ => false

def locals (n : Nat) : List Schema.LocalDecl → Bool
  | ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ :: ⟨.Source "x" 0,.Int .U8,false,false,_⟩ ::
    ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ :: ⟨.Source "c" 0,.Int .I64,false,false,_⟩ ::
    ⟨.Source "n0" 0,.Int .Usize,false,true,_⟩ :: ⟨.Temp 0,.Bool,false,false,_⟩ ::
    ⟨.Temp 1,.Int .Usize,false,false,_⟩ :: ⟨.Source "n1" 0,.Int .Usize,false,true,_⟩ ::
    ⟨.Temp 2,.Bool,false,false,_⟩ :: ⟨.Temp 3,.Int .Usize,false,false,_⟩ ::
    ⟨.Source "a" 0,.Int .I64,false,false,_⟩ :: ⟨.Source "b" 0,.Int .I64,false,false,_⟩ ::
    ⟨.Source "d" 0,.Int .I64,false,false,_⟩ :: ⟨.Source "h" 0,.Int .I64,false,false,_⟩ ::
    ⟨.Source "k" 0,.Int .Usize,false,false,_⟩ :: ⟨.Source "m" 0,.Int .Usize,false,false,_⟩ :: tail =>
    temps 4 n 0 (tail.take (2+2*n)) && match tail.drop (2+2*n) with
    | ⟨.Temp a,.Int .Usize,false,false,_⟩ :: ⟨.Temp b,.Int .U8,false,false,_⟩ ::
      ⟨.Temp c,.Bool,false,false,_⟩ :: rest =>
      a == 5+2*n && b == a+1 && c == b+1 && temps (c+1) n 1 rest
    | _ => false
  | _ => false

def caller (fill : Schema.Func) : Option Shape := do
  let n := fill.params.length-4
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] &&
    fill.decreases.isEmpty && fill.ensures.isEmpty && fill.params.length == n+4 &&
    fill.params.zipIdx.all fun
      | (⟨i,.RefMut⟩,j) => i == j && i < n
      | (⟨i,.Value⟩,j) => i == j && i ≥ n
      | _ => false)
  let sizes ← (fill.locals.take n).zipIdx.mapM WideMix.root
  guard (sizes.length == n && locals n (fill.locals.drop n))
  let [a,b,l,h] := fill.requires | none
  let u ← Multi.upper n [a]
  let v ← Multi.upper (n+2) [b]
  let limits ← SignedSlice.limits (n+3) l h
  let [init,loop,⟨.Return none,last,_⟩] ← fill.body | none
  let (x,outer) ← Grid.readLoop n (n+4) 0 [init,loop]
  let (y,body) ← Grid.readLoop (n+2) (n+7) 5 outer
  guard (x == u && y == v && last == 26+2*n && arithmetic n (body.take 6))
  let ends ← readPair n (n+14) 16 (n+16) ((body.drop 6).take 2)
  let q : Shape := ⟨sizes,ends,u,v,limits.lo,limits.hi,0⟩
  return {q with threshold := ← fork q (body.drop 8)}

def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7 && p.fns.length == 9)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  let q ← caller (← p.fns[6]?)
  guard (WideMix.signature q.n (← p.fns[5]?) &&
    Bridge.unitEntry (← p.fns[7]?) && Cross.allocator (← p.fns[8]?))
  return q

def Checked (q : Shape) (p : Schema.Program) :=
  q.Bounded ∧ Connected q p ∧ WideMix.helperBody q.n ((p.fns[5]?).bind (·.body)) = true

instance (q : Shape) (p : Schema.Program) : Decidable (Checked q p) := by
  unfold Checked Connected
  infer_instance

def interpret (p : Schema.Program) : Option Shape := do
  let q ← inspect p
  if Checked q p then some q else none

def decode (j : NativeProof.CoreJson.J) := (Schema.decode j).bind interpret

theorem checked {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    inspect p = some q ∧ Checked q p := by
  obtain ⟨_,r,t⟩ := Option.bind_eq_some_iff.mp h
  split at t
  · cases t; exact ⟨r,by assumption⟩
  contradiction

theorem projected {bytes : CoreBytes.Bytes} {q : Shape}
    (source : CoreBytes.Projected bytes decode q) :
    q.Bounded ∧ ∃ p, CoreBytes.Projected bytes Schema.decode p ∧
      interpret p = some q ∧ Connected q p := by
  obtain ⟨depth,j,raw,seen⟩ := source
  obtain ⟨p,read,h⟩ := Option.bind_eq_some_iff.mp seen
  exact ⟨(checked h).2.1,p,⟨depth,j,raw,read⟩,h,(checked h).2.2.1⟩

end Makoto.S1.Woven
