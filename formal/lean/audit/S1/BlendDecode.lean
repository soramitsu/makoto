import BlendDecodePlans
import ForestDecode
import GridDecode

/-! Recover loop coefficients from the actual multiplier operands and
signed input clauses. Repeated reads can refer to the same active root.
Both continuations use their enclosing index, including after a loop. -/
namespace Makoto.S1.Blend
open Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

-- Consume exactly two signed conversions, the product, the sum and a
-- checked conversion back to the index used by the rest of the body.
def readStep (n nf index dst site : Nat) :
    List Schema.Stmt → Option (Nat × List Schema.Stmt)
  | ⟨.Let a (.Cast (.Copy p) .I64 false),u,_⟩ ::
    ⟨.Let d (.Cast (.Copy r) .I64 false),v,_⟩ ::
    ⟨.Let w (.Binary .Mul (.Copy x) (.Copy c)),i,_⟩ ::
    ⟨.Let h (.Binary .Add (.Copy y) (.Copy z)),j,_⟩ ::
    ⟨.Let k (.Cast (.Copy t) .Usize false),l,_⟩ :: rest => do
    guard (u == site+5 && v == site+6 && i == site+7 && j == site+8 && l == site+9)
    guard (a == dst+3 && d == dst+4 && w == dst+5 && h == dst+6 && k == dst+7)
    guard (p == index && r == dst && x == d && n+3 ≤ c && c < n+3+nf)
    guard (y == a && z == w && t == h)
    return (c - (n+3),rest)
  | _ => none

theorem step_iff {n nf index dst site f : Nat} {ss rest : List Schema.Stmt} :
    readStep n nf index dst site ss = some (f,rest) ↔
    f < nf ∧ ∃ a b c d e, ss =
      ⟨.Let (dst+3) (.Cast (.Copy index) .I64 false),site+5,a⟩ ::
      ⟨.Let (dst+4) (.Cast (.Copy dst) .I64 false),site+6,b⟩ ::
      ⟨.Let (dst+5) (.Binary .Mul (.Copy (dst+4)) (.Copy (n+3+f))),site+7,c⟩ ::
      ⟨.Let (dst+6) (.Binary .Add (.Copy (dst+3)) (.Copy (dst+5))),site+8,d⟩ ::
      ⟨.Let (dst+7) (.Cast (.Copy (dst+6)) .Usize false),site+9,e⟩ :: rest := by
  constructor
  · intro ok
    unfold readStep at ok
    split at ok
    · obtain ⟨_,sa,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,sb,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,sc,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,sd,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      simp only [guard,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at sa sb sc sd
      split at sa <;> try contradiction
      split at sb <;> try contradiction
      split at sc <;> try contradiction
      split at sd <;> try contradiction
      rename_i sites slots sources args
      obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := sites
      obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := slots
      obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,lo⟩,hi⟩ := sources
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := args
      rw [Nat.add_sub_of_le lo]
      exact ⟨by omega,_,_,_,_,_,rfl⟩
    · contradiction
  rintro ⟨lt,a,b,c,d,e,rfl⟩
  simp [readStep,guard,lt]

-- Every nonempty node consumes at least one local declaration.
private def readCode (n nf : Nat) :
    Nat → Nat → Nat → Nat → List Schema.Stmt → Option Code
  | _,_,_,_,[] => some .done
  | fuel+1,index,dst,site,
      ⟨.Call (some opt) (.Fn 8) [.Value (.Copy x)] [],a,_⟩ ::
      ⟨.Switch (.Move test) [⟨.Bind 1 [some z],body⟩,⟨.None,[]⟩],b,_⟩ :: rest => do
    guard (a == site && b == site+1 && x == n+1 && opt == dst && test == opt && z == dst+1)
    let g ← Forest.readSite n index dst site body
    return .call g (← readCode n nf fuel index (dst+14) (site+12) rest)
  | fuel+1,index,dst,site,init@(⟨.Let _ (.Use (.Copy seed)),_,_⟩) :: loop :: rest => do
    guard (seed == n || seed == n+2)
    let (cap,inner) ← Grid.readLoop seed dst site [init,loop]
    let (f,nested) ← readStep n nf index dst site inner
    let body ← readCode n nf fuel (dst+7) (dst+8) (site+10) nested
    let more ← readCode n nf fuel index (dst+8+body.slots) (site+10+body.sites) rest
    return .loop (seed == n+2) cap f body more
  | fuel+1,index,dst,site,
      ⟨.Let sum (.Binary .Add (.Copy src) (.Const (.Int o .Usize))),i,_⟩ ::
      ⟨.BoundsCheck slot (.Copy a) ⟨r,[]⟩,j,_⟩ ::
      ⟨.Let value (.Load ⟨root,[.Index b]⟩),k,_⟩ ::
      ⟨.Let flag (.Binary .Lt (.Copy c) (.Const (.Int t .U8))),l,_⟩ ::
      ⟨.If (.Copy f) yes no,m,_⟩ :: rest => do
    guard (i == site && j == i+1 && k == i+2 && l == i+3 && m == i+4)
    guard (src == index && sum == dst && a == sum && slot == dst+1 && b == slot)
    guard (r == root && value == dst+2 && c == value && flag == dst+3 && f == flag)
    let y ← readCode n nf fuel index (dst+4) (site+5) yes
    let z ← readCode n nf fuel index (dst+4+y.slots) (site+5+y.sites) no
    let more ← readCode n nf fuel index (dst+4+y.slots+z.slots) (site+5+y.sites+z.sites) rest
    return .branch r (← Owned.decimal false o) (← Owned.decimal false t) y z more
  | _,_,_,_,_ => none

private inductive Chunk where
  | call | loop | guardByte

private def layout : Code → List Chunk
  | .done => []
  | .call _ more => .call :: layout more
  | .loop _ _ _ body more => .loop :: (layout body ++ layout more)
  | .branch _ _ _ y z more => .guardByte :: (layout y ++ layout z ++ layout more)

-- Temporary numbers, z shadows and loop ordinals advance independently.
private def localsOK : List Chunk → Nat → Nat → Nat → List Schema.LocalDecl → Bool
  | [],_,_,_,[] => true
  | .call::ms,t,z,d,xs =>
    Grid.armLocals t z (xs.take 14) && localsOK ms (t+13) (z+1) d (xs.drop 14)
  | .loop::ms,t,z,d,⟨.Source n 0,.Int .Usize,false,true,_⟩ ::
      ⟨.Temp i,.Bool,false,false,_⟩ :: ⟨.Temp j,.Int .Usize,false,false,_⟩ ::
      ⟨.Source a 0,.Int .I64,false,false,_⟩ :: ⟨.Source u 0,.Int .I64,false,false,_⟩ ::
      ⟨.Source w 0,.Int .I64,false,false,_⟩ :: ⟨.Source h 0,.Int .I64,false,false,_⟩ ::
      ⟨.Source k 0,.Int .Usize,false,false,_⟩ :: xs =>
    let suffix := toString d
    n == "n" ++ suffix && i == t && j == t+1 && a == "a" ++ suffix &&
      u == "d" ++ suffix && w == "w" ++ suffix && h == "h" ++ suffix &&
      k == "k" ++ suffix && localsOK ms (t+2) z (d+1) xs
  | .guardByte::ms,t,z,d,⟨.Temp i,.Int .Usize,false,false,_⟩ ::
      ⟨.Temp j,.Int .Usize,false,false,_⟩ :: ⟨.Temp k,.Int .U8,false,false,_⟩ ::
      ⟨.Temp l,.Bool,false,false,_⟩ :: xs =>
    i == t && j == t+1 && k == t+2 && l == t+3 && localsOK ms (t+4) z d xs
  | _,_,_,_,_ => false

private def decimal (x : String) : Option Int := do
  match x.toList with
  | '-' :: digits =>
    let n ← Owned.decimal false (String.ofList digits)
    guard (n != 0)
    return -Int.ofNat n
  | _ => return Int.ofNat (← Owned.decimal false x)

private def lower (i : Nat) : Schema.Clause → Option Nat
  | ⟨⟨.Binary .Le ⟨.Int v,.MathInt,_⟩ ⟨.Lift ⟨.Local j,.Int .Usize,_⟩,.MathInt,_⟩,
      .Bool,_⟩,.Inline,_⟩ => if i == j then Owned.decimal false v else none
  | _ => none

-- Success requires exactly one matched pair of limits per coefficient.
private def limits : Nat → List Schema.Clause → Option (List SignedSlice.Bounds)
  | _,[] => some []
  | i,⟨⟨.Binary .Le ⟨.Int lo,.MathInt,_⟩ ⟨.Lift ⟨.Local x,.Int .I64,_⟩,.MathInt,_⟩,
      .Bool,_⟩,.Inline,_⟩ ::
      ⟨⟨.Binary .Le ⟨.Lift ⟨.Local y,.Int .I64,_⟩,.MathInt,_⟩ ⟨.Int hi,.MathInt,_⟩,
      .Bool,_⟩,.Inline,_⟩ :: rest => do
    guard (x == i && y == i)
    return ⟨← decimal lo,← decimal hi⟩ :: (← limits (i+1) rest)
  | _,_ => none

private def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc] && fill.decreases.isEmpty)
  let a::b::c::bounds := fill.requires | none
  let nf := bounds.length / 2
  let n := fill.params.length - (3+nf)
  guard (fill.params.length == n+3+nf)
  guard (fill.params.zipIdx.all fun
    | (⟨loc,.RefMut⟩,i) => i < n && loc == i
    | (⟨loc,.Value⟩,i) => n ≤ i && loc == i
    | _ => false)
  let ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "x" 0,.Int .U8,false,false,_⟩ ::
      ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ ::
      args := fill.locals.drop n | none
  guard (nf ≤ args.length && (args.take nf).zipIdx.all fun
    | (⟨.Source name 0,.Int .I64,false,false,_⟩,i) => name == "c" ++ toString i
    | _ => false)
  let locals := args.drop nf
  let sizes ← (fill.locals.take n).zipIdx.mapM Grid.root
  let low ← lower n a
  let l ← Multi.upper n [b]
  let m ← Multi.upper (n+2) [c]
  let factors ← limits (n+3) bounds
  guard (factors.length == nf)
  let posts ← fill.ensures.mapM (Grid.readPost sizes)
  let body ← fill.body
  let some ⟨.Return none,last,_⟩ := body.getLast? | none
  let code ← readCode n nf locals.length n (n+3+nf) 0 body.dropLast
  guard (last == code.sites && localsOK (layout code) 0 0 0 locals)
  return ⟨sizes,l,m,low,factors,code,posts⟩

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

private def step (parent factor weight sum : Nat) (wrap : Bool) : List Schema.Stmt :=
  [⟨.Let 11 (.Cast (.Copy parent) .I64 false),5,sp⟩,
   ⟨.Let 12 (.Cast (.Copy 8) .I64 false),6,sp⟩,
   ⟨.Let 13 (.Binary .Mul (.Copy 12) (.Copy factor)),7,sp⟩,
   ⟨.Let 14 (.Binary .Add (.Copy 11) (.Copy weight)),8,sp⟩,
   ⟨.Let 15 (.Cast (.Copy sum) .Usize wrap),9,sp⟩]

private def multiplier (ss : List Schema.Stmt) := (readStep 3 2 3 8 0 ss).map Prod.fst

theorem checked_index :
    multiplier (step 3 6 13 14 false) = some 0 ∧
    multiplier (step 3 7 13 14 false) = some 1 ∧
    multiplier (step 3 5 13 14 false) = none ∧
    multiplier (step 3 8 13 14 false) = none ∧
    multiplier (step 5 6 13 14 false) = none ∧
    multiplier (step 3 6 12 14 false) = none ∧
    multiplier (step 3 6 13 13 false) = none ∧
    multiplier (step 3 6 13 14 true) = none := by
  decide +kernel

private def fork (i d r read : Nat) (body : List Schema.Stmt) : List Schema.Stmt :=
  [⟨.Let d (.Binary .Add (.Copy 3) (.Const (.Int "2" .Usize))),i,sp⟩,
   ⟨.BoundsCheck (d+1) (.Copy d) ⟨1,[]⟩,i+1,sp⟩,
   ⟨.Let (d+2) (.Load ⟨r,[.Index read]⟩),i+2,sp⟩,
   ⟨.Let (d+3) (.Binary .Lt (.Copy (d+2)) (.Const (.Int "17" .U8))),i+3,sp⟩,
   ⟨.If (.Copy (d+3)) body [],i+4,sp⟩]

private def parse (r read : Nat) := readCode 3 2 8 3 8 0 (fork 0 8 1 9 (fork 5 12 r read []))

theorem correlated_load :
    parse 1 13 = some (.branch 1 2 17 (.branch 1 2 17 .done .done .done) .done .done) ∧
    parse 1 9 = none ∧ parse 0 13 = none := by
  decide +kernel

end Controls
end Makoto.S1.Blend
