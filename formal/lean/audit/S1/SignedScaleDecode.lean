import SignedScaleSyntax
import FlowDecode
import Owned

/-! Parse the complete signed procedure. Exact site, operand,
assignment and rank matches exclude wrapping operators or changes to
which version of a counter or accumulator a statement reads. -/
namespace Makoto.S1.SignedScale
open Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def decimal (x : String) : Option Int := do
  match x.toList with
  | '-' :: digits =>
    let n ← Owned.decimal false (String.ofList digits)
    guard (n != 0)
    return -Int.ofNat n
  | _ => return Int.ofNat (← Owned.decimal false x)

private def locals : List Schema.LocalDecl → Bool
  | [⟨.Source "seed" 0,.Int .I64,false,false,_⟩,⟨.Source "factor" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "bias" 0,.Int .I64,false,false,_⟩,⟨.Source "n" 0,.Int .I64,false,true,_⟩,
     ⟨.Source "out" 0,.Int .I64,false,true,_⟩,⟨.Temp 0,.Bool,false,false,_⟩,
     ⟨.Temp 1,.Int .I64,false,false,_⟩,⟨.Temp 2,.Int .I64,false,false,_⟩,
     ⟨.Temp 3,.Int .I64,false,false,_⟩] => true
  | _ => false

private def slot : Schema.Spec → Option (Option Nat)
  | ⟨.Lift ⟨.Local r,.Int .I64,_⟩,.MathInt,_⟩ => some (some r)
  | ⟨.Lift ⟨.Result,.Int .I64,_⟩,.MathInt,_⟩ => some none
  | _ => none

private def limits (id : Option Nat) : Schema.Clause → Schema.Clause → Option (Int × Int)
  | ⟨⟨.Binary .Le ⟨.Int lo,.MathInt,_⟩ x,.Bool,_⟩,.Inline,_⟩,
    ⟨⟨.Binary .Le y ⟨.Int hi,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩ => do
    guard (slot x == some id && slot y == some id)
    return (← decimal lo,← decimal hi)
  | _,_ => none

private def window (cap : Int) : Schema.Spec → Option Int
  | ⟨.Binary .Mul ⟨.Binary .Sub ⟨.Int m,.MathInt,_⟩ n,.MathInt,_⟩
      ⟨.Int step,.MathInt,_⟩,.MathInt,_⟩ => do
    guard (slot n == some (some 3) && (← decimal m) == cap)
    decimal step
  | _ => none

private def rates (cap base top : Int) : List Schema.Clause → Option (Int × Int)
  | [a,b,
     ⟨⟨.Binary .Le ⟨.Binary .Sub ⟨.Int low,.MathInt,_⟩ decrease,.MathInt,_⟩ x,.Bool,_⟩,.Inline,_⟩,
     ⟨⟨.Binary .Le y ⟨.Binary .Add ⟨.Int high,.MathInt,_⟩ increase,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩] => do
    guard (limits (some 3) a b == some (0,cap))
    guard (slot x == some (some 4) && slot y == some (some 4))
    guard ((← decimal low) == base && (← decimal high) == top)
    return (← window cap decrease,← window cap increase)
  | _ => none

private def body : List Schema.Stmt → Bool
  | [⟨.Let 6 (.Binary .Mul (.Copy 3) (.Copy 1)),4,_⟩,
     ⟨.Let 7 (.Binary .Add (.Copy 6) (.Copy 4)),5,_⟩,
     ⟨.Assign ⟨4,[]⟩ (.Copy 7),6,_⟩,
     ⟨.Let 8 (.Binary .Sub (.Copy 3) (.Const (.Int "1" .I64))),7,_⟩,
     ⟨.Assign ⟨3,[]⟩ (.Copy 8),8,_⟩] => true
  | _ => false

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 6 && p.fns.length == 7)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Bridge.unitEntry (← p.fns[6]?))
  let f ← p.fns[5]?
  guard (f.name.modName == "main" && f.name.name == "scale" && !f.isPublic && !f.test &&
    !f.inlineAlways && !f.clearRegisters && !f.mayDiverge && f.contractCases.isEmpty &&
    f.traitContract.isNone && f.intrinsic.isNone && f.effects.isEmpty && f.decreases.isEmpty)
  let .Int .I64 := f.ret | none
  let [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩] := f.params | none
  guard (locals f.locals)
  let [x,y,z,w,v,u] := f.requires | none
  let (zero,cap) ← limits (some 0) x y
  guard (zero == 0)
  let (lo,hi) ← limits (some 1) z w
  let (base,top) ← limits (some 2) v u
  let [a,b] := f.ensures | none
  let (low,high) ← limits none a b
  let some [⟨.Let 3 (.Use (.Copy 0)),0,_⟩,⟨.Let 4 (.Use (.Copy 2)),1,_⟩,
      ⟨.While [⟨.Let 5 (.Binary .Gt (.Copy 3) (.Const (.Int "0" .I64))),3,_⟩]
        (.Copy 5) clauses [rank] code false,2,_⟩,
      ⟨.Return (some (.Copy 4)),9,_⟩] := f.body | none
  guard (slot rank == some (some 3) && body code)
  let (fall,rise) ← rates cap base top clauses
  return ⟨cap,lo,hi,base,top,fall,rise,low,high⟩

def interpret (p : Schema.Program) : Option Shape := do
  let q ← inspect p
  if q.Bounded then some q else none

def decode (j : NativeProof.CoreJson.J) : Option Shape :=
  (Schema.decode j).bind interpret

theorem projected {bytes : CoreBytes.Bytes} {q : Shape}
    (source : CoreBytes.Projected bytes decode q) :
    q.Bounded ∧ ∃ p, CoreBytes.Projected bytes Schema.decode p ∧ interpret p = some q := by
  obtain ⟨depth,j,raw,seen⟩ := source
  obtain ⟨p,checked,h⟩ := Option.bind_eq_some_iff.mp seen
  refine ⟨?_,p,⟨depth,j,raw,checked⟩,h⟩
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp h
  split at result
  · cases result
    assumption
  contradiction

end Makoto.S1.SignedScale
