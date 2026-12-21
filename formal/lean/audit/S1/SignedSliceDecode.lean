import SignedSliceSyntax
import FlowDecode
import Owned

/-! Read the formal slice, caller range, checked arithmetic and
postcondition index from one decoded table. Neither a wrapping cast
nor a range built from unchecked temporaries passes this projection. -/
namespace Makoto.S1.SignedSlice
open Windows
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private def decimal (x : String) : Option Int := do
  match x.toList with
  | '-' :: digits =>
    let n ← Owned.decimal false (String.ofList digits)
    guard (n != 0)
    return -Int.ofNat n
  | _ => return Int.ofNat (← Owned.decimal false x)

private def ordinary (name : String) (f : Schema.Func) : Bool :=
  f.name.modName == "main" && f.name.name == name && !f.isPublic && !f.test &&
  !f.inlineAlways && !f.clearRegisters && !f.mayDiverge && f.contractCases.isEmpty &&
  f.traitContract.isNone && f.intrinsic.isNone && f.decreases.isEmpty && f.effects.isEmpty &&
  match f.ret with | .Unit => true | _ => false

private def helper (f : Schema.Func) : Option (Nat × Nat) := do
  let [⟨0,.RefMut⟩] := f.params | none
  let [⟨.Source "p" 0,.Slice (.Int .U8),false,false,_⟩,
       ⟨.Temp 0,.Int .Usize,false,false,_⟩] := f.locals | none
  let [⟨⟨.Binary .Gt ⟨.SeqLen ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,
      .MathInt,_⟩ ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩] := f.requires | none
  let [⟨⟨.Binary .Eq ⟨.SeqIndex ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩
      ⟨.Int "0",.MathInt,_⟩,.Int .U8,_⟩ ⟨.Int o,.Int .U8,_⟩,.Bool,_⟩,.Inline,_⟩] := f.ensures | none
  let some [⟨.BoundsCheck 1 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,0,_⟩,
            ⟨.Assign ⟨0,[.Index 1]⟩ (.Const (.Int x .U8)),1,_⟩,⟨.Return none,2,_⟩] := f.body | none
  return (← Owned.decimal false x,← Owned.decimal false o)

private def locals : List Schema.LocalDecl → Option Nat
  | [⟨.Source "p" 0,.Array (.Int .U8) n,false,false,_⟩,
     ⟨.Source "start" 0,.Int .I64,false,false,_⟩,⟨.Source "step" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "delta" 0,.Int .I64,false,false,_⟩,⟨.Source "width" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "offset" 0,.Int .I64,false,false,_⟩,⟨.Source "lo" 0,.Int .I64,false,false,_⟩,
     ⟨.Source "hi" 0,.Int .I64,false,false,_⟩,⟨.Source "a" 0,.Int .Usize,false,false,_⟩,
     ⟨.Source "b" 0,.Int .Usize,false,false,_⟩,⟨.Temp 0,.Int .Usize,false,false,_⟩,
     ⟨.Temp 1,.Int .Usize,false,false,_⟩] => some n
  | _ => none

private def slot (i : Nat) : Schema.Spec → Bool
  | ⟨.Lift ⟨.Local j,.Int .I64,_⟩,.MathInt,_⟩ => i == j
  | _ => false

private def limits (i : Nat) : Schema.Clause → Schema.Clause → Option Bounds
  | ⟨⟨.Binary .Le ⟨.Int lo,.MathInt,_⟩ x,.Bool,_⟩,.Inline,_⟩,
    ⟨⟨.Binary .Le y ⟨.Int hi,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩ => do
    guard (slot i x && slot i y)
    return ⟨← decimal lo,← decimal hi⟩
  | _,_ => none

private def post (n expect : Nat) : List Schema.Clause → Bool
  | [⟨⟨.Binary .Eq ⟨.SeqLen ⟨.View ⟨.Local 0,.Array (.Int .U8) m,_⟩,.Seq (.Int .U8),_⟩,
       .MathInt,_⟩ ⟨.Int size,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩,
     ⟨⟨.Binary .Eq ⟨.SeqIndex ⟨.View ⟨.Local 0,.Array (.Int .U8) k,_⟩,.Seq (.Int .U8),_⟩
       ⟨.Binary .Add x ⟨.Binary .Mul i j,.MathInt,_⟩,.MathInt,_⟩,.Int .U8,_⟩
       ⟨.Int o,.Int .U8,_⟩,.Bool,_⟩,.Inline,_⟩] =>
    n == m && n == k && Owned.decimal false size == some n &&
    slot 1 x && slot 2 i && slot 3 j && Owned.decimal false o == some expect
  | _ => false

private def body : List Schema.Stmt → Bool
  | [⟨.Let 5 (.Binary .Mul (.Copy 2) (.Copy 3)),0,_⟩,
     ⟨.Let 6 (.Binary .Add (.Copy 1) (.Copy 5)),1,_⟩,
     ⟨.Let 7 (.Binary .Add (.Copy 6) (.Copy 4)),2,_⟩,
     ⟨.Let 8 (.Cast (.Copy 6) .Usize false),3,_⟩,⟨.Let 9 (.Cast (.Copy 7) .Usize false),4,_⟩,
     ⟨.RangeCheck ⟨0,[]⟩ (.Copy 8) (.Copy 9) 10 11,5,_⟩,
     ⟨.Call none (.Fn 5) [.Mut ⟨0,[.Range 10 11]⟩] [],6,_⟩,⟨.Return none,7,_⟩] => true
  | _ => false

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7 && p.fns.length == 8)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Bridge.unitEntry (← p.fns[7]?))
  let put ← p.fns[5]?
  let fill ← p.fns[6]?
  guard (ordinary "put" put && ordinary "fill" fill)
  let (v,o) ← helper put
  let [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩,⟨4,.Value⟩] := fill.params | none
  let n ← locals fill.locals
  let [a,b,c,d,e,f,g,h] := fill.requires | none
  guard (post n o fill.ensures && body (← fill.body))
  return ⟨n,v,o,← limits 1 a b,← limits 2 c d,← limits 3 e f,← limits 4 g h⟩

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

end Makoto.S1.SignedSlice
