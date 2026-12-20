import FlowDecode
import Owned

/-! Recognize two complete Core tables for exclusive calls through sibling
fields or checked subranges. All literal arguments, stores and contracts
come from the typed tree. Bounds and disjointness of the windows remain
proof obligations, even when the endpoints are constants. -/
namespace Makoto.S1.Projection

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Fields where
  x : Nat
  y : Nat
  a : Nat
  b : Nat
  left : Nat
  right : Nat
  deriving DecidableEq

structure Ranges where
  i : Nat
  j : Nat
  x : Nat
  y : Nat
  n : Nat
  lo₁ : Nat
  hi₁ : Nat
  lo₂ : Nat
  hi₂ : Nat
  size : Nat
  deriving DecidableEq

inductive Shape where
  | fields (c : Fields)
  | ranges (c : Ranges)
  deriving DecidableEq

def Fields.Bounded (f : Fields) :=
  f.x < 2^32 ∧ f.y < 2^32 ∧ f.a < 2^32 ∧ f.b < 2^32 ∧ f.left < 2^32 ∧ f.right < 2^32

-- Usize is 64 bits. The length in the contract is a mathematical integer.
def Ranges.Bounded (r : Ranges) :=
  r.i < 2^64 ∧ r.j < 2^64 ∧ r.x < 2^8 ∧ r.y < 2^8 ∧ r.n ≤ 65535 ∧
  r.lo₁ < 2^64 ∧ r.hi₁ < 2^64 ∧ r.lo₂ < 2^64 ∧ r.hi₂ < 2^64

def Shape.Bounded : Shape → Prop
  | .fields f => f.Bounded
  | .ranges r => r.Bounded

instance (s : Shape) : Decidable s.Bounded := by
  cases s <;> simp only [Shape.Bounded,Fields.Bounded,Ranges.Bounded] <;> infer_instance

private def ordinary (name : String) (f : Schema.Func) : Bool :=
  f.name.modName == "main" && f.name.name == name && !f.isPublic && !f.test &&
  !f.inlineAlways && !f.clearRegisters && !f.mayDiverge && f.contractCases.isEmpty && f.traitContract.isNone &&
  f.intrinsic.isNone && f.decreases.isEmpty && f.effects.isEmpty &&
  match f.ret with | .Unit => true | _ => false

private def pairType : Schema.StructDef → Bool
  | ⟨⟨"main","Pair"⟩,[⟨"left",.Int .U32⟩,⟨"right",.Int .U32⟩],false,false,none,_⟩ => true
  | _ => false

private def wordPost (i : Nat) (project : Bool) (c : Schema.Clause) : Option Nat := do
  let ⟨⟨.Binary .Eq lhs ⟨.Int v,.Int .U32,_⟩,.Bool,_⟩,.Inline,_⟩ := c | none
  match project,lhs with
  | false,⟨.Local j,.Int .U32,_⟩
  | true,⟨.Field ⟨.Local 0,.Struct 0,_⟩ j,.Int .U32,_⟩ =>
    guard (i == j)
    Owned.decimal false v
  | _,_ => none

private def fieldCall : List Schema.Stmt → Bool
  | [⟨.Call none (.Fn 5) [.Mut ⟨0,[.Field 0]⟩,.Mut ⟨0,[.Field 1]⟩] [],0,_⟩,
     ⟨.Return none,1,_⟩] => true
  | _ => false

private def fields (put fill : Schema.Func) : Option Fields := do
  let [⟨.Source "a" 0,.Int .U32,false,false,_⟩,⟨.Source "b" 0,.Int .U32,false,false,_⟩] :=
    put.locals | none
  let [⟨.Source "p" 0,.Struct 0,false,false,_⟩] := fill.locals | none
  guard put.requires.isEmpty
  let [a,b] := put.ensures | none
  let [left,right] := fill.ensures | none
  let some [⟨.Assign ⟨0,[]⟩ (.Const (.Int x .U32)),0,_⟩,
            ⟨.Assign ⟨1,[]⟩ (.Const (.Int y .U32)),1,_⟩,⟨.Return none,2,_⟩] := put.body | none
  guard (fieldCall (← fill.body))
  return ⟨← Owned.decimal false x, ← Owned.decimal false y, ← wordPost 0 false a,
    ← wordPost 1 false b, ← wordPost 0 true left, ← wordPost 1 true right⟩

private def temps (xs : List Schema.LocalDecl) (count : Nat) : Bool :=
  xs.length == count && xs.zipIdx.all fun
    | (⟨.Temp i,.Int .Usize,false,false,_⟩,j) => i == j
    | _ => false

private def nonempty (i : Nat) : Schema.Clause → Bool
  | ⟨⟨.Binary .Gt ⟨.SeqLen ⟨.View ⟨.Local j,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,
       .MathInt,_⟩ ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩ => i == j
  | _ => false

private def lengthPost (n : Nat) : Schema.Clause → Option Nat
  | ⟨⟨.Binary .Eq ⟨.SeqLen ⟨.View ⟨.Local 0,.Array (.Int .U8) m,_⟩,.Seq (.Int .U8),_⟩,
       .MathInt,_⟩ ⟨.Int v,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩ =>
    if n == m then Owned.decimal false v else none
  | _ => none

-- Match each checked index against the matching slice and each range
-- against both temporaries from one check of the same array.
private def stores : List Schema.Stmt → Option (Nat × Nat × Nat × Nat)
  | [⟨.BoundsCheck 2 (.Const (.Int i .Usize)) ⟨0,[]⟩,0,_⟩,
     ⟨.Assign ⟨0,[.Index 2]⟩ (.Const (.Int x .U8)),1,_⟩,
     ⟨.BoundsCheck 3 (.Const (.Int j .Usize)) ⟨1,[]⟩,2,_⟩,
     ⟨.Assign ⟨1,[.Index 3]⟩ (.Const (.Int y .U8)),3,_⟩,⟨.Return none,4,_⟩] => do
    return (← Owned.decimal false i, ← Owned.decimal false j,
      ← Owned.decimal false x, ← Owned.decimal false y)
  | _ => none

private def windows : List Schema.Stmt → Option (Nat × Nat × Nat × Nat)
  | [⟨.RangeCheck ⟨0,[]⟩ (.Const (.Int a .Usize)) (.Const (.Int b .Usize)) 1 2,0,_⟩,
     ⟨.RangeCheck ⟨0,[]⟩ (.Const (.Int c .Usize)) (.Const (.Int d .Usize)) 3 4,1,_⟩,
     ⟨.Call none (.Fn 5) [.Mut ⟨0,[.Range 1 2]⟩,.Mut ⟨0,[.Range 3 4]⟩] [],2,_⟩,
     ⟨.Return none,3,_⟩] => do
    return (← Owned.decimal false a, ← Owned.decimal false b,
      ← Owned.decimal false c, ← Owned.decimal false d)
  | _ => none

private def ranges (put fill : Schema.Func) : Option Ranges := do
  let ⟨.Source "a" 0,.Slice (.Int .U8),false,false,_⟩ ::
      ⟨.Source "b" 0,.Slice (.Int .U8),false,false,_⟩ :: extra := put.locals | none
  let ⟨.Source "p" 0,.Array (.Int .U8) n,false,false,_⟩ :: rest := fill.locals | none
  guard (temps extra 2 && temps rest 4 && put.ensures.isEmpty)
  let [a,b] := put.requires | none
  guard (nonempty 0 a && nonempty 1 b)
  let [post] := fill.ensures | none
  let (i,j,x,y) ← stores (← put.body)
  let (lo₁,hi₁,lo₂,hi₂) ← windows (← fill.body)
  return ⟨i,j,x,y,n,lo₁,hi₁,lo₂,hi₂,← lengthPost n post⟩

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty && p.examples.isEmpty &&
    p.entry == some 7)
  let put ← p.fns[5]?
  let fill ← p.fns[6]?
  let main ← p.fns[7]?
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Bridge.unitEntry main)
  guard (ordinary "put" put && ordinary "fill" fill && fill.requires.isEmpty)
  let [⟨0,.RefMut⟩,⟨1,.RefMut⟩] := put.params | none
  let [⟨0,.RefMut⟩] := fill.params | none
  match p.types with
  | [.Struct defn] =>
    guard (pairType defn)
    return .fields (← fields put fill)
  | [] => return .ranges (← ranges put fill)
  | _ => none

def interpret (p : Schema.Program) : Option Shape := do
  let c ← inspect p
  if c.Bounded ∧ p.fns.length = 8 then some c else none

def decode (j : NativeProof.CoreJson.J) : Option Shape :=
  (Schema.decode j).bind interpret

theorem bounded {p : Schema.Program} {s : Shape} (h : interpret p = some s) : s.Bounded := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
  split at ok
  · rename_i checked
    cases ok
    exact checked.1
  · contradiction

theorem projected {raw : Windows.CoreBytes.Bytes} {s : Shape}
    (h : Windows.CoreBytes.Projected raw decode s) :
    ∃ p, Windows.CoreBytes.Projected raw Schema.decode p ∧ interpret p = some s ∧
      p.fns.length = 8 := by
  obtain ⟨depth,j,bytes,ok⟩ := h
  obtain ⟨p,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨p,⟨depth,j,bytes,seen⟩,done,?_⟩
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp done
  split at ok
  · rename_i checked
    exact checked.2
  · contradiction

namespace Controls

private def span : Schema.Span := ⟨0,0,1⟩

private def pair : Schema.StructDef :=
  ⟨⟨"main","Pair"⟩,[⟨"left",.Int .U32⟩,⟨"right",.Int .U32⟩],false,false,none,span⟩

private def call (j : Nat) (arg : Schema.Arg) :=
  fieldCall [⟨.Call none (.Fn j) [.Mut ⟨0,[.Field 0]⟩,arg] [],0,span⟩,
             ⟨.Return none,1,span⟩]

theorem siblings :
    pairType pair = true ∧ pairType {pair with copy := true} = false ∧
    pairType {pair with fields := pair.fields.reverse} = false ∧
    call 5 (.Mut ⟨0,[.Field 1]⟩) = true ∧ call 5 (.Mut ⟨0,[.Field 0]⟩) = false ∧
    call 5 (.Mut ⟨0,[]⟩) = false ∧ call 5 (.Shared ⟨0,[.Field 1]⟩) = false ∧
    call 6 (.Mut ⟨0,[.Field 1]⟩) = false := by decide +kernel

private def index (n : String) := Schema.Operand.Const (.Int n .Usize)

private def slices (root lo hi : Nat) (p : Schema.Place) :=
  windows [⟨.RangeCheck ⟨0,[]⟩ (index "0") (index "1") 1 2,0,span⟩,
           ⟨.RangeCheck ⟨root,[]⟩ (index "1") (index "2") lo hi,1,span⟩,
           ⟨.Call none (.Fn 5) [.Mut ⟨0,[.Range 1 2]⟩,.Mut p] [],2,span⟩,
           ⟨.Return none,3,span⟩]

private def writes (i : String) (root tmp site : Nat) :=
  stores [⟨.BoundsCheck 2 (index i) ⟨0,[]⟩,0,span⟩,
          ⟨.Assign ⟨0,[.Index 2]⟩ (.Const (.Int "3" .U8)),1,span⟩,
          ⟨.BoundsCheck 3 (index "0") ⟨root,[]⟩,site,span⟩,
          ⟨.Assign ⟨1,[.Index tmp]⟩ (.Const (.Int "7" .U8)),3,span⟩,
          ⟨.Return none,4,span⟩]

theorem provenance :
    slices 0 3 4 ⟨0,[.Range 3 4]⟩ = some (0,1,1,2) ∧
    slices 1 3 4 ⟨0,[.Range 3 4]⟩ = none ∧
    slices 0 2 4 ⟨0,[.Range 3 4]⟩ = none ∧
    slices 0 3 4 ⟨0,[.Range 1 4]⟩ = none ∧
    slices 0 3 4 ⟨0,[.Range 4 3]⟩ = none ∧
    slices 0 3 4 ⟨1,[.Range 3 4]⟩ = none ∧
    slices 0 3 4 ⟨0,[.Range 3 4,.Index 1]⟩ = none ∧
    writes "0" 1 3 2 = some (0,0,3,7) ∧ writes "00" 1 3 2 = none ∧
    writes "0" 0 3 2 = none ∧ writes "0" 1 2 2 = none ∧ writes "0" 1 3 1 = none := by
  decide +kernel

theorem limits :
    (Shape.fields ⟨2^32-1,0,0,0,0,0⟩).Bounded ∧
    ¬(Shape.fields ⟨0,0,0,0,2^32,0⟩).Bounded ∧
    (Shape.ranges ⟨0,0,255,0,65535,0,2,1,2,3⟩).Bounded ∧
    ¬(Shape.ranges ⟨0,0,256,0,3,0,1,1,2,3⟩).Bounded ∧
    ¬(Shape.ranges ⟨0,0,3,7,65536,0,1,1,2,3⟩).Bounded ∧
    ¬(Shape.ranges ⟨0,0,3,7,3,0,1,1,2^64,3⟩).Bounded := by decide +kernel

end Controls

end Makoto.S1.Projection
