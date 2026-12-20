import DynamicSyntax
import FlowDecode
import Owned

/-! Decode six complete Core tables. The guard or countdown determines
which local selects the loan. For a slice, the helper contributes the
store position and the caller contributes the exclusive upper endpoint. -/
namespace Makoto.S1.Dynamic

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def ordinary (name : String) (f : Schema.Func) : Bool :=
  f.name.modName == "main" && f.name.name == name && !f.isPublic && !f.test &&
  !f.inlineAlways && !f.clearRegisters && !f.mayDiverge && f.contractCases.isEmpty && f.traitContract.isNone &&
  f.intrinsic.isNone && f.ensures.isEmpty && f.effects.isEmpty &&
  match f.ret with | .Unit => true | _ => false

private def nonempty : List Schema.Clause → Bool
  | [⟨⟨.Binary .Gt ⟨.SeqLen ⟨.View ⟨.Local 0,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,
       .MathInt,_⟩ ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩] => true
  | _ => false

-- None in the position slot identifies the scalar helper. The slice
-- helper must use its own checked slot, relative to its argument.
private def store (put : Schema.Func) : Option (Nat × Option Nat) := do
  let [⟨0,.RefMut⟩] := put.params | none
  guard put.decreases.isEmpty
  match put.locals with
  | [⟨.Source "x" 0,.Int .U8,false,false,_⟩] =>
    guard put.requires.isEmpty
    let some [⟨.Assign ⟨0,[]⟩ (.Const (.Int x .U8)),0,_⟩,⟨.Return none,1,_⟩] := put.body | none
    return (← Owned.decimal false x,none)
  | [⟨.Source "a" 0,.Slice (.Int .U8),false,false,_⟩,
     ⟨.Temp 0,.Int .Usize,false,false,_⟩] =>
    guard (nonempty put.requires)
    let some [⟨.BoundsCheck 1 (.Const (.Int pos .Usize)) ⟨0,[]⟩,0,_⟩,
              ⟨.Assign ⟨0,[.Index 1]⟩ (.Const (.Int x .U8)),1,_⟩,
              ⟨.Return none,2,_⟩] := put.body | none
    return (← Owned.decimal false x,some (← Owned.decimal false pos))
  | _ => none

-- Check the source of the dynamic index, the declared temporaries, and
-- the exact projections passed by the next statement to the same helper.
private def loan (pos : Option Nat) (index dst temp site : Nat)
    (locals : List Schema.LocalDecl) (check call : Schema.Stmt) : Option Mode := do
  guard (check.site == site && call.site == site + 1)
  let .Call none (.Fn 5) [.Mut ⟨0,[proj]⟩] [] := call.kind | none
  match pos with
  | none =>
    let [⟨.Temp t,.Int .Usize,false,false,_⟩] := locals | none
    let .BoundsCheck d (.Copy i) ⟨0,[]⟩ := check.kind | none
    let .Index j := proj | none
    guard (t == temp && i == index && d == dst && j == dst)
    return .element
  | some p =>
    let [⟨.Temp t,.Int .Usize,false,false,_⟩,⟨.Temp u,.Int .Usize,false,false,_⟩] := locals | none
    let .RangeCheck ⟨0,[]⟩ (.Copy i) (.Const (.Int hi .Usize)) a b := check.kind | none
    let .Range j k := proj | none
    guard (t == temp && u == temp + 1 && i == index && a == dst && b == dst + 1 &&
      j == a && k == b)
    return .slice (← Owned.decimal false hi) p

private def upper (i : Nat) : List Schema.Clause → Option Nat
  | [⟨⟨.Binary .Le ⟨.Lift ⟨.Local j,.Int .Usize,_⟩,.MathInt,_⟩
       ⟨.Int v,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩] =>
    if i == j then Owned.decimal false v else none
  | _ => none

private def rank (i : Nat) : List Schema.Spec → Bool
  | [⟨.Lift ⟨.Local j,.Int .Usize,_⟩,.MathInt,_⟩] => i == j
  | _ => false

private def again : Schema.Stmt → Bool
  | ⟨.Call none (.Fn 6) [.Mut ⟨0,[]⟩,.Value (.Copy 3)] [],5,_⟩ => true
  | _ => false

private def counter (localDecl : Schema.LocalDecl) : Bool :=
  !localDecl.ghost && localDecl.isMutable &&
    match localDecl.origin, localDecl.ty with
    | .Source "n" 0, .Int .Usize => true
    | _, _ => false

private def caller (fill : Schema.Func) (x : Nat) (pos : Option Nat) : Option Shape := do
  let [⟨0,.RefMut⟩,⟨1,.Value⟩] := fill.params | none
  let ⟨.Source "p" 0,.Array (.Int .U8) n,false,false,_⟩ ::
      ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ :: locals := fill.locals | none
  let some [⟨.Let 2 init,0,_⟩,⟨ctrl,1,_⟩,⟨.Return none,last,_⟩] := fill.body | none
  match init with
  | .Binary .Lt (.Copy 1) (.Const (.Int limit .Usize)) =>
    let ⟨.Temp 0,.Bool,false,false,_⟩ :: rest := locals | none
    let .If (.Copy 2) [check,call] [] := ctrl | none
    guard (last == 4 && fill.requires.isEmpty && fill.decreases.isEmpty)
    return ⟨n,x,← loan pos 1 3 1 2 rest check call,.branch (← Owned.decimal false limit)⟩
  | .Use (.Copy 1) =>
    let count :: ⟨.Temp 0,.Bool,false,false,_⟩ ::
        ⟨.Temp 1,.Int .Usize,false,false,_⟩ :: rest := locals | none
    guard (counter count)
    let .While [⟨.Let 3 (.Binary .Gt (.Copy 2) (.Const (.Int "0" .Usize))),2,_⟩]
        (.Copy 3) invs measure body false := ctrl | none
    let [⟨.Let 4 (.Binary .Sub (.Copy 2) (.Const (.Int delta .Usize))),3,_⟩,
         ⟨.Assign ⟨2,[]⟩ (.Copy 4),4,_⟩,check,call] := body | none
    guard (last == 7 && fill.decreases.isEmpty && rank 2 measure)
    return ⟨n,x,← loan pos 2 5 2 5 rest check call,
      .loop (← upper 1 fill.requires) (← upper 2 invs) (← Owned.decimal false delta)⟩
  | .Binary .Gt (.Copy 1) (.Const (.Int "0" .Usize)) =>
    let ⟨.Temp 0,.Bool,false,false,_⟩ :: ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ ::
        rest := locals | none
    let .If (.Copy 2) [⟨.Let 3 (.Binary .Sub (.Copy 1) (.Const (.Int delta .Usize))),2,_⟩,
        check,call,next] [] := ctrl | none
    guard (last == 6 && rank 1 fill.decreases && again next)
    return ⟨n,x,← loan pos 3 4 1 3 rest check call,
      .recur (← upper 1 fill.requires) (← Owned.decimal false delta)⟩
  | _ => none

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty &&
    p.lemmas.isEmpty && p.examples.isEmpty && p.entry == some 7)
  let put ← p.fns[5]?
  let fill ← p.fns[6]?
  let main ← p.fns[7]?
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Bridge.unitEntry main && ordinary "put" put && ordinary "fill" fill)
  let (x,pos) ← store put
  caller fill x pos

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

private def tmp (t : Nat) : Schema.LocalDecl := ⟨.Temp t,.Int .Usize,false,false,span⟩

private def element (index dst : Nat) (arg : Schema.Arg) :=
  loan none 2 5 2 5 [tmp 2] ⟨.BoundsCheck dst (.Copy index) ⟨0,[]⟩,5,span⟩
    ⟨.Call none (.Fn 5) [arg] [],6,span⟩

private def window (index root dst site : Nat) (proj : Schema.Proj) :=
  loan (some 0) 3 4 1 3 [tmp 1,tmp 2]
    ⟨.RangeCheck ⟨root,[]⟩ (.Copy index) (.Const (.Int "3" .Usize)) 4 dst,3,span⟩
    ⟨.Call none (.Fn 5) [.Mut ⟨0,[proj]⟩] [],site,span⟩

theorem provenance :
    element 2 5 (.Mut ⟨0,[.Index 5]⟩) = some .element ∧
    element 1 5 (.Mut ⟨0,[.Index 5]⟩) = none ∧
    element 2 4 (.Mut ⟨0,[.Index 4]⟩) = none ∧
    element 2 5 (.Mut ⟨0,[.Index 4]⟩) = none ∧
    element 2 5 (.Shared ⟨0,[.Index 5]⟩) = none ∧
    window 3 0 5 4 (.Range 4 5) = some (.slice 3 0) ∧
    window 1 0 5 4 (.Range 4 5) = none ∧
    window 3 1 5 4 (.Range 4 5) = none ∧
    window 3 0 4 4 (.Range 4 4) = none ∧
    window 3 0 5 3 (.Range 4 5) = none ∧
    window 3 0 5 4 (.Range 5 4) = none ∧
    window 3 0 5 4 (.Index 4) = none := by decide +kernel

private def measure (id : Nat) : Schema.Spec :=
  ⟨.Lift ⟨.Local id,.Int .Usize,span⟩,.MathInt,span⟩

private def recurse (p : Schema.Place) (i : Nat) :=
  again ⟨.Call none (.Fn 6) [.Mut p,.Value (.Copy i)] [],5,span⟩

theorem countdown :
    let count : Schema.LocalDecl := {
      origin := .Source "n" 0, ty := .Int .Usize, ghost := false, isMutable := true, span }
    counter count = true ∧ counter {count with ghost := true} = false ∧
    counter {count with isMutable := false} = false ∧
    counter {count with isMutable := false, ghost := true} = false ∧
    rank 2 [measure 2] = true ∧ rank 2 [measure 1] = false ∧
    rank 1 [measure 1,measure 3] = false ∧ rank 1 [] = false ∧
    recurse ⟨0,[]⟩ 3 = true ∧ recurse ⟨0,[]⟩ 1 = false ∧
    recurse ⟨0,[.Range 4 5]⟩ 3 = false := by decide +kernel

theorem limits :
    (Shape.mk 65535 255 (.slice (2^64-1) 0) (.loop 1 1 0)).Bounded ∧
    ¬(Shape.mk 65536 3 .element (.branch 1)).Bounded ∧
    ¬(Shape.mk 3 256 .element (.branch 1)).Bounded ∧
    ¬(Mode.slice (2^64) 0).Bounded ∧ ¬(Mode.slice 3 (2^64)).Bounded ∧
    ¬(Form.branch 0).Bounded ∧ ¬(Form.loop 3 0 1).Bounded ∧
    ¬(Form.loop 3 (2^64) 1).Bounded ∧ ¬(Form.recur (2^64) 1).Bounded ∧
    ¬(Form.recur 3 (2^64)).Bounded := by decide +kernel

end Controls

end Makoto.S1.Dynamic
