import CrossSyntax
import ArrayPlan
import FlowDecode
import Owned

/-! Decode a complete mixed call in guarded, looping or recursive code.
Each endpoint must come from its own arithmetic result and checked
temporary pair. For a fallible allocation the match consumes the option,
and only the success arm can lend the slices and transfer the box. -/
namespace Makoto.S1.Cross
open Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def ordinary (name : String) (f : Schema.Func) : Bool :=
  f.name.modName == "main" && f.name.name == name && !f.isPublic && !f.test &&
  !f.inlineAlways && !f.clearRegisters && !f.mayDiverge && f.contractCases.isEmpty && f.traitContract.isNone &&
  f.intrinsic.isNone && match f.ret with | .Unit => true | _ => false

private def synthetic : Schema.Span → Bool
  | ⟨4294967295,0,0⟩ => true
  | _ => false

-- The success binder has Box<u8> type, whereas the original argument
-- has u8 type. The intrinsic contract compares their mathematical views.
private def allocPost : Schema.Clause → Bool
  | ⟨⟨.Match ⟨.Result,.Option (.Box (.Int .U8)),a⟩
      [⟨.Some (some ⟨0,"b",.Box (.Int .U8),none⟩),
        ⟨.Binary .Eq ⟨.Bound 0,.Box (.Int .U8),b⟩ ⟨.Local 0,.Int .U8,c⟩,.Bool,d⟩⟩,
       ⟨.None,⟨.Bool true,.Bool,e⟩⟩],.Bool,f⟩,.Intrinsic,g⟩ =>
    [a,b,c,d,e,f,g].all synthetic
  | _ => false

private def allocator : Schema.Func → Bool
  | ⟨⟨"@builtin","box_try_new<u8>"⟩,true,false,false,false,[],[⟨0,.Value⟩],
      .Option (.Box (.Int .U8)),[⟨.Source "x" 0,.Int .U8,false,false,a⟩],
      [],[post],none,[],[.Alloc],none,some (.Heap .BoxTryNew),false,b⟩ =>
    synthetic a && synthetic b && allocPost post
  | _ => false

private def need (i : Nat) : Schema.Clause → Bool
  | ⟨⟨.Binary .Gt ⟨.SeqLen ⟨.View ⟨.Local j,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,
       .MathInt,_⟩ ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩ => i == j
  | _ => false

private def store (temps : List Schema.LocalDecl) (body : List Schema.Stmt) :
    Option ArrayCall.Source := do
  match body with
  | [⟨.Assign ⟨0,[.Index 3]⟩ (.Copy 2),1,_⟩,⟨.Return none,2,_⟩] =>
    guard temps.isEmpty
    return .value 2
  | [⟨.BoundsCheck 4 (.Const (.Int idx .Usize)) ⟨1,[]⟩,1,_⟩,
     ⟨.Let 5 (.Load ⟨1,[.Index 4]⟩),2,_⟩,⟨.Assign ⟨0,[.Index 3]⟩ (.Copy 5),3,_⟩,
     ⟨.Return none,4,_⟩] =>
    let [⟨.Temp 1,.Int .Usize,false,false,_⟩,⟨.Temp 2,.Int .U8,false,false,_⟩] := temps | none
    return .get 1 (← Owned.decimal false idx)
  | _ => none

private def boxStore (temps : List Schema.LocalDecl) (body : List Schema.Stmt) :
    Option ArrayCall.Source := do
  match body with
  | [⟨.Assign ⟨0,[.Index 4]⟩ (.Copy 2),1,_⟩,
     ⟨.Drop ⟨3,[]⟩,2,_⟩,⟨.Return none,3,_⟩] =>
    guard temps.isEmpty
    return .drop 2 3
  | [⟨.Let 5 (.Unbox (.Move 3)),1,_⟩,
     ⟨.Assign ⟨0,[.Index 4]⟩ (.Copy 5),2,_⟩,⟨.Return none,3,_⟩] =>
    let [⟨.Temp 1,.Int .U8,false,false,_⟩] := temps | none
    return .take 3
  | _ => none

private def helper (put : Schema.Func) : Option (Nat × ArrayCall.Source) := do
  guard (ordinary "put" put && put.ensures.isEmpty && put.effects.isEmpty && put.decreases.isEmpty)
  let [a,b] := put.requires | none
  guard (need 0 a && need 1 b)
  let ⟨0,.RefMut⟩ :: ⟨1,.Ref⟩ :: ⟨2,.Value⟩ :: params := put.params | none
  let ⟨.Source "a" 0,.Slice (.Int .U8),false,false,_⟩ ::
      ⟨.Source "b" 0,.Slice (.Int .U8),false,false,_⟩ ::
      ⟨.Source "x" 0,.Int .U8,false,false,_⟩ :: locals := put.locals | none
  let ⟨.BoundsCheck k (.Const (.Int pos .Usize)) ⟨0,[]⟩,0,_⟩ :: rest ← put.body | none
  let n ← Owned.decimal false pos
  match params,locals,k with
  | [],⟨.Temp 0,.Int .Usize,false,false,_⟩ :: temps,3 => return (n,← store temps rest)
  | [⟨3,.Value⟩],⟨.Source "z" 0,.Box (.Int .U8),false,false,_⟩ ::
      ⟨.Temp 0,.Int .Usize,false,false,_⟩ :: temps,4 => return (n,← boxStore temps rest)
  | _,_,_ => none

private def post (n : Nat) : List Schema.Clause → Option Nat
  | [⟨⟨.Binary .Eq ⟨.SeqLen ⟨.View ⟨.Local 0,.Array (.Int .U8) m,_⟩,.Seq (.Int .U8),_⟩,
       .MathInt,_⟩ ⟨.Int v,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩] =>
    if n == m then Owned.decimal false v else none
  | _ => none

private def upper (i : Nat) : List Schema.Clause → Option Nat
  | [⟨⟨.Binary .Le ⟨.Lift ⟨.Local j,.Int .Usize,_⟩,.MathInt,_⟩
       ⟨.Int v,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩] =>
    if i == j then Owned.decimal false v else none
  | _ => none

private def rank (i : Nat) : List Schema.Spec → Bool
  | [⟨.Lift ⟨.Local j,.Int .Usize,_⟩,.MathInt,_⟩] => i == j
  | _ => false

private def args (boxed : Bool) (dst : Nat) : List Schema.Arg → Bool
  | .Mut ⟨0,[.Range l h]⟩ :: .Shared ⟨0,[.Range u v]⟩ :: .Value (.Copy 2) :: tail =>
    l == dst+1 && h == dst+2 && u == dst+4 && v == dst+5 &&
    match boxed,tail with
    | false,[] => true
    | true,[.Value (.Move z)] => z+1 == dst
    | _,_ => false
  | _ => false

private def windows (boxed : Bool) (index dst site : Nat) :
    List Schema.Stmt → Option (Nat × Nat × Nat)
  | [⟨.Let a (.Binary .Add (.Copy i) (.Const (.Int first .Usize))),s,_⟩,
     ⟨.RangeCheck ⟨0,[]⟩ (.Copy j) (.Copy b) d e,t,_⟩,
     ⟨.Let c (.Binary .Add (.Copy k) (.Const (.Int gap .Usize))),u,_⟩,
     ⟨.RangeCheck ⟨0,[]⟩ (.Copy f) (.Const (.Int hi .Usize)) g h,v,_⟩,
     ⟨.Call none (.Fn 5) xs [],w,_⟩] => do
    guard (s+4 == site && t+3 == site && u+2 == site && v+1 == site && w == site)
    guard (i == index && j == index && k == index && a == dst && b == dst &&
      d == dst+1 && e == dst+2 && c == dst+3 && f == c && g == dst+4 && h == dst+5)
    guard (args boxed dst xs)
    return (← Owned.decimal false first,← Owned.decimal false gap,← Owned.decimal false hi)
  | _ => none

private def success (dst site : Nat) : List Schema.Stmt → Option (List Schema.Stmt)
  | [⟨.Call (some opt) (.Fn 8) [.Value (.Copy 2)] [],a,_⟩,
     ⟨.Switch (.Move scrutinee) [⟨.Bind 1 [some z],body⟩,⟨.None,[]⟩],b,_⟩] => do
    guard (a+6 == site && b+5 == site && opt+2 == dst && scrutinee == opt && z+1 == dst)
    return body
  | _ => none

private def again (site : Nat) : Option Schema.Stmt → Bool
  | some ⟨.Call none (.Fn 6) [.Mut ⟨0,[]⟩,.Value (.Copy 4),.Value (.Copy 2)] [],j,_⟩ =>
    j == site+1
  | _ => false

private def localsOK (boxed : Bool) (t : Nat) (locals : List Schema.LocalDecl) : Bool :=
  let suffix := fun (start : Nat) (xs : List Schema.LocalDecl) =>
    xs.length == 6 && xs.zipIdx.all fun
    | (⟨.Temp j,.Int .Usize,false,false,_⟩,i) => j == start+i
    | _ => false
  if boxed then
    match locals with
    | ⟨.Temp j,.Option (.Box (.Int .U8)),false,false,_⟩ ::
      ⟨.Source "z" 0,.Box (.Int .U8),false,false,_⟩ :: rest =>
      j == t && suffix (t+1) rest
    | _ => false
  else suffix t locals

private def finish (q : Shape) (index t last : Nat) (locals : List Schema.LocalDecl)
    (code : List Schema.Stmt) : Option Shape := do
  guard (localsOK q.boxed t locals)
  let prefixBody ← match q.form with
    | .recur .. => do
      guard (again q.callSite code.getLast? && last == q.callSite+2)
      pure code.dropLast
    | _ => do
      guard (last == q.callSite+1)
      pure code
  let body ← if q.boxed then success q.dst q.callSite prefixBody else some prefixBody
  let (first,gap,hi) ← windows q.boxed index q.dst q.callSite body
  return {q with first,gap,hi}

private def caller (fill : Schema.Func) (pos : Nat) (src : ArrayCall.Source) : Option Shape := do
  guard (ordinary "fill" fill)
  let [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩] := fill.params | none
  let ⟨.Source "p" 0,.Array (.Int .U8) n,false,false,_⟩ ::
      ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "x" 0,.Int .U8,false,false,_⟩ :: locals := fill.locals | none
  let size ← post n fill.ensures
  let shape := fun form => Shape.mk n form 0 0 0 pos size src
  let some [⟨.Let 3 init,0,_⟩,⟨ctrl,1,_⟩,⟨.Return none,last,_⟩] := fill.body | none
  match init with
  | .Binary .Lt (.Copy 1) (.Const (.Int limit .Usize)) =>
    let ⟨.Temp 0,.Bool,false,false,_⟩ :: rest := locals | none
    let .If (.Copy 3) code [] := ctrl | none
    guard (fill.requires.isEmpty && fill.decreases.isEmpty)
    finish (shape (.branch (← Owned.decimal false limit))) 1 1 last rest code
  | .Use (.Copy 1) =>
    let ⟨.Source "n" 0,.Int .Usize,false,true,_⟩ :: ⟨.Temp 0,.Bool,false,false,_⟩ ::
        ⟨.Temp 1,.Int .Usize,false,false,_⟩ :: rest := locals | none
    let .While [⟨.Let 4 (.Binary .Gt (.Copy 3) (.Const (.Int "0" .Usize))),2,_⟩]
        (.Copy 4) invs measure body false := ctrl | none
    let ⟨.Let 5 (.Binary .Sub (.Copy 3) (.Const (.Int delta .Usize))),3,_⟩ ::
        ⟨.Assign ⟨3,[]⟩ (.Copy 5),4,_⟩ :: code := body | none
    guard (fill.decreases.isEmpty && rank 3 measure)
    let form := Dynamic.Form.loop (← upper 1 fill.requires) (← upper 3 invs) (← Owned.decimal false delta)
    finish (shape form) 3 2 last rest code
  | .Binary .Gt (.Copy 1) (.Const (.Int "0" .Usize)) =>
    let ⟨.Temp 0,.Bool,false,false,_⟩ :: ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ ::
        rest := locals | none
    let .If (.Copy 3) (⟨.Let 4 (.Binary .Sub (.Copy 1) (.Const (.Int delta .Usize))),2,_⟩ ::
        code) [] := ctrl | none
    guard (rank 1 fill.decreases)
    finish (shape (.recur (← upper 1 fill.requires) (← Owned.decimal false delta))) 4 1 last rest code
  | _ => none

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty &&
    p.lemmas.isEmpty && p.examples.isEmpty && p.entry == some 7)
  let put ← p.fns[5]?
  let fill ← p.fns[6]?
  let main ← p.fns[7]?
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Bridge.unitEntry main)
  let (pos,src) ← helper put
  let q ← caller fill pos src
  if q.boxed then guard (fill.effects == [.Alloc] && allocator (← p.fns[8]?))
  else guard fill.effects.isEmpty
  return q

-- Recover the actual call instructions independently of the decoding
-- checks and compare their bindings to the ordinary mixed-call adapter.
private def inner (p : Schema.Program) : Option (List Schema.Stmt) := do
  let fill ← p.fns[6]?
  let some [_,ctrl,_] := fill.body | none
  match ctrl.kind with
  | .If _ code [] | .While _ _ _ _ code _ => return code
  | _ => none

def Shape.putSite (p : Schema.Program) (q : Shape) : Option Schema.Stmt := do
  let code ← inner p
  let body ← if q.boxed then do
      let ctrl ← code.find? fun s => s.site+5 == q.callSite
      let .Switch _ [a,_] := ctrl.kind | none
      pure a.body
    else some code
  body.find? fun s => s.site == q.callSite

def Shape.recSite (p : Schema.Program) (q : Shape) : Option Schema.Stmt := do
  let .recur .. := q.form | none
  (← inner p).find? fun s => s.site == q.callSite+1

private def adapted (p : Schema.Program) (site : Option Schema.Stmt) :=
  site.bind fun s => Mixed.atCall p s

private def Checked (p : Schema.Program) (q : Shape) :=
  q.Bounded ∧ p.fns.length = (if q.boxed then 9 else 8) ∧
  adapted p (Shape.putSite p q) = some (q.arg q.dst).plan ∧
  adapted p (Shape.recSite p q) = (match q.form with | .recur .. => some recPlan | _ => none)

private instance (p : Schema.Program) (q : Shape) : Decidable (Checked p q) := by
  unfold Checked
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

theorem projected {raw : CoreBytes.Bytes} {q : Shape} (h : CoreBytes.Projected raw decode q) :
    ∃ p, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧
      p.fns.length = (if q.boxed then 9 else 8) := by
  obtain ⟨depth,j,bytes,ok⟩ := h
  obtain ⟨p,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨p,⟨depth,j,bytes,seen⟩,done,(checked done).2.1⟩

theorem connected {raw : CoreBytes.Bytes} {q : Shape} (h : CoreBytes.Projected raw decode q) :
    ∃ p stmt, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧
      Shape.putSite p q = some stmt ∧ Mixed.atCall p stmt = some (q.arg q.dst).plan ∧
      (∀ l d, q.form = .recur l d → ∃ s, Shape.recSite p q = some s ∧ Mixed.atCall p s = some recPlan) := by
  obtain ⟨p,seen,ok,_⟩ := projected h
  obtain ⟨_,_,put,againOk⟩ := checked ok
  obtain ⟨s,atSite,plan⟩ := Option.bind_eq_some_iff.mp put
  refine ⟨p,s,seen,ok,atSite,plan,?_⟩
  intro l d form
  rw [form] at againOk
  exact Option.bind_eq_some_iff.mp againOk

namespace Controls

private def built : Schema.Span := ⟨4294967295,0,0⟩

private def signature (id bound arg : Nat) (fallback : Bool) : Schema.Clause :=
  ⟨⟨.Match ⟨.Result,.Option (.Box (.Int .U8)),built⟩
      [⟨.Some (some ⟨id,"b",.Box (.Int .U8),none⟩),
        ⟨.Binary .Eq ⟨.Bound bound,.Box (.Int .U8),built⟩
          ⟨.Local arg,.Int .U8,built⟩,.Bool,built⟩⟩,
       ⟨.None,⟨.Bool fallback,.Bool,built⟩⟩],.Bool,built⟩,.Intrinsic,built⟩

private def boxFn : Schema.Func :=
  ⟨⟨"@builtin","box_try_new<u8>"⟩,true,false,false,false,[],[⟨0,.Value⟩],
    .Option (.Box (.Int .U8)),[⟨.Source "x" 0,.Int .U8,false,false,built⟩],
    [],[signature 0 0 0 true],none,[],[.Alloc],none,some (.Heap .BoxTryNew),false,built⟩

theorem allocator :
    Cross.allocator boxFn = true ∧
    Cross.allocator {boxFn with effects := []} = false ∧
    Cross.allocator {boxFn with intrinsic := some (.Heap .SharedTryNew)} = false ∧
    Cross.allocator {boxFn with ensures := []} = false ∧
    allocPost (signature 1 0 0 true) = false ∧ allocPost (signature 0 1 0 true) = false ∧
    allocPost (signature 0 0 1 true) = false ∧ allocPost (signature 0 0 0 false) = false := by
  decide +kernel

private def span : Schema.Span := ⟨0,0,1⟩

private def checkPair (step use low dst high : Nat) :=
  windows false 1 4 6
    [⟨.Let 4 (.Binary .Add (.Copy 1) (.Const (.Int "1" .Usize))),2,span⟩,
     ⟨.RangeCheck ⟨0,[]⟩ (.Copy 1) (.Copy use) 5 6,3,span⟩,
     ⟨.Let 7 (.Binary .Add (.Copy step) (.Const (.Int "1" .Usize))),4,span⟩,
     ⟨.RangeCheck ⟨0,[]⟩ (.Copy low) (.Const (.Int "4" .Usize)) dst 9,5,span⟩,
     ⟨.Call none (.Fn 5) [.Mut ⟨0,[.Range 5 6]⟩,.Shared ⟨0,[.Range 8 high]⟩,
          .Value (.Copy 2)] [],6,span⟩]

theorem paths :
    checkPair 1 4 7 8 9 = some (1,1,4) ∧
    checkPair 2 4 7 8 9 = none ∧ checkPair 1 7 7 8 9 = none ∧
    checkPair 1 4 4 8 9 = none ∧ checkPair 1 4 7 5 9 = none ∧
    checkPair 1 4 7 8 6 = none := by decide +kernel

private def attempt (scrutinee : Schema.Operand) (tag z : Nat) (failure : List Schema.Stmt) :=
  (success 6 8
    [⟨.Call (some 4) (.Fn 8) [.Value (.Copy 2)] [],2,span⟩,
     ⟨.Switch scrutinee [⟨.Bind tag [some z],[]⟩,⟨.None,failure⟩],3,span⟩]).isSome

private def pass (v : Schema.Operand) :=
  args true 6 [.Mut ⟨0,[.Range 7 8]⟩,.Shared ⟨0,[.Range 10 11]⟩,.Value (.Copy 2),.Value v]

private def take (v : Schema.Operand) :=
  boxStore [⟨.Temp 1,.Int .U8,false,false,span⟩]
    [⟨.Let 5 (.Unbox v),1,span⟩,⟨.Assign ⟨0,[.Index 4]⟩ (.Copy 5),2,span⟩,
     ⟨.Return none,3,span⟩]

theorem transfers :
    attempt (.Move 4) 1 5 [] = true ∧ attempt (.Copy 4) 1 5 [] = false ∧
    attempt (.Move 4) 0 5 [] = false ∧ attempt (.Move 4) 1 4 [] = false ∧
    attempt (.Move 4) 1 5 [⟨.Drop ⟨5,[]⟩,4,span⟩] = false ∧
    pass (.Move 5) = true ∧ pass (.Copy 5) = false ∧ pass (.Move 4) = false ∧
    take (.Move 3) = some (.take 3) ∧ take (.Copy 3) = none ∧ take (.Move 2) = none ∧
    boxStore [] [⟨.Assign ⟨0,[.Index 4]⟩ (.Copy 2),1,span⟩,
      ⟨.Drop ⟨2,[]⟩,2,span⟩,⟨.Return none,3,span⟩] = none := by decide +kernel

private def recur (root j x site : Nat) :=
  again 7 (some ⟨.Call none (.Fn 6)
    [.Mut ⟨root,[]⟩,.Value (.Copy j),.Value (.Copy x)] [],site,span⟩)

theorem countdown :
    recur 0 4 2 8 = true ∧ recur 1 4 2 8 = false ∧
    recur 0 1 2 8 = false ∧ recur 0 4 1 8 = false ∧ recur 0 4 2 7 = false ∧
    rank 3 [⟨.Lift ⟨.Local 1,.Int .Usize,span⟩,.MathInt,span⟩] = false := by decide +kernel

private def exampleShape : Shape := ⟨4,.branch 3,1,1,4,0,4,.value 2⟩

theorem limits :
    exampleShape.Bounded ∧ ¬({exampleShape with first := 2^64} : Shape).Bounded ∧
    ¬({exampleShape with gap := 2^64} : Shape).Bounded ∧
    ¬({exampleShape with hi := 2^64} : Shape).Bounded ∧
    ¬({exampleShape with pos := 2^64} : Shape).Bounded ∧
    ¬({exampleShape with source := .get 1 (2^64)} : Shape).Bounded ∧
    ¬({exampleShape with source := .take 2} : Shape).Bounded := by decide +kernel

end Controls

end Makoto.S1.Cross
