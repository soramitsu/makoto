import CounterGraph
import CounterCode
import FlowDecode

/-! Decode scalar control from numeric Core operands. A fragment is
    consumed in source order while allocating fresh guard temporaries.
    Syntax fuel limits the reader only. -/
namespace Makoto.S1.Counter.Read
open Loans
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def shared (f : Schema.Func) (name : String) :=
  f.intrinsic.isNone && f.effects.isEmpty && !f.test && !f.isPublic && !f.inlineAlways && !f.clearRegisters &&
  !f.mayDiverge && f.decreases.isEmpty && f.contractCases.isEmpty && f.traitContract.isNone &&
  f.name.modName == "main" && f.name.name == name &&
  f.locals.all (fun l => !l.ghost) &&
  (match f.params with | [⟨0,.Value⟩,⟨1,.RefMut⟩] => true | _ => false)

def layout (f : Schema.Func) : List (Schema.Ty × Bool) := f.locals.map (fun l => (l.ty,l.isMutable))

def countType (f : Schema.Func) :=
  shared f "count" && f.requires.isEmpty &&
    match f.ret,layout f,f.ensures with
    | .Int .U16,(.Int .U8,false)::(.Array (.Struct 1) 2,false)::(.Int .U8,true)::
      (.Int .U16,true)::(.Bool,false)::(.Int .U8,false)::(.Int .U16,false)::rest,
      [⟨⟨.Binary .Eq ⟨.Lift ⟨.Result,.Int .U16,_⟩,.MathInt,_⟩
        ⟨.Lift ⟨.Local 0,.Int .U8,_⟩,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩] =>
      rest.all (fun l => decide (l = (.Bool,false)))
    | _,_,_ => false

def stepType (f : Schema.Func) :=
  shared f "step" &&
    match f.ret,layout f,f.requires,f.ensures with
    | .Int .U8,[(.Int .U8,false),(.Array (.Struct 1) 2,false),(.Int .U8,false)],
      [⟨⟨.Binary .Gt ⟨.Lift ⟨.Local 0,.Int .U8,_⟩,.MathInt,_⟩
        ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩],
      [⟨⟨.Binary .Eq ⟨.Lift ⟨.Result,.Int .U8,_⟩,.MathInt,_⟩
        ⟨.Binary .Sub ⟨.Lift ⟨.Local 0,.Int .U8,_⟩,.MathInt,_⟩
        ⟨.Int "1",.MathInt,_⟩,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩] => true
    | _,_,_,_ => false

def send : Schema.Stmt → Bool
  | ⟨.Call none (.Fn 8) [.Mut ⟨1,[]⟩] [],_,_⟩ => true
  | _ => false

def stepBody : List Schema.Stmt → Bool
  | [before,⟨.Let 2 (.Binary .Sub (.Copy 0) (.Const (.Int "1" .U8))),_,_⟩,
      ⟨.Return (some (.Copy 2)),_,_⟩] => send before
  | _ => false

def conservation : List Schema.Clause → Bool
  | [⟨⟨.Binary .Eq ⟨.Binary .Add
      ⟨.Lift ⟨.Local 3,.Int .U16,_⟩,.MathInt,_⟩
      ⟨.Lift ⟨.Local 2,.Int .U8,_⟩,.MathInt,_⟩,.MathInt,_⟩
      ⟨.Lift ⟨.Local 0,.Int .U8,_⟩,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩] => true
  | _ => false

def head (slot source : Nat) : Schema.Stmt → Bool
  | ⟨.Let i (.Binary .Gt (.Copy j) (.Const (.Int "0" .U8))),_,_⟩ => i == slot && j == source
  | _ => false

def loop (slot source : Nat) : Schema.Stmt → Option (List Schema.Stmt)
  | ⟨.While [test] (.Copy i) inv [⟨.Lift ⟨.Local j,.Int .U8,_⟩,.MathInt,_⟩] body false,_,_⟩ => do
    guard (head slot source test && i == slot && j == source && conservation inv)
    return body
  | _ => none

def window (slot : Nat) (stmt : Schema.Stmt) : Bool :=
  match loop slot 0 stmt with
  | some [test,⟨.If (.Copy i) [before,⟨.Break 0,_,_⟩] [⟨.Continue 1,_,_⟩],_,_⟩] =>
    head (slot+1) 2 test && i == slot+1 && send before
  | _ => false

def fragment : Nat → Nat → List Schema.Stmt → Option (Fragment × Nat)
  | 0,_,_ => none
  | _+1,k,[] => some (.done,k)
  | _+1,k,[⟨.Continue 0,_,_⟩] => some (.again,k)
  | n+1,k,test::⟨.If (.Copy i) yes no,_,_⟩::rest => do
    guard (i == k && head k 2 test)
    let (a,u) ← fragment n (k+1) yes
    let (b,v) ← fragment n u no
    let (c,w) ← fragment n v rest
    return (.choice a b c,w)
  | n+1,k,stmt::rest => do
    if send stmt then
      let (more,last) ← fragment n k rest
      return (.send more,last)
    guard (window k stmt)
    let (more,last) ← fragment n (k+2) rest
    return (.window more,last)

def parse (fuel slots : Nat) (ss : List Schema.Stmt) : Option Shape := do
  let (first,tail) ← match ss with
    | a::b::c::d::e::f::[] => do
      guard (send a)
      pure (true,[b,c,d,e,f])
    | _ => some (false,ss)
  let [⟨.Let 2 (.Use (.Copy 0)),_,_⟩,⟨.Let 3 (.Use (.Const (.Int "0" .U16))),_,_⟩,
    outer,last,⟨.Return (some (.Copy 3)),_,_⟩] := tail | none
  guard (send last)
  let ⟨.Call (some 5) (.Fn 10) [.Value (.Copy 2),.Mut ⟨1,[]⟩] [],_,_⟩ ::
      ⟨.Assign ⟨2,[]⟩ (.Copy 5),_,_⟩ ::
      ⟨.Let 6 (.Binary .Add (.Copy 3) (.Const (.Int "1" .U16))),_,_⟩ ::
      ⟨.Assign ⟨3,[]⟩ (.Copy 6),_,_⟩ :: rest ← loop 4 2 outer | none
  let (f,k) ← fragment fuel 7 rest
  guard (k = slots)
  return ⟨first,f⟩

def mainBody (f : Schema.Func) :=
  f.name.modName == "main" && f.name.name == "main" && !f.isPublic &&
  f.params.isEmpty && f.locals.isEmpty &&
  (match f.body with | some [⟨.Return none,_,_⟩] => true | _ => false)

def prelude (p : Schema.Program) :=
  p.entry == some 11 && p.fns.length == 12 && p.consts.isEmpty && p.lemmas.isEmpty &&
  p.examples.isEmpty && p.specFns.isEmpty && decide (p.fns.map Bridge.fullName).Nodup &&
  (List.range 5).all (fun i => (p.fns[i]?).any (Bridge.builtin i))

def supports (p : Schema.Program) (f g main : Schema.Func) :=
  prelude p && countType f && stepType g && g.body.any stepBody && mainBody main && linkedGraph p

def check (fuel : Nat) (p : Schema.Program) : Option Shape := do
  let f ← p.fns[9]?
  let g ← p.fns[10]?
  let main ← p.fns[11]?
  guard (supports p f g main)
  parse fuel f.locals.length (← f.body)

theorem decoded {fuel : Nat} {p : Schema.Program} {h : Shape} (ok : check fuel p = some h) :
    ∃ f g main body, p.fns[9]? = some f ∧ p.fns[10]? = some g ∧
      p.fns[11]? = some main ∧ f.body = some body ∧ supports p f g main = true ∧
      parse fuel f.locals.length body = some h := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨f,x,g,y,main,z,_,test,body,seen,found⟩ := ok
  exact ⟨_,_,_,_,x,y,z,seen,by simpa [guard] using test,found⟩

#print axioms decoded
end Makoto.S1.Counter.Read
