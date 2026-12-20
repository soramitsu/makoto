import MultiSyntax
import ArrayPlan
import FlowDecode
import Owned

/-! Decode a mandatory pair of checked, mutable element loans, followed by
arbitrary further calls and nested guards. Destinations and statement IDs
advance across both arms of a join even if its body is skipped at runtime. -/
namespace Makoto.S1.Multi
open Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private def ordinary (name : String) (f : Schema.Func) : Bool :=
  f.name.modName == "main" && f.name.name == name && !f.isPublic && !f.test &&
  !f.inlineAlways && !f.clearRegisters && !f.mayDiverge && f.contractCases.isEmpty && f.traitContract.isNone &&
  f.intrinsic.isNone && f.effects.isEmpty && match f.ret with | .Unit => true | _ => false

private def putBody : Option (List Schema.Stmt) → Bool
  | some [⟨.Assign ⟨0,[]⟩ (.Copy 1),0,_⟩,⟨.Assign ⟨1,[]⟩ (.Copy 2),1,_⟩,
          ⟨.Return none,2,_⟩] => true
  | _ => false

private def signature (f : Schema.Func) : Bool :=
  ordinary "put" f && f.requires.isEmpty && f.ensures.isEmpty && f.decreases.isEmpty &&
  match f.params,f.locals with
  | [⟨0,.RefMut⟩,⟨1,.RefMut⟩,⟨2,.Value⟩],
    [⟨.Source "a" 0,.Int .U8,false,false,_⟩,⟨.Source "b" 0,.Int .U8,false,false,_⟩,
     ⟨.Source "x" 0,.Int .U8,false,false,_⟩] => true
  | _,_ => false

private def post (root n : Nat) : Schema.Clause → Option Nat
  | ⟨⟨.Binary .Eq ⟨.SeqLen ⟨.View ⟨.Local i,.Array (.Int .U8) m,_⟩,.Seq (.Int .U8),_⟩,
       .MathInt,_⟩ ⟨.Int v,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩ =>
    if i == root && n == m then Owned.decimal false v else none
  | _ => none

private def upper (i : Nat) : List Schema.Clause → Option Nat
  | [⟨⟨.Binary .Le ⟨.Lift ⟨.Local j,.Int .Usize,_⟩,.MathInt,_⟩
       ⟨.Int v,.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩] =>
    if i == j then Owned.decimal false v else none
  | _ => none

private def rank (i : Nat) : List Schema.Spec → Bool
  | [⟨.Lift ⟨.Local j,.Int .Usize,_⟩,.MathInt,_⟩] => i == j
  | _ => false

private def first (index : Nat) : Schema.Operand → Option (Option Nat)
  | .Copy i => if i == index then some none else none
  | .Const (.Int val .Usize) => (Owned.decimal false val).map some
  | _ => none

-- Each nonempty node uses at least one fresh temporary, so the caller's
-- local count bounds recursion without imposing a fixed nesting limit.
private def readCode (index : Nat) :
    Nat → Nat → Nat → List Schema.Stmt → Option Code
  | _,_,_,[] => some .done
  | fuel+1,dst,site,
      ⟨.BoundsCheck a lhs ⟨p,[]⟩,j,_⟩ ::
      ⟨.BoundsCheck b (.Copy i) ⟨r,[]⟩,k,_⟩ ::
      ⟨.Call none (.Fn 5)
        [.Mut ⟨u,[.Index x]⟩,.Mut ⟨v,[.Index y]⟩,.Value (.Copy 3)] [],s,_⟩ :: rest => do
    guard (j == site && k == site+1 && s == site+2 && a == dst && b == dst+1)
    guard (i == index && ((p == 0 && r == 1) || (p == 1 && r == 0)))
    guard (u == p && v == r && x == a && y == b)
    return .call (p == 1) (← first index lhs) (← readCode index fuel (dst+2) (site+3) rest)
  | fuel+1,dst,site,
      ⟨.Let flag (.Binary .Lt (.Copy i) (.Const (.Int cap .Usize))),j,_⟩ ::
      ⟨.If (.Copy test) body [],k,_⟩ :: rest => do
    guard (j == site && k == site+1 && i == index && flag == dst && test == flag)
    let yes ← readCode index fuel (dst+1) (site+2) body
    let more ← readCode index fuel (dst+1+yes.temps) (site+2+yes.sites) rest
    return .guard (← Owned.decimal false cap) yes more
  | _,_,_,_ => none

private def tempFlags : Code → List Bool
  | .done => []
  | .call _ _ more => false :: false :: tempFlags more
  | .guard _ yes more => true :: (tempFlags yes ++ tempFlags more)

private def localsOK (t : Nat) (code : Code) (locals : List Schema.LocalDecl) : Bool :=
  let flags := tempFlags code
  flags.length == locals.length && (locals.zip flags).zipIdx.all fun
    | ((⟨.Temp j,.Bool,false,false,_⟩,true),i)
    | ((⟨.Temp j,.Int .Usize,false,false,_⟩,false),i) => j == t+i
    | _ => false

private def again (site : Nat) : Option Schema.Stmt → Bool
  | some ⟨.Call none (.Fn 6)
      [.Mut ⟨0,[]⟩,.Mut ⟨1,[]⟩,.Value (.Copy 5),.Value (.Copy 3)] [],s,_⟩ => s == site
  | _ => false

private def layout : Dynamic.Form → Nat × Nat × Nat × Nat
  | .branch .. => (2,5,2,1)
  | .loop .. => (4,7,5,2)
  | .recur .. => (5,6,3,1)

private def finish (q : Shape) (last : Nat) (locals : List Schema.LocalDecl)
    (stmts : List Schema.Stmt) : Option Shape := do
  let (index,dst,site,t) := layout q.form
  let recursive := match q.form with | .recur .. => true | _ => false
  let body := if recursive then stmts.dropLast else stmts
  let code ← readCode index locals.length dst site body
  let .call false none tail := code | none
  guard (localsOK t code locals)
  let next := site + code.sites
  guard (if recursive then again next stmts.getLast? && last == next+1 else last == next)
  return {q with tail}

private def caller (fill : Schema.Func) : Option Shape := do
  guard (ordinary "fill" fill)
  let [⟨0,.RefMut⟩,⟨1,.RefMut⟩,⟨2,.Value⟩,⟨3,.Value⟩] := fill.params | none
  let ⟨.Source "p" 0,.Array (.Int .U8) n,false,false,_⟩ ::
      ⟨.Source "q" 0,.Array (.Int .U8) m,false,false,_⟩ ::
      ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "x" 0,.Int .U8,false,false,_⟩ :: locals := fill.locals | none
  let [p,r] := fill.ensures | none
  let sizeP ← post 0 n p
  let sizeQ ← post 1 m r
  let shape := fun form => Shape.mk n m form .done sizeP sizeQ
  let some [⟨.Let 4 init,0,_⟩,⟨ctrl,1,_⟩,⟨.Return none,last,_⟩] := fill.body | none
  match init with
  | .Binary .Lt (.Copy 2) (.Const (.Int limit .Usize)) =>
    let ⟨.Temp 0,.Bool,false,false,_⟩ :: rest := locals | none
    let .If (.Copy 4) code [] := ctrl | none
    guard (fill.requires.isEmpty && fill.decreases.isEmpty)
    finish (shape (.branch (← Owned.decimal false limit))) last rest code
  | .Use (.Copy 2) =>
    let ⟨.Source "n" 0,.Int .Usize,false,true,_⟩ :: ⟨.Temp 0,.Bool,false,false,_⟩ ::
        ⟨.Temp 1,.Int .Usize,false,false,_⟩ :: rest := locals | none
    let .While [⟨.Let 5 (.Binary .Gt (.Copy 4) (.Const (.Int "0" .Usize))),2,_⟩]
        (.Copy 5) invs measure body false := ctrl | none
    let ⟨.Let 6 (.Binary .Sub (.Copy 4) (.Const (.Int delta .Usize))),3,_⟩ ::
        ⟨.Assign ⟨4,[]⟩ (.Copy 6),4,_⟩ :: code := body | none
    guard (fill.decreases.isEmpty && rank 4 measure)
    let form := Dynamic.Form.loop (← upper 2 fill.requires) (← upper 4 invs) (← Owned.decimal false delta)
    finish (shape form) last rest code
  | .Binary .Gt (.Copy 2) (.Const (.Int "0" .Usize)) =>
    let ⟨.Temp 0,.Bool,false,false,_⟩ :: ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ ::
        rest := locals | none
    let .If (.Copy 4) (⟨.Let 5 (.Binary .Sub (.Copy 2) (.Const (.Int delta .Usize))),2,_⟩ ::
        code) [] := ctrl | none
    guard (rank 2 fill.decreases)
    finish (shape (.recur (← upper 2 fill.requires) (← Owned.decimal false delta))) last rest code
  | _ => none

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (signature (← p.fns[5]?) && Bridge.unitEntry (← p.fns[7]?))
  caller (← p.fns[6]?)

-- Read actual calls independently of the projection checks. Keep their
-- site IDs and source order, including both sides of nested joins.
private def collect : Nat → List Schema.Stmt → List Schema.Stmt
  | 0,_ => []
  | fuel+1,body => body.flatMap fun s => match s.kind with
    | .Call .. => [s]
    | .If _ yes no => collect fuel yes ++ collect fuel no
    | .While head _ _ _ code _ => collect fuel head ++ collect fuel code
    | _ => []

def callSites (p : Schema.Program) : List Schema.Stmt :=
  match p.fns[6]? with
  | some f => collect (f.locals.length+1) (f.body.getD [])
  | none => []

def Code.calls : Code → Nat → Nat → List (Nat × Mixed.Plan)
  | .done,_,_ => []
  | .call rev _ more,dst,site =>
    (site+2,putPlan rev dst) :: more.calls (dst+2) (site+3)
  | .guard _ yes more,dst,site =>
    yes.calls (dst+1) (site+2) ++ more.calls (dst+1+yes.temps) (site+2+yes.sites)

def Shape.calls (q : Shape) : List (Nat × Mixed.Plan) :=
  let (_,dst,site,_) := layout q.form
  q.code.calls dst site ++ match q.form with
    | .recur .. => [(site+q.code.sites,recPlan)]
    | _ => []

def Connected (p : Schema.Program) (q : Shape) :=
  (callSites p).map (fun s => (s.site,Mixed.atCall p s)) =
    q.calls.map (fun c => (c.1,some c.2))

private def Checked (p : Schema.Program) (q : Shape) :=
  q.Bounded ∧ p.fns.length = 8 ∧ Connected p q ∧
    putBody ((p.fns[5]?).bind (·.body)) = true

private instance (p : Schema.Program) (q : Shape) : Decidable (Checked p q) := by
  unfold Checked Connected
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

theorem put_body {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    ∃ a b c, (p.fns[5]?).bind (·.body) =
      some [⟨.Assign ⟨0,[]⟩ (.Copy 1),0,a⟩,⟨.Assign ⟨1,[]⟩ (.Copy 2),1,b⟩,
            ⟨.Return none,2,c⟩] := by
  have ok := (checked h).2.2.2
  unfold putBody at ok
  split at ok
  · rename_i body
    exact ⟨_,_,_,body⟩
  · contradiction

theorem projected {raw : CoreBytes.Bytes} {q : Shape} (h : CoreBytes.Projected raw decode q) :
    ∃ p, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧ p.fns.length = 8 := by
  obtain ⟨depth,j,bytes,ok⟩ := h
  obtain ⟨p,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨p,⟨depth,j,bytes,seen⟩,done,(checked done).2.1⟩

theorem connected {raw : CoreBytes.Bytes} {q : Shape} (h : CoreBytes.Projected raw decode q) :
    ∃ p, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧ Connected p q := by
  obtain ⟨p,seen,ok,_⟩ := projected h
  exact ⟨p,seen,ok,(checked ok).2.2.1⟩

theorem Connected.site {p : Schema.Program} {q : Shape} {i : Nat} {plan : Mixed.Plan}
    (link : Connected p q) (mem : (i,plan) ∈ q.calls) :
    ∃ stmt ∈ callSites p, stmt.site = i ∧ Mixed.atCall p stmt = some plan := by
  have hit : (i,some plan) ∈ (callSites p).map (fun s => (s.site,Mixed.atCall p s)) := by
    rw [link]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  obtain ⟨s,found,h⟩ := List.mem_map.mp hit
  exact ⟨s,found,Prod.mk.inj h⟩

theorem Connected.recursive {p : Schema.Program} {q : Shape} {l d : Nat}
    (link : Connected p q) (form : q.form = .recur l d) :
    ∃ stmt ∈ callSites p, stmt.site = 3 + q.code.sites ∧ Mixed.atCall p stmt = some recPlan := by
  apply link.site
  simp [Shape.calls,form,layout]

namespace Controls

private def sp : Schema.Span := ⟨0,0,1⟩

private def put (mode : Schema.ParamMode) (a b : Nat) : Schema.Func :=
  ⟨⟨"main","put"⟩,false,false,false,false,[],[⟨0,.RefMut⟩,⟨1,mode⟩,⟨2,.Value⟩],.Unit,
   [⟨.Source "a" 0,.Int .U8,false,false,sp⟩,⟨.Source "b" 0,.Int .U8,false,false,sp⟩,
    ⟨.Source "x" 0,.Int .U8,false,false,sp⟩],[],[],none,[],[],
   some [⟨.Assign ⟨0,[]⟩ (.Copy a),0,sp⟩,⟨.Assign ⟨1,[]⟩ (.Copy b),1,sp⟩,
       ⟨.Return none,2,sp⟩],none,false,sp⟩

private def helper (f : Schema.Func) := signature f && putBody f.body

theorem roles :
    helper (put .RefMut 1 2) = true ∧ helper (put .Ref 1 2) = false ∧
    helper (put .RefMut 2 1) = false ∧ helper (put .RefMut 1 0) = false := by
  decide +kernel

private def pair (dst site : Nat) (idx : Schema.Operand) (p q x y : Nat) : List Schema.Stmt :=
  [⟨.BoundsCheck dst idx ⟨p,[]⟩,site,sp⟩,
   ⟨.BoundsCheck (dst+1) (.Copy 2) ⟨q,[]⟩,site+1,sp⟩,
   ⟨.Call none (.Fn 5) [.Mut ⟨p,[.Index x]⟩,.Mut ⟨q,[.Index y]⟩,.Value (.Copy 3)] [],
     site+2,sp⟩]

private def trial (idx : Schema.Operand) (q x y : Nat) :=
  readCode 2 2 5 2 (pair 5 2 idx 0 q x y)

theorem paths :
    trial (.Copy 2) 1 5 6 = some (.call false none .done) ∧
    trial (.Copy 2) 0 5 6 = none ∧ trial (.Copy 2) 1 6 5 = none ∧
    trial (.Copy 2) 1 5 5 = none ∧ trial (.Copy 3) 1 5 6 = none ∧
    trial (.Const (.Int "2" .U32)) 1 5 6 = none := by decide +kernel

private def joined (test dst site use : Nat) :=
  readCode 2 5 7 5
    ([⟨.Let 7 (.Binary .Lt (.Copy 2) (.Const (.Int "2" .Usize))),5,sp⟩,
      ⟨.If (.Copy test) (pair 8 7 (.Const (.Int "4" .Usize)) 1 0 8 9) [],6,sp⟩] ++
     pair dst site (.Copy 2) 0 1 use (dst+1))

private def guardedCode : Code :=
  .guard 2 (.call true (some 4) .done) (.call false none .done)

theorem joins :
    joined 7 10 10 10 = some guardedCode ∧
    guardedCode.calls 7 5 = [(9,putPlan true 8),(12,putPlan false 10)] ∧
    joined 6 10 10 10 = none ∧ joined 7 8 10 8 = none ∧
    joined 7 10 7 10 = none ∧ joined 7 10 10 8 = none := by decide +kernel

private def temp (i : Nat) (ty : Schema.Ty := .Int .Usize) : Schema.LocalDecl :=
  ⟨.Temp i,ty,false,false,sp⟩

private def slots (flag : Schema.Ty) (last : Nat) :=
  localsOK 3 guardedCode [temp 3 flag,temp 4,temp 5,temp 6,temp last]

theorem temporaries :
    slots .Bool 7 = true ∧ slots .Bool 6 = false ∧ slots (.Int .Usize) 7 = false ∧
    localsOK 3 guardedCode [temp 3 .Bool,temp 4,temp 5] = false := by decide +kernel

private def recur (p q j site : Nat) :=
  again 6 (some ⟨.Call none (.Fn 6)
    [.Mut ⟨p,[]⟩,.Mut ⟨q,[]⟩,.Value (.Copy j),.Value (.Copy 3)] [],site,sp⟩)

theorem countdown :
    recur 0 1 5 6 = true ∧ recur 1 0 5 6 = false ∧ recur 0 0 5 6 = false ∧
    recur 0 1 2 6 = false ∧ recur 0 1 5 5 = false ∧
    rank 4 [⟨.Lift ⟨.Local 2,.Int .Usize,sp⟩,.MathInt,sp⟩] = false := by decide +kernel

theorem limits :
    guardedCode.bounded = true ∧ guardedCode.fits 4 5 = true ∧ guardedCode.fits 5 4 = false ∧
    (Code.guard 0 guardedCode .done).bounded = false ∧
    (Code.guard 1 .done guardedCode).bounded = false ∧
    (Code.guard (2^64) guardedCode .done).bounded = false ∧
    (Code.call false (some (2^64)) .done).bounded = false := by decide +kernel

end Controls

end Makoto.S1.Multi
