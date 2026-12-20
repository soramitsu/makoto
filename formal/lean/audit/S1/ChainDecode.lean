import ChainSyntax
import CrossDecode
import MultiDecode

/-! Decode a sequence of independently allocated box transfers. Each
switch consumes its option. Only its Some arm checks three ranges and
moves the bound box. Both arms continue at the next fresh allocation. -/
namespace Makoto.S1.Chain
open Windows

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private def putBody : Option (List Schema.Stmt) → Bool
  | some [⟨.BoundsCheck 4 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,0,_⟩,
          ⟨.BoundsCheck 5 (.Const (.Int "0" .Usize)) ⟨1,[]⟩,1,_⟩,
          ⟨.Let 6 (.Load ⟨1,[.Index 5]⟩),2,_⟩,⟨.Assign ⟨0,[.Index 4]⟩ (.Copy 6),3,_⟩,
          ⟨.BoundsCheck 7 (.Const (.Int "0" .Usize)) ⟨2,[]⟩,4,_⟩,
          ⟨.Let 8 (.Unbox (.Move 3)),5,_⟩,⟨.Assign ⟨2,[.Index 7]⟩ (.Copy 8),6,_⟩,
          ⟨.Return none,7,_⟩] => true
  | _ => false

private def signature (f : Schema.Func) : Bool :=
  Cross.ordinary "put" f && f.ensures.isEmpty && f.effects.isEmpty && f.decreases.isEmpty &&
  match f.requires,f.params,f.locals with
  | [a,b,c],[⟨0,.RefMut⟩,⟨1,.Ref⟩,⟨2,.RefMut⟩,⟨3,.Value⟩],
    [⟨.Source "a" 0,.Slice (.Int .U8),false,false,_⟩,
     ⟨.Source "b" 0,.Slice (.Int .U8),false,false,_⟩,
     ⟨.Source "c" 0,.Slice (.Int .U8),false,false,_⟩,
     ⟨.Source "z" 0,.Box (.Int .U8),false,false,_⟩,
     ⟨.Temp 0,.Int .Usize,false,false,_⟩,⟨.Temp 1,.Int .Usize,false,false,_⟩,
     ⟨.Temp 2,.Int .U8,false,false,_⟩,⟨.Temp 3,.Int .Usize,false,false,_⟩,
     ⟨.Temp 4,.Int .U8,false,false,_⟩] => Cross.need 0 a && Cross.need 1 b && Cross.need 2 c
  | _,_,_ => false

private def readRange (index dst site : Nat) : Schema.Stmt → Option (Nat × Nat)
  | ⟨.RangeCheck ⟨p,[]⟩ (.Copy i) (.Const (.Int hi .Usize)) loSlot hiSlot,s,_⟩ => do
    guard (s == site && index == i && loSlot == dst && hiSlot == dst+1)
    return (p,← Owned.decimal false hi)
  | _ => none

private def readSite (index dst site : Nat) : List Schema.Stmt → Option Call
  | [a,b,c,⟨.Call none (.Fn 5)
      [.Mut ⟨p,[.Range l h]⟩,.Shared ⟨q,[.Range u v]⟩,
       .Mut ⟨r,[.Range m n]⟩,.Value (.Move z)] [],s,_⟩] => do
    let (i,x) ← readRange index (dst+2) (site+2) a
    let (j,y) ← readRange index (dst+4) (site+3) b
    let (k,w) ← readRange index (dst+6) (site+4) c
    let g : Call := ⟨i,j,k,x,y,w⟩
    guard (s == site+5 && z == dst+1 && p == i && q == j && r == k &&
      l == dst+2 && h == dst+3 && u == dst+4 && v == dst+5 && m == dst+6 && n == dst+7)
    guard g.Ordered
    return g
  | _ => none

private def readCalls (index : Nat) : Nat → Nat → List Schema.Stmt → Option (List Call)
  | _,_,[] => some []
  | dst,site,
      ⟨.Call (some opt) (.Fn 8) [.Value (.Copy 4)] [],a,_⟩ ::
      ⟨.Switch (.Move test) [⟨.Bind 1 [some z],body⟩,⟨.None,[]⟩],b,_⟩ :: rest => do
    guard (a == site && b == site+1 && opt == dst && test == opt && z == dst+1)
    return (← readSite index dst site body) :: (← readCalls index (dst+8) (site+6) rest)
  | _,_,_ => none

-- Seven Temp ordinals, plus the source shadow of z, per pair of calls.
private def localsOK : Nat → Nat → Nat → List Schema.LocalDecl → Bool
  | 0,_,_,xs => xs.isEmpty
  | n+1,t,shadow,
      ⟨.Temp j,.Option (.Box (.Int .U8)),false,false,_⟩ ::
      ⟨.Source "z" z,.Box (.Int .U8),false,false,_⟩ :: rest =>
    j == t && z == shadow && decide (6 ≤ rest.length) &&
    ((rest.take 6).zipIdx.all fun
      | (⟨.Temp k,.Int .Usize,false,false,_⟩,i) => k == t+1+i
      | _ => false) && localsOK n (t+7) (shadow+1) (rest.drop 6)
  | _,_,_,_ => false

private def again (site : Nat) : Option Schema.Stmt → Bool
  | some ⟨.Call none (.Fn 6)
      [.Mut ⟨0,[]⟩,.Mut ⟨1,[]⟩,.Mut ⟨2,[]⟩,.Value (.Copy 6),.Value (.Copy 4)] [],s,_⟩ =>
    s == site
  | _ => false

private def layout : Dynamic.Form → Nat × Nat × Nat × Nat
  | .branch .. => (3,6,2,1)
  | .loop .. => (5,8,5,2)
  | .recur .. => (6,7,3,1)

private def finish (q : Shape) (last : Nat) (locals : List Schema.LocalDecl)
    (stmts : List Schema.Stmt) : Option Shape := do
  let (index,dst,site,t) := layout q.form
  let recursive := match q.form with | .recur .. => true | _ => false
  let calls ← readCalls index dst site (if recursive then stmts.dropLast else stmts)
  guard (localsOK calls.length t 0 locals)
  let next := site + 6*calls.length
  guard (if recursive then again next stmts.getLast? && last == next+1 else last == next)
  return {q with calls}

private def caller (fill : Schema.Func) : Option Shape := do
  guard (Cross.ordinary "fill" fill && fill.effects == [.Alloc])
  let [⟨0,.RefMut⟩,⟨1,.RefMut⟩,⟨2,.RefMut⟩,⟨3,.Value⟩,⟨4,.Value⟩] := fill.params | none
  let ⟨.Source "p" 0,.Array (.Int .U8) n,false,false,_⟩ ::
      ⟨.Source "q" 0,.Array (.Int .U8) m,false,false,_⟩ ::
      ⟨.Source "r" 0,.Array (.Int .U8) r,false,false,_⟩ ::
      ⟨.Source "i" 0,.Int .Usize,false,false,_⟩ ::
      ⟨.Source "x" 0,.Int .U8,false,false,_⟩ :: locals := fill.locals | none
  let [a,b,c] := fill.ensures | none
  let sizeP ← Multi.post 0 n a
  let sizeQ ← Multi.post 1 m b
  let sizeR ← Multi.post 2 r c
  let shape := fun form => Shape.mk n m r form [] sizeP sizeQ sizeR
  let some [⟨.Let 5 init,0,_⟩,⟨ctrl,1,_⟩,⟨.Return none,last,_⟩] := fill.body | none
  match init with
  | .Binary .Lt (.Copy 3) (.Const (.Int limit .Usize)) =>
    let ⟨.Temp 0,.Bool,false,false,_⟩ :: rest := locals | none
    let .If (.Copy 5) code [] := ctrl | none
    guard (fill.requires.isEmpty && fill.decreases.isEmpty)
    finish (shape (.branch (← Owned.decimal false limit))) last rest code
  | .Use (.Copy 3) =>
    let ⟨.Source "n" 0,.Int .Usize,false,true,_⟩ :: ⟨.Temp 0,.Bool,false,false,_⟩ ::
        ⟨.Temp 1,.Int .Usize,false,false,_⟩ :: rest := locals | none
    let .While [⟨.Let 6 (.Binary .Gt (.Copy 5) (.Const (.Int "0" .Usize))),2,_⟩]
        (.Copy 6) invs measure body false := ctrl | none
    let ⟨.Let 7 (.Binary .Sub (.Copy 5) (.Const (.Int delta .Usize))),3,_⟩ ::
        ⟨.Assign ⟨5,[]⟩ (.Copy 7),4,_⟩ :: code := body | none
    guard (fill.decreases.isEmpty && Multi.rank 5 measure)
    let form := Dynamic.Form.loop (← Multi.upper 3 fill.requires) (← Multi.upper 5 invs)
      (← Owned.decimal false delta)
    finish (shape form) last rest code
  | .Binary .Gt (.Copy 3) (.Const (.Int "0" .Usize)) =>
    let ⟨.Temp 0,.Bool,false,false,_⟩ :: ⟨.Source "j" 0,.Int .Usize,false,false,_⟩ ::
        rest := locals | none
    let .If (.Copy 5) (⟨.Let 6 (.Binary .Sub (.Copy 3) (.Const (.Int delta .Usize))),2,_⟩ ::
        code) [] := ctrl | none
    guard (Multi.rank 3 fill.decreases)
    finish (shape (.recur (← Multi.upper 3 fill.requires) (← Owned.decimal false delta))) last rest code
  | _ => none

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty &&
    p.examples.isEmpty && p.entry == some 7)
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (signature (← p.fns[5]?) && Bridge.unitEntry (← p.fns[7]?))
  guard (Cross.allocator (← p.fns[8]?))
  caller (← p.fns[6]?)

-- Enumerate all call statements independently, descending through the
-- outer control and the two switch arms. No deeper blocks are admitted.
private def collect : Nat → List Schema.Stmt → List Schema.Stmt
  | 0,_ => []
  | fuel+1,body => body.flatMap fun s => match s.kind with
    | .Call .. => [s]
    | .If _ yes no => collect fuel yes ++ collect fuel no
    | .While head _ _ _ code _ => collect fuel head ++ collect fuel code
    | .Switch _ arms => arms.flatMap fun a => collect fuel a.body
    | _ => []

def callSites (p : Schema.Program) : List Schema.Stmt :=
  match p.fns[6]? with
  | some f => collect 3 (f.body.getD [])
  | none => []

def allocPlan (dst : Nat) : Mixed.Plan := ⟨8,some dst,[(0,.copy 4)],[],[]⟩

def binding (p : Schema.Program) (s : Schema.Stmt) : Option Mixed.Plan :=
  match s.kind with
  | .Call (some dst) (.Fn 8) [.Value (.Copy 4)] [] => do
    guard (Cross.allocator (← p.fns[8]?))
    return allocPlan dst
  | _ => Mixed.atCall p s

def plans : List Call → Nat → Nat → List (Nat × Mixed.Plan)
  | [],_,_ => []
  | g :: more,dst,site =>
    (site,allocPlan dst) :: (site+5,g.plan dst) :: plans more (dst+8) (site+6)

def Shape.plans (q : Shape) : List (Nat × Mixed.Plan) :=
  let (_,dst,site,_) := layout q.form
  Chain.plans q.calls dst site ++ match q.form with
    | .recur .. => [(site+6*q.calls.length,recPlan)]
    | _ => []

def Connected (p : Schema.Program) (q : Shape) :=
  (callSites p).map (fun s => (s.site,binding p s)) =
    q.plans.map (fun c => (c.1,some c.2))

private def Checked (p : Schema.Program) (q : Shape) :=
  q.Bounded ∧ covers q.calls = true ∧ p.fns.length = 9 ∧ Connected p q ∧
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

theorem covered {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    covers q.calls = true := (checked h).2.1

theorem put_body {p : Schema.Program} {q : Shape} (h : interpret p = some q) :
    ∃ a b c d e f g i, (p.fns[5]?).bind (·.body) =
      some [⟨.BoundsCheck 4 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,0,a⟩,
            ⟨.BoundsCheck 5 (.Const (.Int "0" .Usize)) ⟨1,[]⟩,1,b⟩,
            ⟨.Let 6 (.Load ⟨1,[.Index 5]⟩),2,c⟩,⟨.Assign ⟨0,[.Index 4]⟩ (.Copy 6),3,d⟩,
            ⟨.BoundsCheck 7 (.Const (.Int "0" .Usize)) ⟨2,[]⟩,4,e⟩,
            ⟨.Let 8 (.Unbox (.Move 3)),5,f⟩,⟨.Assign ⟨2,[.Index 7]⟩ (.Copy 8),6,g⟩,
            ⟨.Return none,7,i⟩] := by
  have ok := (checked h).2.2.2.2
  unfold putBody at ok
  split at ok
  · rename_i body
    exact ⟨_,_,_,_,_,_,_,_,body⟩
  · contradiction

theorem projected {raw : CoreBytes.Bytes} {q : Shape} (h : CoreBytes.Projected raw decode q) :
    ∃ p, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧ p.fns.length = 9 := by
  obtain ⟨depth,j,bytes,ok⟩ := h
  obtain ⟨p,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨p,⟨depth,j,bytes,seen⟩,done,(checked done).2.2.1⟩

theorem connected {raw : CoreBytes.Bytes} {q : Shape} (h : CoreBytes.Projected raw decode q) :
    ∃ p, CoreBytes.Projected raw Schema.decode p ∧ interpret p = some q ∧ Connected p q := by
  obtain ⟨p,seen,ok,_⟩ := projected h
  exact ⟨p,seen,ok,(checked ok).2.2.2.1⟩

theorem Connected.site {p : Schema.Program} {q : Shape} {i : Nat} {plan : Mixed.Plan}
    (link : Connected p q) (mem : (i,plan) ∈ q.plans) :
    ∃ s ∈ callSites p, s.site = i ∧ binding p s = some plan := by
  have hit : (i,some plan) ∈ (callSites p).map (fun s => (s.site,binding p s)) := by
    rw [link]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  obtain ⟨s,found,h⟩ := List.mem_map.mp hit
  exact ⟨s,found,Prod.mk.inj h⟩

theorem ordinary_binding {p : Schema.Program} {s : Schema.Stmt} {plan : Mixed.Plan}
    (ok : binding p s = some plan) (ordinary : plan.id ≠ 8) :
    Mixed.atCall p s = some plan := by
  unfold binding at ok
  split at ok
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp eq
    cases Option.some.inj result
    exact False.elim (ordinary rfl)
  · exact ok

theorem Connected.recursive {p : Schema.Program} {q : Shape} {l d : Nat}
    (link : Connected p q) (form : q.form = .recur l d) :
    ∃ s ∈ callSites p, s.site = 3+6*q.calls.length ∧ Mixed.atCall p s = some recPlan := by
  have mem : (3+6*q.calls.length,recPlan) ∈ q.plans := by simp [Shape.plans,form,layout]
  obtain ⟨s,hit,site,h⟩ := link.site mem
  exact ⟨s,hit,site,ordinary_binding h (by decide)⟩

namespace Controls

private def sp : Schema.Span := ⟨0,0,1⟩

private def range (root dst site : Nat) : Schema.Stmt :=
  ⟨.RangeCheck ⟨root,[]⟩ (.Copy 3) (.Const (.Int "4" .Usize)) dst (dst+1),site,sp⟩

private def site (dst s a b c hi : Nat) (box : Schema.Operand) : List Schema.Stmt :=
  [range a (dst+2) (s+2),range b (dst+4) (s+3),range c (dst+6) (s+4),
   ⟨.Call none (.Fn 5) [.Mut ⟨a,[.Range (dst+2) (dst+3)]⟩,
     .Shared ⟨b,[.Range (dst+4) hi]⟩,.Mut ⟨c,[.Range (dst+6) (dst+7)]⟩,
     .Value box] [],s+5,sp⟩]

private def g : Call := ⟨0,1,2,4,4,4⟩
private def h : Call := ⟨2,0,1,4,4,4⟩

theorem paths :
    readSite 3 6 2 (site 6 2 0 1 2 11 (.Move 7)) = some g ∧
    readSite 3 6 2 (site 6 2 0 0 2 11 (.Move 7)) = none ∧
    readSite 3 6 2 (site 6 2 0 1 0 11 (.Move 7)) = none ∧
    readSite 3 6 2 (site 6 2 0 1 1 11 (.Move 7)) = none ∧
    readSite 3 6 2 (site 6 2 0 1 3 11 (.Move 7)) = none ∧
    readSite 3 6 2 (site 6 2 0 1 2 13 (.Move 7)) = none ∧
    readSite 3 6 2 (site 6 2 0 1 2 11 (.Copy 7)) = none ∧
    readSite 4 6 2 (site 6 2 0 1 2 11 (.Move 7)) = none := by decide +kernel

private def pair (dst s test bind : Nat) (code other : List Schema.Stmt) : List Schema.Stmt :=
  [⟨.Call (some dst) (.Fn 8) [.Value (.Copy 4)] [],s,sp⟩,
   ⟨.Switch (.Move test) [⟨.Bind 1 [some bind],code⟩,⟨.None,other⟩],s+1,sp⟩]

private def trial (dst s test bind box : Nat) (other : List Schema.Stmt := []) :=
  readCalls 3 6 2 (pair 6 2 6 7 (site 6 2 0 1 2 11 (.Move 7)) [] ++
    pair dst s test bind (site dst s 2 0 1 (dst+5) (.Move box)) other)

theorem grants :
    trial 14 8 14 15 15 = some [g,h] ∧
    plans [g,h] 6 2 = [(2,allocPlan 6),(7,g.plan 6),(8,allocPlan 14),(13,h.plan 14)] ∧
    trial 6 8 6 7 7 = none ∧ trial 14 2 14 15 15 = none ∧
    trial 14 8 6 15 15 = none ∧ trial 14 8 14 7 15 = none ∧
    trial 14 8 14 15 7 = none ∧ trial 14 8 14 15 15 [⟨.Return none,14,sp⟩] = none := by
  decide +kernel

private def helper (a b c : Nat) (z : Schema.Operand) :=
  putBody (some [⟨.BoundsCheck 4 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,0,sp⟩,
    ⟨.BoundsCheck 5 (.Const (.Int "0" .Usize)) ⟨1,[]⟩,1,sp⟩,
    ⟨.Let 6 (.Load ⟨b,[.Index 5]⟩),2,sp⟩,⟨.Assign ⟨a,[.Index 4]⟩ (.Copy 6),3,sp⟩,
    ⟨.BoundsCheck 7 (.Const (.Int "0" .Usize)) ⟨2,[]⟩,4,sp⟩,
    ⟨.Let 8 (.Unbox z),5,sp⟩,⟨.Assign ⟨c,[.Index 7]⟩ (.Copy 8),6,sp⟩,
    ⟨.Return none,7,sp⟩])

theorem roles :
    helper 0 1 2 (.Move 3) = true ∧ helper 0 1 2 (.Copy 3) = false ∧
    helper 0 1 2 (.Move 2) = false ∧ helper 2 1 0 (.Move 3) = false ∧
    helper 0 0 2 (.Move 3) = false := by decide +kernel

private def temp (t shadow : Nat) : List Schema.LocalDecl :=
  ⟨.Temp t,.Option (.Box (.Int .U8)),false,false,sp⟩ ::
  ⟨.Source "z" shadow,.Box (.Int .U8),false,false,sp⟩ ::
  (List.range 6).map fun i => ⟨.Temp (t+1+i),.Int .Usize,false,false,sp⟩

theorem temporaries :
    localsOK 2 1 0 (temp 1 0 ++ temp 8 1) = true ∧
    localsOK 2 1 0 (temp 1 0 ++ temp 8 0) = false ∧
    localsOK 2 1 0 (temp 1 0 ++ temp 7 1) = false ∧
    localsOK 2 1 0 (temp 1 0 ++ (temp 8 1).dropLast) = false := by decide +kernel

private def recur (q r j s : Nat) :=
  again 15 (some ⟨.Call none (.Fn 6)
    [.Mut ⟨0,[]⟩,.Mut ⟨q,[]⟩,.Mut ⟨r,[]⟩,.Value (.Copy j),.Value (.Copy 4)] [],s,sp⟩)

theorem countdown :
    recur 1 2 6 15 = true ∧ recur 2 1 6 15 = false ∧ recur 1 1 6 15 = false ∧
    recur 1 2 3 15 = false ∧ recur 1 2 6 9 = false := by decide +kernel

theorem limits :
    covers [g,h] = true ∧ covers [g,g] = false ∧ covers [] = false ∧
    g.Bounded ∧ ¬ ({g with hiC := 2^64} : Call).Bounded ∧
    g.Fits (triple 4 5 6) 4 ∧ ¬ h.Fits (triple 4 3 6) 4 ∧
    ¬ g.Fits (triple 4 5 6) 5 := by decide +kernel

end Controls

end Makoto.S1.Chain
