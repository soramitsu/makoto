import DataGhostBind
import DataGoalSpec
import DataCallFrame

/-! The obligation generator, following ukehi/src/symex.rs statement by
    statement. It answers `none` on every construct outside its fragment. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

inductive Class where
  | overflow | divZero | shift | bounds | variant | unreachable
  | precondition | postcondition | invariantEntry | invariantPreserved | termination | specWf | assertion | lemmaLaw
  deriving DecidableEq

structure Obligation where
  site : Option Nat
  cls : Class
  binders : List Var
  hyps : List Term
  claim : Term

/-- True under every choice of values of the carriers. -/
def Obligation.Valid (p : Program) (g : Obligation) : Prop :=
  ∀ ρ : Valuation, (∀ x ∈ g.binders, Fit p false x.ty (ρ x.name)) →
    (∀ h ∈ g.hyps, h.holds p ρ) → g.claim.holds p ρ

/-- The symbolic state at a program point. A local without a term is
    uninitialized or moved. -/
structure Sym where
  binders : List Var := []
  facts : List Term := []
  cur : List (Option Term)

def Sym.low (n : Nat) (σ : Sym) : Bool :=
  σ.facts.all (·.low n) && σ.cur.all fun | some t => t.low n | none => true

def Sym.at (σ : Sym) (l : Nat) : Option Term := (σ.cur[l]?).join
def Sym.assume (σ : Sym) (t : Term) : Sym := {σ with facts := σ.facts ++ [t]}
def Sym.raise (σ : Sym) (site : Nat) (cls : Class) (claim : Term) : Obligation :=
  ⟨some site,cls,σ.binders,σ.facts,claim⟩
def Sym.duties (σ : Sym) (site : Option Nat) (ds : List Duty) : List Obligation :=
  ds.map fun d => ⟨site,.specWf,σ.binders ++ d.opened,d.facts,d.claim⟩

/-- The context of a contract: its own binders come after all variables. -/
def Sym.scope (σ : Sym) : Scope := {base := σ.binders.foldl (fun n x => max n (x.id+1)) 0, facts := σ.facts}

/-- A `Break` or `Continue` that leaves the statement, with its site. -/
structure Exit where
  leave : Bool
  depth : Nat
  site : Nat
  sym : Sym

/-- `used` counts the variables allocated by the statement, and `vers` holds
    the next version of every local. -/
structure Out where
  next : Option Sym := none
  exits : List Exit := []
  goals : List Obligation := []
  used : Nat := 0
  vers : List Nat

def literalOf : ConstVal → Option Term
  | .Unit => some (.node .Unit .unit .nil)
  | .Bool b => some (if b then .yes else .no)
  | .Int s _ => s.toInt?.map .int
  | .Bytes _ => none

def operand (σ : Sym) : Operand → Option Term
  | .Copy l | .Move l => σ.at l
  | .Const c => literalOf c

/-- Moved locals have no term. -/
def Sym.moved (σ : Sym) : List Operand → Sym
  | [] => σ
  | .Move l::os => Sym.moved {σ with cur := σ.cur.set l none} os
  | _::os => σ.moved os

section
variable (p : Program) (f : Func)

def intOf : Operand → Option IntTy
  | .Copy l | .Move l => match f.locals[l]? with
    | some d => match d.ty with | .Int t => some t | _ => none
    | none => none
  | .Const (.Int _ t) => some t
  | _ => none

/-- The type of an operand. -/
def tyOf : Operand → Option Ty
  | .Copy l | .Move l => (f.locals[l]?).map (·.ty)
  | .Const .Unit => some .Unit
  | .Const (.Bool _) => some .Bool
  | .Const (.Int _ t) => some (.Int t)
  | .Const (.Bytes _) => none

def countOf (t : IntTy) : Operand → Option Nat
  | .Const (.Int s _) => count s.toInt? t
  | _ => none

/-- The claims and the value of a binary operation. -/
def infixTerm (op : BinOp) (t : IntTy) (a b : Term) (k : Option Nat) : List (Class × Term) × Term :=
  let checked := fun (o : Op) => ([(Class.overflow,(Term.bin o a b).range t)],Term.bin o a b)
  let word := fun (o : MachineOp) => ([],wordTerm o t a b k)
  let compare := fun (o : Op) => ([],Term.test false (.bin o a b))
  let within := (Class.shift,b.lt (.int (Data.bits t)))
  let domain := (Class.divZero,if Data.signed t then
    (b.ne (.int 0)).and (.not ((a.eq (.int (Goal.low t))).and (b.eq (.int (-1))))) else b.ne (.int 0))
  match op with
  | .Add => checked .add | .Sub => checked .sub | .Mul => checked .mul
  | .AddWrap => word .AddWrap | .SubWrap => word .SubWrap | .MulWrap => word .MulWrap
  | .BitAnd => word .BitAnd | .BitOr => word .BitOr | .BitXor => word .BitXor
  | .Div => ([domain],.bin (if Data.signed t then .tdiv else .div) a b)
  | .Rem => ([domain],.bin (if Data.signed t then .tmod else .mod) a b)
  | .Shl => ([within,(.overflow,(wordTerm .Shl t a b k).range t)],wordTerm .Shl t a b k)
  | .ShlWrap => ([within],wordTerm .ShlWrap t a b k)
  | .Shr => ([within],wordTerm .Shr t a b k)
  | .Eq => compare .eq | .Ne => compare .ne | .Lt => compare .lt | .Le => compare .le
  | .Gt => compare .gt | .Ge => compare .ge

/-- Whether reading the operand leaves the store alone. -/
def stays : Operand → Bool
  | .Move _ => false
  | _ => true

def comparing : BinOp → Bool
  | .Eq | .Ne => true
  | _ => false

/-- The integer type of the operands. A comparison needs none. -/
def kindOf (op : BinOp) (l : Operand) : Option IntTy := if comparing op then some .U8 else intOf f l

/-! Places. -/

def fieldType (i j : Nat) : Option Ty :=
  match p.types[i]? with
  | some (.Struct d) => (d.fields[j]?).map (·.ty)
  | _ => none

/-- The component of a value at a path, with its type. A box is erased. -/
def project (σ : Sym) : Ty → Term → List Proj → Option (Ty × Term)
  | ty,a,[] => some (ty,a)
  | .Struct i,a,.Field j::r => do project σ (← fieldType p i j) (.field i j a) r
  | .Box t,a,.Deref::r => project σ t a r
  | .Array t _,a,.Index l::r | .Slice t,a,.Index l::r => do project σ t (.get t a (← σ.at l)) r
  | ty,a,.Variant k::.Field j::r => do project σ (← (← partTypes p ty k)[j]?) (.payload ty k j a) r
  | _,_,_ => none

/-- The value with the component at a path replaced. Through a payload this
    is the constructor of the variant on the old fields with one replaced.
    With `back` a loan ends. Ukehi names another function for an element then. -/
def rebuild (back : Bool) (σ : Sym) : Ty → Term → List Proj → Term → Option Term
  | _,_,[],v => some v
  | .Struct i,a,.Field j::r,v => do return .update i j a (← rebuild back σ (← fieldType p i j) (.field i j a) r v)
  | .Box t,a,.Deref::r,v => rebuild back σ t a r v
  | .Array t _,a,.Index l::r,v | .Slice t,a,.Index l::r,v => do
    let x ← σ.at l
    return .set back a x (← rebuild back σ t (.get t a x) r v)
  | ty,a,.Variant k::.Field j::r,v => do
    let ts ← partTypes p ty k
    let inner ← rebuild back σ (← ts[j]?) (.payload ty k j a) r v
    match ty with
    | .Option t => return .node (.Option t) .some (.cons inner .nil)
    | _ => return .node ty (.variant k) (chain ((List.range ts.length).map fun i =>
        if i = j then inner else .payload ty k i a))
  | _,_,_,_ => none

/-- The value at a place. -/
def place (σ : Sym) (q : Place) : Option (Ty × Term) := do
  project p σ (← f.locals[q.localId]?).ty (← σ.at q.localId) q.proj

/-- The number of elements of an array or a slice. -/
def lengthTerm (ty : Ty) (a : Term) : Option Term :=
  match ty with
  | .Array _ _ | .Slice _ => some (.len a)
  | _ => none

/-- Only a parameter is a slice. No statement stores a whole one in a local. -/
def stored : Ty → Bool
  | .Slice _ => false
  | _ => true

/-- The number of variants of an enum or `Option`. -/
def variantsOf (ty : Ty) : Option Nat :=
  match ty with
  | .Option _ => some 2
  | .Enum i => match p.types[i]? with
    | some (.Enum d) => some d.variants.length
    | _ => none
  | _ => none

/-! Right-hand sides. -/

def literalTerm (ty : Ty) (l : Label) (n : Option Nat) (σ : Sym) (os : List Operand) :
    Option (List (Class × Term) × Term × List Operand) :=
  if n = some os.length then do return ([],.node ty l (chain (← os.mapM (operand σ))),os) else none

/-- The claims, the value and the operands of a right-hand side for a local
    of type `dst`. -/
def rvalue (σ : Sym) (dst : Ty) : Rvalue → Option (List (Class × Term) × Term × List Operand)
  | .Use o => do return ([],← operand σ o,[o])
  | .Unary op o => do
    let a ← operand σ o
    match op with
    | .Not => return ([],.bnot a,[o])
    | .Neg => return ([(.overflow,(Term.neg a).range (← intOf f o))],.neg a,[o])
    | .BitNot => return ([],wordTerm .BitNot (← intOf f o) a (.int 0) none,[o])
  | .Binary op l r => do
    let a ← operand σ l
    let b ← operand σ r
    guard (!comparing op || ((tyOf f l).isSome && tyOf f l == tyOf f r))
    let t ← kindOf f op l
    let (claims,v) := infixTerm op t a b (countOf t r)
    return (claims,v,[l,r])
  | .Cast o to wrapping => do
    let a ← operand σ o
    if wrapping then return ([],a.wrap to,[o]) else return ([(.overflow,a.range to)],a,[o])
  | .Load q => do return ([],(← place p f σ q).2,[])
  | .Len q => do
    let (ty,a) ← place p f σ q
    return ([],← lengthTerm ty a,[])
  | .Struct i os => literalTerm (.Struct i) .record (partsOf p (.Struct i) 0) σ os
  | .Array os => match dst with
    | .Array t n => literalTerm (.Array t n) .list (some os.length) σ os
    | _ => none
  | .Repeat o n => do return ([],.fill n (← operand σ o),[o])
  | .Some o => do return ([],.node dst .some (.cons (← operand σ o) .nil),[o])
  | .None => match dst with
    | .Option t => some ([],.node (.Option t) .none .nil,[])
    | _ => none
  | .Variant i k os => literalTerm (.Enum i) (.variant k) (partsOf p (.Enum i) k) σ os
  | .Tag q => do
    let (ty,a) ← place p f σ q
    return ([],← tagTerm ty a,[])
  | .Unbox o => do return ([],← operand σ o,[o])
  | .Unpack o => do
    let some (.Struct i) := tyOf f o | none
    return ([],.field i 0 (← operand σ o),[o])
  | .Coerce _ => none

/-- The number of variants behind a `Tag`, whose value is below it. -/
def tagLimit (σ : Sym) : Rvalue → Option (Option Nat)
  | .Tag q => do return some (← variantsOf p (← place p f σ q).1)
  | _ => some none

def below (x : Term) : Option Nat → List Term
  | some k => [(Term.int 0 |>.le x).and (x.lt (.int k))]
  | none => []

/-- A new version of local `l` with an equation. -/
def version (n : Nat) (vers : List Nat) (σ : Sym) (l : Nat) (law : Term → Term) : Option (Sym × List Nat) := do
  let d ← f.locals[l]?
  let k ← vers[l]?
  let x := .var (.free n d.ty)
  let ws ← wf p d.ty x
  return (⟨σ.binders ++ [⟨n,d.ty,.version l k⟩],σ.facts ++ [law x] ++ ws,σ.cur.set l (some x)⟩,vers.set l (k+1))

/-- A new version of local `l` with the value of `v`, and more facts. -/
def define (n : Nat) (vers : List Nat) (σ : Sym) (l : Nat) (v : Term) (more : Term → List Term := fun _ => []) :
    Option (Sym × List Nat) := do
  guard (v.low n)
  let (τ,vers) ← version p f n vers σ l (fun x => x.eq v)
  let x ← τ.at l
  guard ((more x).all (·.low (n+1)))
  return ({τ with facts := τ.facts ++ more x},vers)

/-! Patterns. -/

/-- The label of the values that a pattern accepts. -/
def Pattern.key : Pattern → Option Int
  | .Some _ => some 1
  | .None => some 0
  | .Variant k | .Bind k _ => some k
  | .Bool b => some (if b then 1 else 0)
  | .Int s => s.toInt?
  | .Wildcard => none

/-- Different labels, and a wildcard only at the end. -/
def orderly : List Pattern → Bool
  | [] => true
  | .Wildcard::qs => qs.isEmpty
  | q::qs => (Pattern.key q).isSome && qs.all (fun r => Pattern.key r != Pattern.key q) && orderly qs

/-- The test of an arm. A wildcard refuses the tests before it. -/
def armTest (ty : Ty) (a : Term) (before : List Term) : Pattern → Option Term
  | .Wildcard => some (.allOf (before.map .not))
  | .Some _ => match ty with | .Option _ => variantTest p ty a 1 | _ => none
  | .None => match ty with | .Option _ => variantTest p ty a 0 | _ => none
  | .Variant k => match ty with | .Enum _ => variantTest p ty a k | _ => none
  | .Bind k _ => variantTest p ty a k
  | .Int s => match ty with | .Int _ => s.toInt?.map fun n => a.eq (.int n) | _ => none
  | .Bool b => match ty with | .Bool => some (a.eq (if b then .yes else .no)) | _ => none

def armTests (ty : Ty) (a : Term) : List Term → List Pattern → Option (List Term)
  | _,[] => some []
  | before,q::qs => do
    let t ← armTest p ty a before q
    return t :: (← armTests ty a (before ++ [t]) qs)

/-- The payload fields of variant `k` enter their locals. -/
def bindParts (ty : Ty) (a : Term) (k : Nat) : List (Option Nat × Ty) → Nat → Nat → List Nat → Sym →
    Option (Sym × Nat × List Nat)
  | [],_,_,vers,σ => some (σ,0,vers)
  | (none,_)::bs,i,n,vers,σ => bindParts ty a k bs (i+1) n vers σ
  | (some l,s)::bs,i,n,vers,σ => do
    guard (σ.low n && a.low n && (f.locals[l]?).any (·.ty == s) && stored s)
    let (τ,vers) ← version p f n vers σ l fun x => match ty with
      | .Option t => a.eq (.node (.Option t) .some (.cons x .nil))
      | _ => x.eq (.payload ty k i a)
    let (τ,m,vers) ← bindParts ty a k bs (i+1) (n+1) vers τ
    return (τ,m+1,vers)

/-- The state in which an arm starts, after its test. -/
def enterArm (ty : Ty) (a : Term) (n : Nat) (vers : List Nat) (σ : Sym) : Pattern → Option (Sym × Nat × List Nat)
  | .Some l => match ty with
    | .Option t => bindParts p f ty a 1 [(l,t)] 0 n vers σ
    | _ => none
  | .Bind k ls => do
    let ts ← partTypes p ty k
    guard (ls.length = ts.length)
    bindParts p f ty a k (ls.zip ts) 0 n vers σ
  | _ => some (σ,0,vers)

/-! Joins. -/

/-- A path that ends normally: its guard, the number of facts that the state
    before the join and the guard account for, and its state. -/
structure Arm where
  test : Term
  mark : Nat
  sym : Sym

/-- For each local the common term, a new version, or nothing if some path
    left it without a term. The equations of new versions are guarded. -/
def merge (arms : List Arm) : List Nat → Nat → List Nat → Option (List (Option Term) × List Var × List Term × List Nat)
  | [],_,vers => some ([],[],[],vers)
  | l::ls,n,vers =>
    match arms.mapM (·.sym.at l) with
    | none => do
      let (cur,xs,eqs,vers) ← merge arms ls n vers
      return (none::cur,xs,eqs,vers)
    | some vs =>
      match vs.head? with
      | none => none
      | some v =>
        if vs.all (· = v) then do
          let (cur,xs,eqs,vers) ← merge arms ls n vers
          return (some v::cur,xs,eqs,vers)
        else do
          let d ← f.locals[l]?
          let k ← vers[l]?
          let x := .var (.free n d.ty)
          let (cur,xs,eqs,vers) ← merge arms ls (n+1) (vers.set l (k+1))
          return (some x::cur,⟨n,d.ty,.version l k⟩::xs,(arms.zip vs).map (fun (a,v) => a.test.imp (x.eq v)) ++ eqs,vers)

def dedup : List Var → List Var
  | a::b::xs => if a.id = b.id then dedup (a::xs) else a :: dedup (b::xs)
  | xs => xs

/-- Binders in allocation order. -/
def ordered (xs : List Var) : List Var := dedup (xs.mergeSort fun a b => decide (a.id ≤ b.id))

/-- The state after the arms, which left the state `σ`. -/
def join (n : Nat) (vers : List Nat) (σ : Sym) (arms : List Arm) : Option (Sym × Nat × List Nat) := do
  guard (σ.low n && arms.all fun a => a.test.low n && a.sym.low n)
  let (cur,xs,eqs,vers) ← merge f arms (List.range σ.cur.length) n vers
  let binders := ordered (σ.binders ++ arms.flatMap fun a => a.sym.binders.drop σ.binders.length)
  let learned := arms.flatMap fun a => (a.sym.facts.drop a.mark).map a.test.imp
  return (⟨binders ++ xs,σ.facts ++ [.anyOf (arms.map (·.test))] ++ learned ++ eqs,cur⟩,xs.length,vers)

/-- A join of branches. Without a normal end there is no state after it. -/
def joined (n : Nat) (vers : List Nat) (σ : Sym) (arms : List Arm) : Option (Option Sym × Nat × List Nat) :=
  if arms.isEmpty then some (none,0,vers) else (join f n vers σ arms).map fun (τ,k,vers) => (some τ,k,vers)

/-! Loops. -/

/-- What an iteration may leave without a term: `some false`. A path that
    writes a local again gives `some true`. -/
abbrev Mask := List (Nat × Bool)

def Mask.then (a b : Mask) : Mask := b ++ a
def Mask.keys (a : Mask) : List Nat := (a.map (·.1)).eraseDups
def Mask.meet (a b : Mask) : Mask := (a ++ b).keys.filterMap fun l =>
  match a.lookup l,b.lookup l with
  | some false,_ | _,some false => some (l,false)
  | some true,some true => some (l,true)
  | _,_ => none
def Mask.keeps (a : Mask) (l : Nat) : Bool := a.lookup l != some false

abbrev Jumps := List ((Bool × Nat) × Mask)

def record (js : Jumps) (j : Bool × Nat) (m : Mask) : Jumps :=
  match js.lookup j with
  | some old => js.map fun x => if x.1 = j then (j,old.meet m) else x
  | none => js ++ [(j,m)]

def operandMask : Operand → Mask
  | .Move l => [(l,false)]
  | _ => []

def rvalueOperands : Rvalue → List Operand
  | .Use o | .Coerce o | .Some o | .Unary _ o | .Cast o _ _ | .Repeat o _ | .Unbox o | .Unpack o => [o]
  | .Binary _ a b => [a,b]
  | .Struct _ os | .Array os | .Variant _ _ os => os
  | .Load _ | .Len _ | .None | .Tag _ => []

/-- The operands of a call that pass values. -/
def valued : List Arg → List Operand
  | [] => []
  | .Value o::as => o::valued as
  | _::as => valued as

/-- Exclusive parameter numbers and return places. A fresh workspace has no caller place. -/
def muts : Nat → List Arg → Calls.Targets
  | _,[] => []
  | k,.Mut q::as => (k,some q)::muts (k+1) as
  | k,.Scratch _::as => (k,none)::muts (k+1) as
  | k,_::as => muts (k+1) as

def patternLocals : Pattern → List Nat
  | .Some (some l) => [l]
  | .Bind _ bs => bs.filterMap id
  | _ => []

structure Flow where
  pre : Mask
  exit : Option Mask
  outer : Jumps

/-- One round of a loop, given the summaries of its head and body. -/
def summary (head body : Mask → Jumps → Option Mask × Jumps) : Flow :=
  let (h,js) := head [] []
  let js := match h with
    | none => js
    | some h =>
      let (b,js) := body h js
      let js := match b with | some b => record js (false,0) b | none => js
      record js (true,0) h
  { pre := Mask.meet [] ((js.lookup (false,0)).getD [])
    exit := js.lookup (true,0)
    outer := js.filter fun x => x.1.2 != 0 }

mutual
def maskOf : Stmt → Mask → Jumps → Option Mask × Jumps
  | ⟨k,_,_⟩,m,js => match k with
    | .Let dst rv => (some (m.then (Mask.then ((rvalueOperands rv).flatMap operandMask) [(dst,true)])),js)
    | .BoundsCheck dst o _ => (some (m.then ((operandMask o).then [(dst,true)])),js)
    | .RangeCheck _ lo hi a b =>
      (some (m.then (Mask.then (operandMask lo ++ operandMask hi) [(a,true),(b,true)])),js)
    | .Assign q o => (some (m.then ((operandMask o).then (if q.proj = [] then [(q.localId,true)] else []))),js)
    | .Drop q => (some (if q.proj = [] then m.then [(q.localId,false)] else m),js)
    | .Call dst _ args _ =>
      (some (m.then (Mask.then ((valued args).flatMap operandMask) (dst.toList.map (·,true)))),js)
    | .VariantCheck .. | .Ghost .. => (some m,js)
    | .If _ yes no =>
      let (a,js) := maskOfAll yes m js
      let (b,js) := maskOfAll no m js
      (match a,b with | some a,some b => some (a.meet b) | some a,none => some a | none,b => b,js)
    | .Switch o as => maskOfArms as (m.then (operandMask o)) none js
    | .While head _ _ _ body _ =>
      let r := summary (maskOfAll head) (maskOfAll body)
      let pre := m.then r.pre
      (r.exit.map pre.then,r.outer.foldl (fun js x => record js (x.1.1,x.1.2-1) (pre.then x.2)) js)
    | .Break d => (none,record js (true,d) m)
    | .Continue d => (none,record js (false,d) m)
    | _ => (none,js)
def maskOfAll : List Stmt → Mask → Jumps → Option Mask × Jumps
  | [],m,js => (some m,js)
  | x::xs,m,js => match maskOf x m js with
    | (some m,js) => maskOfAll xs m js
    | (none,js) => (none,js)
def maskOfArms : List SwitchArm → Mask → Option Mask → Jumps → Option Mask × Jumps
  | [],_,acc,js => (acc,js)
  | ⟨pat,body⟩::xs,m,acc,js =>
    let (a,js) := maskOfAll body (m.then ((patternLocals pat).map (·,true))) js
    let acc := match acc,a with | none,a => a | some x,some a => some (x.meet a) | some x,none => some x
    maskOfArms xs m acc js
end

/-- Every local that a block can write or move. -/
def operandMoves : Operand → List Nat
  | .Move l => [l]
  | _ => []

mutual
def modifies : Stmt → List Nat
  | ⟨k,_,_⟩ => match k with
    | .Let dst rv => dst :: (rvalueOperands rv).flatMap operandMoves
    | .BoundsCheck dst o _ => dst :: operandMoves o
    | .RangeCheck _ lo hi a b => a :: b :: (operandMoves lo ++ operandMoves hi)
    | .Assign q o => q.localId :: operandMoves o
    | .Drop q => [q.localId]
    | .Call dst _ args _ => dst.toList ++ (valued args).flatMap operandMoves ++ (muts 0 args).filterMap (fun x => x.2.map (·.localId))
    | .If c yes no => operandMoves c ++ modifiesAll yes ++ modifiesAll no
    | .Switch o as => operandMoves o ++ modifiesArms as
    | .While head c _ _ body _ => operandMoves c ++ modifiesAll head ++ modifiesAll body
    | .Return (some o) => operandMoves o
    | _ => []
def modifiesAll : List Stmt → List Nat
  | [] => []
  | x::xs => modifies x ++ modifiesAll xs
def modifiesArms : List SwitchArm → List Nat
  | [] => []
  | ⟨pat,body⟩::xs => patternLocals pat ++ modifiesAll body ++ modifiesArms xs
end

/-- New versions of the modified locals that keep a term. The other modified
    locals lose theirs. -/
def cut (changed : List Nat) (keeps : Nat → Bool) : List (Option Term) → Nat → Nat → List Nat →
    Option (List (Option Term) × List Var × List Nat)
  | [],_,_,vers => some ([],[],vers)
  | c::cs,l,n,vers =>
    if changed.contains l then
      if c.isSome && keeps l then do
        let d ← f.locals[l]?
        let k ← vers[l]?
        let (cur,xs,vers) ← cut changed keeps cs (l+1) (n+1) (vers.set l (k+1))
        return (some (.var (.free n d.ty))::cur,⟨n,d.ty,.version l k⟩::xs,vers)
      else do
        let (cur,xs,vers) ← cut changed keeps cs (l+1) n vers
        return (none::cur,xs,vers)
    else do
      let (cur,xs,vers) ← cut changed keeps cs (l+1) n vers
      return (c::cur,xs,vers)

def shapes : List Var → Option (List Term)
  | [] => some []
  | x::xs => do return (← wf p x.ty (.var x.name)) ++ (← shapes xs)

/-- A new version of a slice has the length of the one it replaces. An array
    has the length in its type. -/
def lengths (old : List (Option Term)) : List Var → List Term
  | [] => []
  | x::xs => (match x.ty,x.role with
    | .Slice _,.version l _ => ((old[l]?).join.map fun a => (Term.len (.var x.name)).eq (.len a)).toList
    | _,_ => []) ++ lengths old xs

/-- What contracts denote at a state. `entry` holds the parameters. -/
def Sym.env (σ : Sym) (entry : List (Option Term)) : Env := ⟨σ.cur,entry,none,[]⟩

/-- The current specification context includes proof-only snapshots. -/
def Sym.withGhosts (σ : Sym) (f : Func) (entry : List (Option Term)) : Env :=
  ⟨Ghost.locals f σ.binders σ.cur,entry,none,[]⟩

variable (entry : List (Option Term))

/-- The clauses as claims, each under the earlier ones. -/
def establish (cls : Class) (site : Nat) : List Clause → Sym → Option (List Obligation × Sym)
  | [],σ => some ([],σ)
  | c::cs,σ => do
    let ds ← defined p (σ.env entry) σ.scope c.prop
    let t ← render p (σ.env entry) true c.prop
    let (gs,τ) ← establish cls site cs (σ.assume t)
    return (σ.duties (some site) ds ++ σ.raise site cls t :: gs,τ)

/-- The clauses as facts. -/
def suppose (site : Option Nat) : List Clause → Sym → Option (List Obligation × Sym)
  | [],σ => some ([],σ)
  | c::cs,σ => do
    let ds ← defined p (σ.env entry) σ.scope c.prop
    let t ← render p (σ.env entry) true c.prop
    let (gs,τ) ← suppose site cs (σ.assume t)
    return (σ.duties site ds ++ gs,τ)

/-- The terms of a measure. -/
def measure (site : Option Nat) (σ : Sym) : List Spec → Option (List Obligation × List Term)
  | [] => some ([],[])
  | e::es => do
    let ds ← defined p (σ.env entry) σ.scope e
    let t ← render p (σ.env entry) false e
    let (gs,ts) ← measure site σ es
    return (σ.duties site ds ++ gs,t::ts)

/-- `new` is lexicographically below `old`, at a component whose old value is
    not negative. -/
def descents (same : List Term) : List Term → List Term → List Term
  | x::xs,y::ys => .allOf (same ++ [.le (.int 0) y,.lt x y]) :: descents (same ++ [.eq x y]) xs ys
  | _,_ => []
def descent (new old : List Term) : Term := .anyOf (descents [] new old)

/-- A state that returns to the top. Every local with a term at the top
    still has one, the same one if the loop does not modify it. -/
def returnsTo (changed : List Nat) (top σ : Sym) : Bool :=
  σ.cur.length == top.cur.length && (List.range top.cur.length).all fun l => match top.at l with
    | none => true
    | some t => if changed.contains l then (σ.at l).isSome else σ.at l == some t

def backEdge (invs : List Clause) (dec : List Spec) (old : List Term) (changed : List Nat) (top : Sym)
    (site : Nat) (σ : Sym) : Option (List Obligation) := do
  guard (returnsTo changed top σ)
  let (gs,τ) ← establish p entry .invariantPreserved site invs σ
  if f.mayDiverge then return gs else
  let (ds,new) ← measure p entry (some site) τ dec
  return gs ++ ds ++ [τ.raise site .termination (descent new old)]

def backEdges (invs : List Clause) (dec : List Spec) (old : List Term) (changed : List Nat) (top : Sym) :
    List (Nat × Sym) → Option (List Obligation)
  | [] => some []
  | x::xs => do
    return (← backEdge p f entry invs dec old changed top x.1 x.2) ++ (← backEdges invs dec old changed top xs)

def outer (xs : List Exit) : List Exit :=
  xs.filterMap fun x => match x.depth with | 0 => none | d+1 => some {x with depth := d}
def here (leave : Bool) (xs : List Exit) : List Exit := xs.filter fun x => x.depth == 0 && x.leave == leave

/-- The state after a loop: its false edge, joined with every `Break` under
    a selector that names the edge taken. -/
def leaving (n : Nat) (vers : List Nat) (site : Nat) (h away : Sym) (breaks : List Sym) : Option (Sym × Nat × List Nat) :=
  if breaks.isEmpty then some (away,0,vers) else do
    let x := Term.var (.free n .MathInt)
    let arms := (away::breaks).zipIdx.map fun (σ,k) => Arm.mk (x.eq (.int k)) h.facts.length σ
    guard (h.low n && (away::breaks).all (·.low n))
    let (τ,k,vers) ← join f (n+1) vers h arms
    return ({τ with binders := (τ.binders ++ [Var.mk n .MathInt (.exit site)]).mergeSort fun a b => decide (a.id ≤ b.id)},k+1,vers)

/-- The measure at the top. A function that may diverge has none. -/
def ranking (site : Nat) (σ : Sym) (dec : List Spec) : Option (List Obligation × List Term) :=
  if f.mayDiverge then some ([],[]) else measure p entry (some site) σ dec

/-- A loop from the generators of its head and body. -/
def loop (site : Nat) (head : Nat → List Nat → Sym → Option Out) (cond : Operand) (invs : List Clause)
    (dec : List Spec) (body : Nat → List Nat → Sym → Option Out) (changed : List Nat) (keeps : Nat → Bool)
    (n : Nat) (vers : List Nat) (σ : Sym) : Option Out := do
  let (first,_) ← establish p entry .invariantEntry site invs σ
  let (cur,xs,vers) ← cut f changed keeps σ.cur 0 n vers
  let ws ← shapes p xs
  let (ds,top) ← suppose p entry (some site) invs ⟨σ.binders ++ xs,σ.facts ++ ws ++ lengths σ.cur xs,cur⟩
  let (ms,old) ← ranking p f entry site top dec
  let n1 := n + xs.length
  guard (top.low n1 && old.all (·.low n1))
  let a ← head n1 vers top
  guard (a.exits.all fun x => x.depth != 0)
  let before := first ++ ds ++ ms ++ a.goals
  let some h := a.next | return ⟨none,outer a.exits,before,xs.length + a.used,a.vers⟩
  let n2 := n1 + a.used
  let t ← operand h cond
  guard (stays cond)
  guard (h.low n2)
  let b ← body n2 a.vers (h.assume (t.eq .yes))
  let back ← backEdges p f entry invs dec old changed top
    ((here false b.exits).map (fun x => (x.site,x.sym)) ++ b.next.toList.map (site,·))
  let n3 := n2 + b.used
  let (away,k,vers) ← leaving f n3 b.vers site h (h.assume (t.eq .no)) ((here true b.exits).map (·.sym))
  return ⟨some away,outer a.exits ++ outer b.exits,before ++ b.goals ++ back,xs.length + a.used + b.used + k,vers⟩

/-! Statements. -/

/-- Whether local `l` is an exclusive parameter. -/
def exclusive (l : Nat) : Bool := (f.params[l]?).any fun q => decide (q.mode = .RefMut)

/-- What a postcondition calls the values of the parameters now: the final
    ones of exclusive loans, and those on entry of the others. -/
def present (σ : Sym) : List (Option Term) :=
  entry.zipIdx.map fun (t,l) => if exclusive f l then σ.at l else t

/-- The postcondition at a return. -/
def promises (σ : Sym) (site : Nat) (result : Option Term) : List Clause → Option (List Obligation)
  | [] => some []
  | c::cs => do
    guard (c.origin ≠ .Refinement)
    let t ← render p ⟨present f entry σ,entry,result,[]⟩ true c.prop
    return σ.raise site .postcondition t :: (← promises σ site result cs)

/-- The precondition of a callee as claims at a call. `E` has the arguments. -/
def demands (E : Env) (σ : Sym) (site : Nat) : List Clause → Option (List Obligation)
  | [] => some []
  | c::cs => do
    guard (c.origin ≠ .Refinement)
    let t ← render p E true c.prop
    return σ.raise site .precondition t :: (← demands E σ site cs)

/-- Evaluate all actuals in the caller. Local numbers in the lemma need
    not be in declaration order. A missing or repeated parameter fails. -/
def lemmaInputs (E : Env) (σ : Sym) (site : Nat) :
    List (Option Term) → List Nat → List Spec → Option (List Obligation × Env)
  | vs, [], [] => some ([],⟨vs,vs,none,[]⟩)
  | vs, i::is, a::as => do
    let some none := vs[i]? | none
    let ds ← defined p E σ.scope a
    let v ← render p E false a
    let (rest,snap) ← lemmaInputs E σ site (vs.set i (some v)) is as
    return (σ.duties (some site) ds ++ rest,snap)
  | _, _, _ => none

/-- Calls from executable bodies only. A declaration alone never authorizes
    adding facts. Keep separate proof obligations for *every* conclusion
    in the original context, before adding any of them to the facts. -/
def instantiateLemma (E : Env) (σ : Sym) (site i : Nat) (args : List Spec) :
    Option (List Obligation × List Term) := do
  let l ← p.lemmas[i]?
  guard l.body.isSome
  let (wd,snap) ← lemmaInputs p E σ site (List.replicate l.locals.length none) l.params args
  let req ← demands p snap σ site l.requires
  let facts ← l.ensures.mapM fun e => render p snap true e.prop
  return (wd ++ req,facts)

/-- Statements with one normal successor. -/
def simple (site n : Nat) (vers : List Nat) (σ : Sym) : StmtKind → Option Out
  | .Let dst rv => do
    let d ← f.locals[dst]?
    guard (stored d.ty)
    let (claims,v,os) ← rvalue p f σ d.ty rv
    let k ← tagLimit p f σ rv
    let (τ,vers) ← define p f n vers (σ.moved os) dst v (below · k)
    return ⟨some τ,[],claims.map fun c => σ.raise site c.1 c.2,1,vers⟩
  | .Assign ⟨l,[]⟩ o => do
    guard ((f.locals[l]?).any fun d => stored d.ty)
    let v ← operand σ o
    let (τ,vers) ← define p f n vers (σ.moved [o]) l v
    return ⟨some τ,[],[],1,vers⟩
  | .Assign ⟨l,q⟩ o => do
    let v ← operand σ o
    let d ← f.locals[l]?
    let root ← σ.at l
    let (ty,_) ← project p σ d.ty root q
    guard (tyOf f o = some ty)
    let new ← rebuild p false σ d.ty root q v
    let (τ,vers) ← define p f n vers (σ.moved [o]) l new
    return ⟨some τ,[],[],1,vers⟩
  | .Drop ⟨l,q⟩ => some ⟨some (if q.isEmpty then {σ with cur := σ.cur.set l none} else σ),[],[],0,vers⟩
  | .BoundsCheck dst o q => do
    let i ← operand σ o
    let (ty,a) ← place p f σ q
    let m ← lengthTerm ty a
    guard (stays o && decide (intOf f o = some .Usize) && (f.locals[dst]?).any fun d => stored d.ty)
    let (τ,vers) ← define p f n vers σ dst i fun x => [x.lt m]
    return ⟨some τ,[],[σ.raise site .bounds (i.lt m)],1,vers⟩
  | .VariantCheck q k => do
    let (ty,a) ← place p f σ q
    let t ← variantTest p ty a k
    return ⟨some (σ.assume t),[],[σ.raise site .variant t],0,vers⟩
  | .Ghost (.Let l value) => do
    let (x,ws) ← Ghost.bind p f n vers σ.cur l value
    return ⟨some ⟨σ.binders ++ [x],σ.facts ++ ws,σ.cur⟩,[],[],1,vers.set l 1⟩
  | .Ghost (.LemmaCall i args) => do
    let (checks,facts) ← instantiateLemma p (σ.withGhosts f entry) σ site i args
    return ⟨some {σ with facts := σ.facts ++ facts},[],
            checks ++ facts.map (σ.raise site .lemmaLaw),0,vers⟩
  | .Ghost (.If cond yes no) => do
    let (atSite,prop) ← Static.assertion yes no
    let env := σ.withGhosts f entry
    let guardDs ← defined p env σ.scope cond
    let test ← render p env true cond
    let branch := σ.assume test
    let ds ← defined p env branch.scope prop
    let goal ← render p env true prop
    let joined := (σ.assume (.bin .or test test.not)).assume (test.imp goal)
    return ⟨some joined,[],σ.duties (some site) guardDs ++ branch.duties (some atSite) ds ++
      [branch.raise atSite .assertion goal],0,vers⟩
  | .Ghost (.Assert c _) => do
    let ds ← defined p (σ.withGhosts f entry) σ.scope c
    let t ← render p (σ.withGhosts f entry) true c
    return ⟨some (σ.assume t),[],σ.duties (some site) ds ++ [σ.raise site .assertion t],0,vers⟩
  | _ => none

/-- If `g` is the function itself and may not diverge, its measure at the call
    is below the one on entry. -/
def falling (site : Nat) (σ : Sym) (g : Func) (given : List (Option Term)) : Option (List Obligation) :=
  if decide (g.name.modName = f.name.modName ∧ g.name.name = f.name.name) && !f.mayDiverge then do
    let (ds,new) ← measure p given (some site) {σ with cur := given} g.decreases
    let (_,old) ← measure p entry (some site) {σ with cur := entry} f.decreases
    return ds ++ [σ.raise site .termination (descent new old)]
  else some []

/-- Whether a place of type `ty` is lent to a parameter of type `s` without a
    claim. An array is also a slice of its elements. -/
def lends (ty s : Ty) : Bool :=
  match ty,s with
  | .Refined _,_ => false
  | .Array t n,.Slice u => decide (u = t ∧ n ≤ most p t)
  | _,_ => decide (s = ty)

/-- A call-scoped byte workspace requires an ordinary callee, the exact
    slice type, an allowed size and the caller's allocation permission. -/
def scratchOK (g : Func) (ty : Ty) (n : Nat) : Bool :=
  decide (ty = .Slice (.Int .U8) ∧ Calls.scratchSize n = true ∧ n ≤ most p (.Int .U8) ∧
    g.body.isSome = true ∧ g.intrinsic.isNone = true ∧
    (.Alloc ∈ f.effects ∨ (.Io ∈ f.effects ∧ wide p = false)))

/-- A shared constant is the array literal from the constant table.
    It contributes no local, and has no write-back destination. -/
def constantTerm (xs : List Nat) : Term :=
  .node (.Array (.Int .U8) xs.length) .list (chain (xs.map fun b : Nat => .int b))

/-- The value that parameter `k` of `g` gets. -/
def passes (σ : Sym) (g : Func) (k : Nat) : ParamMode → Arg → Option Term
  | .Value,.Value o => do
    guard ((g.locals[k]?).all fun d => stored d.ty)
    operand σ o
  | .Ref,.Shared r | .RefMut,.Mut r => do
    let (ty,t) ← place p f σ r
    guard ((g.locals[k]?).any fun d => lends p ty d.ty)
    return t
  | .Ref,.Const i => do
    let d ← g.locals[k]?
    let xs ← Constant.bytes p i
    guard (d.ty = .Slice (.Int .U8) ∧ xs.length ≤ most p (.Int .U8))
    return constantTerm xs
  | .RefMut,.Scratch n => do
    let d ← g.locals[k]?
    guard (scratchOK p f g d.ty n)
    return .fill n (.int 0)
  | _,_ => none

/-- The values of the parameters from number `k` on. -/
def passed (σ : Sym) (g : Func) : Nat → List Param → List Arg → Option (List Term)
  | _,[],[] => some []
  | k,q::qs,a::as => do
    let t ← passes p f σ g k q.mode a
    let ts ← passed σ g (k+1) qs as
    return t::ts
  | _,_,_ => none

/-- The locals that an argument names. -/
def spoken : Arg → List Nat
  | .Value (.Copy l) | .Value (.Move l) => [l]
  | .Shared q | .Mut q => q.localId :: q.proj.flatMap fun | .Index l => [l] | .Range a b => [a,b] | _ => []
  | _ => []

/-- Nothing else in the call names the local of an exclusive loan. So no two
    loans have to be compared. -/
def apart (args : List Arg) : Bool :=
  (muts 0 args).all fun x => x.2.all fun q => (args.flatMap spoken).count q.localId == 1

/-- An array or a slice keeps its length. -/
def stretched (ty : Ty) (x a : Term) : List Term :=
  match ty with | .Array _ _ | .Slice _ => [(Term.len x).eq (.len a)] | _ => []

/-- The final values of the exclusive loans are the variables from `m` on. The
    result has the variables, their facts and what the callee's parameters are
    afterwards. -/
def finalVars (g : Func) (site : Nat) (ts : List Term) : Nat → Nat → Calls.Targets → List (Option Term) →
    Option (List Var × List Term × List (Option Term))
  | _,_,[],cur => some ([],[],cur)
  | m,j,(k,_)::r,cur => do
    let d ← g.locals[k]?
    let a ← ts[k]?
    let x := Term.var (.free m d.ty)
    let ws ← wf p d.ty x
    let (xs,hs,cur) ← finalVars g site ts (m+1) (j+1) r (cur.set k (some x))
    return (⟨m,d.ty,.final site j⟩::xs,ws ++ stretched d.ty x a ++ hs,cur)

/-- The new values of the lent locals, in the order of the loans, and the
    terms of the others. Each place still has the term that was lent. -/
def writeBacks (g : Func) (ts : List Term) : Nat → Calls.Targets → Sym → Option (List (Nat × Term) × List (Option Term))
  | _,[],σ => some ([],σ.cur)
  | m,(_,none)::r,σ => writeBacks g ts (m+1) r σ
  | m,(k,some ⟨l,q⟩)::r,σ => do
    let c ← f.locals[l]?
    let d ← g.locals[k]?
    let root ← σ.at l
    let (ty,b) ← project p σ c.ty root q
    guard (lends p ty d.ty && ts[k]? == some b)
    let new ← rebuild p true σ c.ty root q (.var (.free m d.ty))
    let (xs,cur) ← writeBacks g ts (m+1) r {σ with cur := σ.cur.set l none}
    return ((l,new)::xs,cur)

/-- The variable of local `l`, if the locals `ls` get the variables from `n` on. -/
def renamed (n : Nat) (ls : List Nat) (l : Nat) : Option Term :=
  (f.locals[l]?).map fun d => .var (.free (n+ls.idxOf l) d.ty)

/-- New versions of the locals `ls`. -/
def renew : List Nat → Nat → List Nat → Option (List Var × List Nat)
  | [],_,vers => some ([],vers)
  | l::ls,n,vers => do
    let d ← f.locals[l]?
    let k ← vers[l]?
    let (xs,vers) ← renew ls (n+1) (vers.set l (k+1))
    return (⟨n,d.ty,.version l k⟩::xs,vers)

def installed (n : Nat) (ls : List Nat) (cur : List (Option Term)) : List (Option Term) :=
  cur.zipIdx.map fun (t,l) => if ls.contains l then renamed f n ls l else t

def separate : List Nat → Bool
  | [] => true
  | x::xs => !xs.contains x && separate xs

/-- The variable of the result, with its facts. -/
def outcome (site n : Nat) (dst : Option Nat) (ty : Ty) : Option (List (Nat × Term) × List Var × List Term) :=
  match dst with
  | none => do
    guard (ty = .Unit)
    return ([],[],[])
  | some l => do
    let d ← f.locals[l]?
    guard (d.ty = ty ∧ stored ty)
    let x := Term.var (.free n ty)
    return ([(l,x)],[⟨n,ty,.reply site⟩],← wf p ty x)

/-- A call acts through the contract of its callee. The result and the final
    values of exclusive loans are new variables that satisfy the
    postcondition. Then the lent locals and the destination get new versions,
    in the order of their numbers. -/
def replyUsing (inputs : Option (List Term)) (site n : Nat) (vers : List Nat) (σ : Sym) (dst : Option Nat) (g : Func) (args : List Arg)
    (ghosts : List Spec) : Option Out := do
  guard (ghosts.isEmpty && (f.mayDiverge || !g.mayDiverge) && apart args)
  let ts ← inputs
  let given := ts.map some
  let asks ← demands p ⟨given,given,none,[]⟩ σ site g.requires
  let down ← falling p f entry site σ g given
  let (last,rs,ws) ← outcome p f site n dst g.ret
  let m := n + rs.length
  let (xs,hs,after) ← finalVars p g site ts m 0 (muts 0 args) given
  let more ← g.ensures.mapM fun c => render p ⟨after,given,last.head?.map (·.2),[]⟩ true c.prop
  let (news,cur) ← writeBacks p f g ts m (muts 0 args) (σ.moved (valued args))
  let learned := ws ++ hs ++ more
  let news := news ++ last
  let ls := (news.map (·.1)).mergeSort fun a b => decide (a ≤ b)
  let m := m + xs.length
  guard (separate (news.map (·.1)) && learned.all (·.low m) && news.all (·.2.low m))
  let (ys,vers) ← renew f ls m vers
  let eqs ← news.mapM fun (l,t) => (renamed f m ls l).map (·.eq t)
  return ⟨some ⟨σ.binders ++ rs ++ xs ++ ys,σ.facts ++ learned ++ eqs,installed f m ls cur⟩,[],asks ++ down,
    rs.length+xs.length+ls.length,vers⟩

/-- The ordinary fragment uses only its own argument interpreter. -/
def replyTo (site n : Nat) (vers : List Nat) (σ : Sym) (dst : Option Nat) (g : Func) (args : List Arg)
    (ghosts : List Spec) : Option Out :=
  replyUsing p f entry (passed p f σ g 0 g.params args) site n vers σ dst g args ghosts

/-- Ordinary calls still require a declaration with a body. -/
def reply (site n : Nat) (vers : List Nat) (σ : Sym) (dst : Option Nat) (i : Nat) (args : List Arg)
    (ghosts : List Spec) : Option Out := do
  let g ← p.fns[i]?
  guard g.body.isSome
  replyTo p f entry site n vers σ dst g args ghosts

/-- What the arms of a `Switch` leave together. -/
structure Fork where
  arms : List Arm := []
  exits : List Exit := []
  goals : List Obligation := []
  used : Nat := 0
  vers : List Nat

mutual
def stmt : Stmt → Nat → List Nat → Sym → Option Out
  | ⟨k,site,_⟩,n,vers,σ => if σ.low n then action site k n vers σ else none
def action (site : Nat) : StmtKind → Nat → List Nat → Sym → Option Out
  | .If c yes no,n,vers,σ => do
    let t ← operand σ c
    guard (stays c)
    let a ← block yes n vers (σ.assume (t.eq .yes))
    let b ← block no (n+a.used) a.vers (σ.assume (t.eq .no))
    let arms := a.next.toList.map (Arm.mk (t.eq .yes) (σ.facts.length+1)) ++
      b.next.toList.map (Arm.mk (t.eq .no) (σ.facts.length+1))
    let (next,k,vers) ← joined f (n+a.used+b.used) b.vers σ arms
    return ⟨next,a.exits ++ b.exits,a.goals ++ b.goals,a.used+b.used+k,vers⟩
  | .While head c invs dec body _,n,vers,σ =>
    loop p f entry site (block head) c invs dec (block body) (modifiesAll head ++ modifiesAll body)
      (summary (maskOfAll head) (maskOfAll body)).pre.keeps n vers σ
  | .Switch o as,n,vers,σ => do
    let a ← operand σ o
    let ty ← tyOf f o
    guard (orderly (as.map (·.pattern)))
    let ts ← armTests p ty a [] (as.map (·.pattern))
    let b ← arms ty a (σ.moved [o]) as ts n vers
    let (next,k,vers) ← joined f (n+b.used) b.vers (σ.moved [o]) b.arms
    return ⟨next,b.exits,b.goals,b.used+k,vers⟩
  | .Break d,_,vers,σ => some ⟨none,[⟨true,d,site,σ⟩],[],0,vers⟩
  | .Continue d,_,vers,σ => some ⟨none,[⟨false,d,site,σ⟩],[],0,vers⟩
  | .Unreachable,_,vers,σ => some ⟨none,[],[σ.raise site .unreachable (.prop false)],0,vers⟩
  | .Return none,_,vers,σ => do return ⟨none,[],← promises p f entry σ site none f.ensures,0,vers⟩
  | .Return (some o),_,vers,σ => do
    return ⟨none,[],← promises p f entry σ site (some (← operand σ o)) f.ensures,0,vers⟩
  | .Call dst (.Fn i) args ghosts,n,vers,σ =>
    match Calls.printSite p dst i args ghosts with
    | some out => do
      guard (Effect.Io ∈ f.effects)
      match out with
      | .literal _ => pure ()
      | .bytes _ => none
      | .scalar ty l =>
        let d ← f.locals[l]?
        guard (d.ty = ty ∧ (σ.at l).isSome = true)
      return {next := some σ,vers}
    | none =>
      if Calls.readSite p dst i args ghosts then do
        guard (Effect.Io ∈ f.effects ∧ f.name.modName ≠ "@builtin")
        let g ← p.fns[i]?
        replyTo p f entry site n vers σ dst g args ghosts
      else reply p f entry site n vers σ dst i args ghosts
  | k,n,vers,σ => simple p f entry site n vers σ k
def block : List Stmt → Nat → List Nat → Sym → Option Out
  | [],_,vers,σ => some ⟨some σ,[],[],0,vers⟩
  | x::xs,n,vers,σ => do
    let a ← stmt x n vers σ
    match a.next with
    | none => guard xs.isEmpty; return a
    | some τ =>
      let b ← block xs (n+a.used) a.vers τ
      return ⟨b.next,a.exits ++ b.exits,a.goals ++ b.goals,a.used+b.used,b.vers⟩
/-- The arms of a `Switch` with their tests, from the state `σ` before them. -/
def arms (ty : Ty) (a : Term) (σ : Sym) : List SwitchArm → List Term → Nat → List Nat → Option Fork
  | [],_,_,vers => some {vers}
  | ⟨pat,body⟩::as,t::ts,n,vers => do
    let (τ,m,vers) ← enterArm p f ty a n vers (σ.assume t) pat
    let x ← block body (n+m) vers τ
    let y ← arms ty a σ as ts (n+m+x.used) x.vers
    return ⟨x.next.toList.map (Arm.mk t (σ.facts.length+1)) ++ y.arms,x.exits ++ y.exits,x.goals ++ y.goals,
      m+x.used+y.used,y.vers⟩
  | _,_,_,_ => none
end

/-! Functions. -/

/-- Version 0 of every parameter, in order. -/
def params : List LocalDecl → Nat → List Var
  | [],_ => []
  | d::ds,l => ⟨l,d.ty,.version l 0⟩ :: params ds (l+1)

def start : Option Sym := do
  let xs := params (f.locals.take f.params.length) 0
  let ws ← shapes p xs
  return ⟨xs,ws,xs.map (fun x => some (.var x.name)) ++ List.replicate (f.locals.length - f.params.length) none⟩

/-- The definedness of the contract. -/
def contract : Option (List Obligation) := do
  let σ ← start p f
  let (one,pre) ← suppose p σ.cur none f.requires σ
  let n := f.params.length
  let out ← if f.ret = .Unit then some (pre,none) else do
    let x : Var := ⟨n,f.ret,.result⟩
    let ws ← wf p f.ret (.var x.name)
    some (⟨pre.binders ++ [x],pre.facts ++ ws,pre.cur⟩,some (.var x.name))
  let after ← anyLast f.params.zipIdx (n+out.2.toList.length) out.1
  let after := {after with facts := after.facts ++ lengths σ.cur (after.binders.drop out.1.binders.length)}
  let two ← ensured σ.cur out.2 f.ensures after
  let (three,_) ← measure p σ.cur none pre f.decreases
  return one ++ two ++ three
where
  /-- Some final values of the exclusive parameters. -/
  anyLast : List (Param × Nat) → Nat → Sym → Option Sym
    | [],_,σ => some σ
    | (q,l)::qs,n,σ =>
      if q.mode = .RefMut then do
        let d ← f.locals[l]?
        let x := Term.var (.free n d.ty)
        let ws ← wf p d.ty x
        anyLast qs (n+1) ⟨σ.binders ++ [⟨n,d.ty,.version l 1⟩],σ.facts ++ ws,σ.cur.set l (some x)⟩
      else anyLast qs n σ
  ensured (entry : List (Option Term)) (r : Option Term) : List Clause → Sym → Option (List Obligation)
    | [],_ => some []
    | c::cs,σ => do
      let E : Env := ⟨σ.cur,entry,r,[]⟩
      let ds ← defined p E σ.scope c.prop
      let t ← render p E true c.prop
      return σ.duties none ds ++ (← ensured entry r cs (σ.assume t))

/-- Obligations in the order of their sites. The declaration comes first. -/
def Obligation.before (a b : Obligation) : Bool :=
  match a.site,b.site with
  | none,_ => true
  | some _,none => false
  | some i,some j => decide (i ≤ j)

/-- Each variable of the obligation has a binder, and each carrier a value. -/
def Obligation.closed (g : Obligation) : Bool :=
  (g.claim :: g.hyps).all (fun t => t.free.all fun x => g.binders.any (·.name = x)) &&
    g.binders.all fun x => (zero p 64 x.ty).isSome

/-- The obligations in the order of the walk. -/
def walk : Option (List Obligation) := do
  guard (f.params.zipIdx.all fun (param,i) => param.localId == i && decide (param.mode ≠ .Ghost))
  guard (f.params.length ≤ f.locals.length ∧ f.contractCases = [] ∧ f.traitContract.isNone ∧ f.intrinsic.isNone)
  let code ← f.body
  let first ← contract p f
  let σ ← start p f
  let (_,pre) ← suppose p σ.cur none f.requires σ
  let o ← block p f σ.cur code f.params.length
    (List.replicate f.params.length 1 ++ List.replicate (f.locals.length - f.params.length) 0) pre
  guard (o.next.isNone && o.exits.isEmpty)
  let all := first ++ o.goals
  guard (all.all (·.closed p))
  return all

/-- The obligations of a function with a body. -/
def goals : Option (List Obligation) := (walk p f).map (·.mergeSort Obligation.before)
end
end Makoto.S1.Raw.Full.Goal
