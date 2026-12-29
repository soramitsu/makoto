import DataCallRun
import DataCallKeep
import DataStaticRun

/-! The static checker with calls. A function is checked on its own against
    the signatures of its callees. How arguments change the state of the
    caller is a parameter `r`, so that later modules can add loans. The other
    rules are those of `DataStaticCheck`. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- From the state before the arguments to the state after the loans returned.
    `none` refuses the call. -/
abbrev Rule := Program → Func → St → Func → List Arg → Option St

def modeOf (f : Func) (l : Nat) : Option ParamMode := (f.params[l]?).map (·.mode)

/-- Operands that a statement moves. -/
def moves : StmtKind → List Nat
  | .Let _ rv => taken rv
  | .Assign _ o => moved o
  | .BoundsCheck _ o _ => moved o
  | .If c _ _ | .Switch c _ => moved c
  | .Return (some o) => moved o
  | .Call _ _ args _ => args.flatMap fun | .Value o => moved o | _ => []
  | _ => []

/-- Nothing changes a shared parameter. An exclusive parameter is never moved. -/
def gentle (f : Func) (k : StmtKind) : Bool :=
  (touched k).all (fun l => !(viewsOf f).contains l) && (moves k).all fun l => !(mutsOf f).contains l

def roots : Arg → List Nat
  | .Value (.Copy l) | .Value (.Move l) => [l]
  | .Shared q | .Mut q => [q.localId]
  | _ => []

variable (r : Rule) (p : Program) (f : Func)

/-- Whether a parameter is a loan. Only the referent of a loan may be a slice. -/
def borrowed (l : Nat) : Bool :=
  match modeOf f l with
  | some .Ref | some .RefMut => true
  | _ => false

/-- The parameters come first, and every type is inside the fragment. -/
def declared : Bool :=
  framed f && (f.locals.zipIdx.all fun (d,l) => boundSlot p d && (flat p 64 d.ty || (borrowed f l && slim p d.ty))) &&
  bounded p 64 f.ret && flat p 64 f.ret

/-- The parameters and the result of an operation on elements of type `t`. -/
def profile (t : Ty) : HeapOp → Option (List ParamMode × List Ty × Ty)
  | .VecNew => some ([],[],.Vec t)
  | .VecPush => some ([.RefMut,.Value],[.Vec t,t],.Unit)
  | .VecPop => some ([.RefMut],[.Vec t],.Option t)
  | .VecInsert => some ([.RefMut,.Value,.Value],[.Vec t,.Int .Usize,t],.Unit)
  | .VecRemove | .VecSwapRemove => some ([.RefMut,.Value],[.Vec t,.Int .Usize],t)
  | .VecTruncate => some ([.RefMut,.Value],[.Vec t,.Int .Usize],.Unit)
  | .VecExtendFromSlice => some ([.RefMut,.Ref],[.Vec t,.Slice t],.Unit)
  | .VecReverse => some ([.RefMut],[.Slice t],.Unit)
  | .VecCapacity => some ([.Ref],[.Vec t],.Int .Usize)
  | .SliceSwap => some ([.RefMut,.Value,.Value],[.Slice t,.Int .Usize,.Int .Usize],.Unit)
  | .MemReplace => some ([.RefMut,.Value],[t,t],t)
  | .MemSwap => some ([.RefMut,.RefMut],[t,t],.Unit)
  | _ => none

/-- The element type of a declaration. -/
def subject (op : HeapOp) (g : Func) : Option Ty :=
  match op,g.locals.map (·.ty),g.ret with
  | .VecNew,_,.Vec t => some t
  | .MemReplace,t::_,_ | .MemSwap,t::_,_ => some t
  | _,.Vec t::_,_ | _,.Slice t::_,_ => some t
  | _,_,_ => none

/-- A declaration of an operation has exactly its parameters. `VecTruncate`
    drops elements, and `VecExtendFromSlice` copies them. -/
def native (g : Func) : Bool :=
  declared p g && decide (g.locals.length = g.params.length) &&
  match opOf g with
  | none => false
  | some op => (subject op g).any fun t =>
    decide (profile t op = some (g.params.map (·.mode),g.locals.map (·.ty),g.ret)) && flat p 64 t &&
    match op with
    | .VecExtendFromSlice => copies p t
    | .VecTruncate => !linear p 64 t
    | _ => true

/-- The result of type `t` enters its local. -/
def deliver (st : St) (dst : Option Nat) (t : Ty) (args : List Arg) : Option St :=
  match dst with
  | none => do
    guard (t = .Unit)
    return st
  | some l => do
    let d ← f.locals[l]?
    let .Temp _ := d.origin | none
    guard (!d.isMutable ∧ t ≠ .Unit ∧ !(args.flatMap roots).contains l)
    bind p f st l t

/-- The loans come back before the result is stored. -/
def callee (st : St) (dst : Option Nat) (i : Nat) (args : List Arg) (ghosts : List Spec) : Option St := do
  let g ← p.fns[i]?
  guard ((g.body.isSome ∨ native p g) ∧ ghosts.isEmpty)
  let u ← r p f st g args
  deliver p f u dst g.ret args

/-- Checked byte views for console output. Whole roots are live U8
    arrays or slices. A range needs the checked endpoints for this root
    and the extent of this declaration. The host rule agrees on both. -/
def byteRootType : Ty → Bool
  | .Slice t => decide (t = .Int .U8)
  | .Array t n => decide (t = .Int .U8 ∧ n < 2^64)
  | _ => false

def byteRoot (st : St) (j : Nat) : Bool :=
  st.ready ⟨j,[]⟩ && (f.locals[j]?).any (fun d => !d.ghost && byteRootType d.ty)

def byteIndex (l : Nat) : Bool :=
  (f.locals[l]?).any fun d => !d.ghost && decide (d.ty = .Int .Usize)

def byteExtent : Ty → Option Nat
  | .Array _ n => some n
  | _ => none

def readyBytes (st : St) : Place → Bool
  | ⟨j,[]⟩ => byteRoot f st j
  | ⟨j,[.Range lo hi]⟩ =>
    byteRoot f st j && byteIndex f lo && byteIndex f hi && lo != hi &&
      (f.locals[j]?).any (fun d => st.index.contains (.Range lo hi,⟨j,[]⟩,byteExtent d.ty))
  | _ => false

/-- The caller has the effect and any observed slot is initialized and
    has the right type. No loan is made and no slot changes. -/
def readyOutput (st : St) (out : Output) : Bool :=
  decide (.Io ∈ f.effects) && match out with
  | .literal _ => true
  | .bytes q => readyBytes f st q
  | .scalar ty l => (f.locals[l]?).any (fun d => decide (d.ty = ty)) && st.ready ⟨l,[]⟩

/-- Statements with one normal successor. -/
def atomic (st : St) : StmtKind → Option St
  | .Assign q o => do
    guard (writable f q.localId)
    let (t,u) ← operand p f st o
    if q.proj = [] then bind p f u q.localId t else
    guard (u.reaches q ∧ Static.place p f u q = some t ∧ (u.holes.contains (q,true) ∨ plain p t))
    u.fill q (plain p t)
  | .Call dst (.Fn i) args ghosts =>
    match printSite p dst i args ghosts with
    | some out => if readyOutput f st out then some st else none
    | none =>
      if readSite p dst i args ghosts then
        if Effect.Io ∈ f.effects then deliver p f st dst byteType [] else none
      else callee r p f st dst i args ghosts
  | k => Static.atomic p f st k

/-- At `Return` a local may not keep a box, and an exclusive parameter is
    whole again. A shared parameter still belongs to the caller. -/
def leave (st : St) : Bool := f.locals.zipIdx.all fun (d,l) =>
  match modeOf f l with
  | some .Ref => true
  | some .RefMut => st.ready ⟨l,[]⟩
  | _ => !st.may l || plain p d.ty

mutual
def stmt : Stmt → St → Option Out
  | ⟨k,_,_⟩,st => do
    guard (gentle f k)
    action k st
def action : StmtKind → St → Option Out
  | .If c yes no,st => do
    let (t,u) ← operand p f st c
    guard (t = .Bool)
    let a ← block yes u
    let b ← block no u
    return ⟨meet (a.next.toList ++ b.next.toList),a.exits ++ b.exits⟩
  | .Switch o as,st => do
    let (t,u) ← operand p f st o
    guard (exhaustive p t (as.map (·.pattern)))
    let moved := match o with | .Move _ => true | _ => false
    let all ← arms as moved t u
    return ⟨meet (all.filterMap (·.next)),all.flatMap (·.exits)⟩
  | .While head cond _ _ body _,st => do
    let z ← settle (round p f (block head) cond (block body)) (patience f) st
    return ⟨meet z.leave,z.outs⟩
  | .Break d,st => some ⟨none,[(true,d,st)]⟩
  | .Continue d,st => some ⟨none,[(false,d,st)]⟩
  | .Unreachable,_ => some ⟨none,[]⟩
  | .Return none,st => do
    guard (f.ret = .Unit ∧ leave p f st)
    return ⟨none,[]⟩
  | .Return (some o),st => do
    let (t,u) ← operand p f st o
    guard (t = f.ret ∧ f.ret ≠ .Unit ∧ leave p f u)
    return ⟨none,[]⟩
  | k,st => (atomic r p f st k).map (⟨some ·,[]⟩)
def block : List Stmt → St → Option Out
  | [],st => some ⟨some st,[]⟩
  | x::xs,st => do
    let a ← stmt x st
    match a.next with
    | none => guard xs.isEmpty; return a
    | some u =>
      let b ← block xs u
      return ⟨b.next,a.exits ++ b.exits⟩
def arms : List SwitchArm → Bool → Ty → St → Option (List Out)
  | [],_,_,_ => some []
  | x::xs,moved,t,st => do
    let a ← arm x moved t st
    let r ← arms xs moved t st
    return a::r
def arm : SwitchArm → Bool → Ty → St → Option Out
  | ⟨pat,body⟩,moved,t,st => do
    let u ← arrive p f moved t st pat
    block body u
end

/-- As before, with parameters of any mode but `Ghost`. -/
def function : Bool :=
  declared p f &&
  match f.body with
  | none => false
  | some code => match block r p f code (begin f) with
    | some ⟨none,[]⟩ => true
    | _ => false

def accepts : Bool := p.fns.all fun f => f.body.isNone || function r p f

theorem slicesIff {n : Nat} {t : Ty} : slices p n t = (match strip p n t with | .Slice _ => true | _ => false) := by
  induction n generalizing t with
  | zero => cases t <;> rfl
  | succ n ih =>
    cases t <;> try rfl
    rename_i i
    simp only [slices,strip]
    split
    · rename_i found
      simp only [found]; exact ih
    · rename_i none
      split <;> simp_all

/-! Value arguments. -/

/-- The operands of a call without loans. -/
def operandsOf : List Arg → Option (List Operand)
  | [] => some []
  | .Value o::as => (operandsOf as).map (o::·)
  | _ => none

/-- Every parameter takes a value of its own type. -/
def values : Rule := fun p f st g args => do
  let os ← operandsOf args
  let (ts,u) ← operands p f st os
  guard (g.params.all (fun q => decide (q.mode = .Value)) ∧ ts = (g.locals.take g.params.length).map (·.ty) ∧
    ts.length = g.params.length)
  return u

end Makoto.S1.Raw.Full.Calls
