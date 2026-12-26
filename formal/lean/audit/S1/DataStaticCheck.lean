import DataStaticPlace

/-! A static checker for the Core fragment of `DataFull`. It computes, for
    every program point, which locals are initialized, which may still own a
    box, which parts were dropped, and which variant and index checks hold.
    data_static.md names the validator rule behind each definition. -/
namespace Makoto.S1.Raw.Full.Static
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- `whole` holds on every path and `maybe` on some path. A hole is a place
    that may have been dropped. Its mark says that nothing below it owns a
    box on any path. An index entry records a checked index or range, the
    place of the array, and its length if the type has one. An entry without
    a length holds only while the array at the place keeps its length. -/
structure St where
  whole : List Bool
  maybe : List Bool
  holes : List (Place × Bool) := []
  facts : List (Place × Nat) := []
  index : List (Proj × Place × Option Nat) := []
  deriving DecidableEq

def St.isWhole (st : St) (l : Nat) : Bool := (st.whole[l]?).getD false
def St.may (st : St) (l : Nat) : Bool := (st.maybe[l]?).getD true

/-- The state where two paths meet. -/
def merge (a b : St) : St :=
  let whole := List.zipWith (· && ·) a.whole b.whole
  { whole
    maybe := List.zipWith (· || ·) a.maybe b.maybe
    holes := (((a.holes ++ b.holes).filter fun h => (whole[h.1.localId]?).getD false).map fun h =>
      (h.1,h.2 && a.holes.contains (h.1,true) && b.holes.contains (h.1,true))).eraseDups
    facts := a.facts.filter b.facts.contains
    index := a.index.filter b.index.contains }

/-- Checks that read local `l` as an index end when `l` changes. -/
def St.forget (st : St) (l : Nat) : St :=
  { st with
    facts := st.facts.filter fun q => !mentions l q.1.proj
    index := st.index.filter fun e => !mentions l [e.1] && !mentions l e.2.1.proj }

/-- Everything known about `l` is replaced. A dropped part of another local
    may not depend on `l`. -/
def St.set (st : St) (l : Nat) (whole maybe : Bool) : Option St := do
  let holes := st.holes.filter fun h => h.1.localId != l
  guard (holes.all fun h => !mentions l h.1.proj)
  let u := st.forget l
  return { u with
    whole := st.whole.set l whole, maybe := st.maybe.set l maybe, holes
    facts := u.facts.filter fun q => q.1.localId != l
    index := u.index.filter fun e => e.2.2.isSome || e.2.1.localId != l }

def apart (a b : Place) : Bool :=
  a.localId != b.localId || (!covers a.proj b.proj && !covers b.proj a.proj)

/-- The root is initialized and no dropped part overlaps the place. -/
def St.ready (st : St) (q : Place) : Bool :=
  st.isWhole q.localId && st.holes.all fun h => apart h.1 q

/-- The root is initialized and no dropped part can contain the place. -/
def St.reaches (st : St) (q : Place) : Bool :=
  st.isWhole q.localId && st.holes.all fun h =>
    h.1.localId != q.localId || !(covers h.1.proj q.proj && decide (deep h.1.proj < deep q.proj))

def below (q h : Place) : Bool := q.localId == h.localId && decide (q.proj <+: h.proj)

/-- How deep a change at `q` starts. If only elements change, then the array
    itself keeps its length. A range names elements already. -/
def depth (q : Place) (elems : Bool) : Nat :=
  deep q.proj + if elems && solo q.proj then 1 else 0

/-- A write at `q` ends every fact about memory that it may contain. -/
def St.clobber (st : St) (q : Place) (elems : Bool) : St :=
  let u := st.forget q.localId
  { u with
    facts := u.facts.filter fun e => e.1.localId != q.localId || !covers q.proj e.1.proj
    index := u.index.filter fun e => e.2.2.isSome || e.2.1.localId != q.localId ||
      !covers q.proj e.2.1.proj || decide (deep e.2.1.proj < depth q elems) }

/-- A stored value fills the dropped parts at and below `q`. -/
def St.fill (st : St) (q : Place) (plain : Bool) (elems : Bool := false) : Option St := do
  guard (!mentions q.localId q.proj && st.holes.all fun h => !mentions q.localId h.1.proj)
  return { st.clobber q elems with
    maybe := st.maybe.set q.localId (st.may q.localId || !plain)
    holes := (st.holes.filter fun h => !below q h.1).map fun h => (h.1,h.2 && (plain || apart h.1 q)) }

/-- The value at `q` moves out. The place is `bare` if nothing there owns
    storage afterwards. A vector whose elements are lent still does. -/
def St.gap (st : St) (q : Place) (elems : Bool := false) (bare : Bool := true) : Option St := do
  guard (!mentions q.localId q.proj && st.holes.all fun h => !mentions q.localId h.1.proj)
  return { st.clobber q elems with
    maybe := st.maybe.set q.localId (st.may q.localId || !bare)
    holes := ((st.holes.filter fun h => !below q h.1).map fun h => (h.1,h.2 && (bare || apart h.1 q))) ++ [(q,bare)] }

variable (p : Program) (f : Func)

abbrev copies (t : Ty) : Bool := free p true 64 t
abbrev plain (t : Ty) : Bool := free p false 64 t

/-- Whether a component of the type is a linear struct. -/
def linear : Nat → Ty → Bool
  | n+1,.Option t | n+1,.Array t _ | n+1,.Slice t | n+1,.Box t | n+1,.Vec t => linear n t
  | n+1,.Struct i => match p.types[i]? with
    | some (.Struct d) => d.linear || d.fields.any fun f => linear n f.ty
    | _ => false
  | n+1,.Enum i => match p.types[i]? with
    | some (.Enum d) => d.payloads.any fun ts => ts.any (linear n)
    | _ => false
  | n+1,.Refined i => match p.types[i]? with
    | some (.Refine d) => linear n d.base
    | _ => false
  | _,_ => false

/-- No part of the type is a slice. -/
def flat : Nat → Ty → Bool
  | n+1,.Option t | n+1,.Array t _ | n+1,.Box t | n+1,.Vec t => flat n t
  | n+1,.Struct i => match p.types[i]? with
    | some (.Struct d) => d.fields.all fun f => flat n f.ty
    | _ => false
  | n+1,.Enum i => match p.types[i]? with
    | some (.Enum d) => d.payloads.all fun ts => ts.all (flat n)
    | _ => false
  | n+1,.Refined i => match p.types[i]? with
    | some (.Refine d) => flat n d.base
    | _ => false
  | _,.Slice _ => false
  | _,_ => true

/-- The referent of a loan may be a slice. No other type contains one. -/
def sliced (t : Ty) : Bool :=
  match strip p 64 t with
  | .Slice _ => true
  | _ => false

def slim (t : Ty) : Bool :=
  match strip p 64 t with
  | .Slice e => flat p 64 e
  | _ => false

def St.proves (st : St) (root : Nat) (pre : List Proj) (z : Proj) (n : Option Nat) : Bool :=
  match z with
  | .Index _ | .Range _ _ => st.index.contains (z,⟨root,pre⟩,n)
  | .Variant k => st.facts.contains (⟨root,pre⟩,k)
  | _ => false

/-- The type of a place whose index and variant steps have been checked. -/
def place (st : St) (q : Place) : Option Ty := do
  follow p (st.proves q.localId) [] (← f.locals[q.localId]?).ty q.proj

/-- The type of a place that may end in a range. The range itself is a slice. -/
def spot (st : St) (q : Place) : Option Ty :=
  match cut q.proj with
  | none => place p f st q
  | some (base,lo,hi) => do
    let (t,n) ← row p (← place p f st ⟨q.localId,base⟩)
    guard (st.proves q.localId base (.Range lo hi) n)
    return .Slice t

/-- A checked index or range of `q`, unless `q` is itself a range. -/
def St.measured (st : St) (q : Place) (z : Proj) (n : Option Nat) : St :=
  if solo q.proj then {st with index := (z,q,n) :: st.index} else st

/-- The struct around a dropped field, when all its fields were dropped. -/
def surround (st : St) (h : Place) : Option (Place × Bool) := do
  let .Field _ ← h.proj.getLast? | none
  let up : Place := ⟨h.localId,h.proj.dropLast⟩
  guard (aligned up.proj)
  let ty ← follow p (fun _ _ _ => true) [] (← f.locals[h.localId]?).ty up.proj
  let .Struct i := strip p 64 ty | none
  let some (.Struct d) := p.types[i]? | none
  let marks ← (List.range d.fields.length).mapM fun j =>
    (st.holes.find? fun x => x.1 = ⟨h.localId,up.proj ++ [.Field j]⟩).map (·.2)
  return (up,!d.linear && marks.all id)

/-- Dropping every field of a struct drops the struct. -/
def collapse (l : Nat) : Nat → St → Option St
  | 0,st => some st
  | n+1,st =>
    match st.holes.find? fun h => h.1 = ⟨l,[]⟩ with
    | some h => st.set l false !h.2
    | none =>
      match (st.holes.filter fun h => h.1.localId = l).findSome? fun h => surround p f st h.1 with
      | none => some st
      | some (up,mark) =>
        collapse l n { st with holes := (st.holes.filter fun h => !below up h.1) ++ [(up,mark)] }

def constantType (c : ConstVal) : Option Ty :=
  match c with
  | .Unit => some .Unit
  | .Bool _ => some .Bool
  | .Int _ t => if (constant c).isSome then some (.Int t) else none
  | .Bytes _ => none

def operand (st : St) : Operand → Option (Ty × St)
  | .Const c => (constantType c).map (·,st)
  | .Copy l => do
    let d ← f.locals[l]?
    guard (st.ready ⟨l,[]⟩ && copies p d.ty)
    return (d.ty,st)
  | .Move l => do
    let d ← f.locals[l]?
    guard (st.ready ⟨l,[]⟩ && !copies p d.ty)
    return (d.ty,← st.set l false false)

def operands : St → List Operand → Option (List Ty × St)
  | st,[] => some ([],st)
  | st,o::os => do
    let (t,u) ← operand p f st o
    let (ts,w) ← operands u os
    return (t::ts,w)

def variants (t : Ty) : Option Nat :=
  match strip p 64 t with
  | .Option _ => some 2
  | .Enum i => match p.types[i]? with
    | some (.Enum d) => some d.variants.length
    | _ => none
  | _ => none

def whichInt : Ty → Option IntTy
  | .Int t => some t
  | _ => none

/-- The state after a right-hand side that yields a value of type `dst`. -/
def rvalue (st : St) (dst : Ty) : Rvalue → Option St
  | .Use o => do
    let (t,u) ← operand p f st o
    guard (t = dst); return u
  | .Coerce o => do
    let (t,u) ← operand p f st o
    guard (strip p 64 t = strip p 64 dst ∧ t ≠ dst); return u
  | .Unary op o => do
    let (t,u) ← operand p f st o
    guard (t = dst)
    match op with
    | .Not => guard (t = .Bool)
    | .BitNot => guard (whichInt t).isSome
    | .Neg => guard (Data.signed (← whichInt t))
    return u
  | .Binary op left right => do
    let (a,u) ← operand p f st left
    let (b,w) ← operand p f u right
    if op = .Eq ∨ op = .Ne then guard (b = a ∧ copies p a ∧ dst = .Bool)
    else
      let i ← whichInt a
      guard (b = .Int (partner op i) ∧ dst = if compares op then .Bool else a)
    return w
  | .Cast o to _ => do
    let (t,u) ← operand p f st o
    guard ((whichInt t).isSome ∧ dst = .Int to); return u
  | .Load q => do
    let t ← place p f st q
    guard (st.ready q ∧ copies p t ∧ t = dst); return st
  | .Len q => do
    let (_,n) ← row p (← spot p f st q)
    guard (st.ready q ∧ n.all (decide <| · < 2^64) ∧ dst = .Int .Usize); return st
  | .Struct i os => do
    let (ts,u) ← operands p f st os
    let some (.Struct d) := p.types[i]? | none
    guard (ts = d.fields.map (·.ty) ∧ dst = .Struct i); return u
  | .Array os => do
    let (ts,u) ← operands p f st os
    let .Array e n := dst | none
    guard (n = os.length ∧ ts.all (· = e)); return u
  | .Repeat o n => do
    let (t,u) ← operand p f st o
    guard (dst = .Array t n ∧ (n = 1 ∨ copies p t)); return u
  | .Some o => do
    let (t,u) ← operand p f st o
    guard (dst = .Option t); return u
  | .None => do
    let .Option _ := dst | none
    return st
  | .Variant i k os => do
    let (ts,u) ← operands p f st os
    let some (.Enum d) := p.types[i]? | none
    guard (k < d.variants.length ∧ ts = (d.payloads[k]?).getD [] ∧ dst = .Enum i); return u
  | .Tag q => do
    let t ← place p f st q
    guard (st.ready q ∧ (← variants p t) ≤ 2^32 ∧ dst = .Int .U32); return st
  | .Unbox o => do
    let .Move _ := o | none
    let (t,u) ← operand p f st o
    guard (t = .Box dst); return u
  | .Unpack o => do
    let .Move _ := o | none
    let (t,u) ← operand p f st o
    let .Struct i := t | none
    let some (.Struct d) := p.types[i]? | none
    guard (d.linear ∧ d.fields.map (·.ty) = [dst]); return u

/-- A complete value of type `t` enters local `l`. A box that `l` might
    still hold would be lost. A slice is never stored as a whole. -/
def bind (st : St) (l : Nat) (t : Ty) : Option St := do
  let d ← f.locals[l]?
  guard (d.ty = t ∧ (st.may l = false ∨ plain p t) ∧ !sliced p t)
  st.set l true true

/-- A view of a slice of machine integers into an immutable ghost sequence.
    The same shape check gates the static checker and symbolic execution. -/
private def snapshotSource : Spec → Option (Nat × Ty)
  | ⟨.View ⟨.Local src,ty,_⟩,.Seq (.Int k),_⟩ =>
    if ty = .Slice (.Int k) then some (src,.Int k) else none
  | _ => none

def snapshotView (dst : Nat) (value : Spec) : Option (Nat × Ty) := do
  let (src,t) ← snapshotSource value
  let d ← f.locals[dst]?
  let s ← f.locals[src]?
  guard (f.params.length ≤ dst ∧ d.ghost = true ∧ d.isMutable = false ∧ d.ty = .Seq t)
  guard (s.ghost = false ∧ s.ty = .Slice t)
  return (src,t)

/-- Statements with one normal successor. -/
def assertion : List GhostStmt → List GhostStmt → Option (Nat × Spec)
  | [⟨.Assert c _,site,_⟩],[] => some (site,c)
  | _,_ => none

def atomic (st : St) : StmtKind → Option St
  | .Let dst rv => do
    let d ← f.locals[dst]?
    bind p f (← rvalue p f st d.ty rv) dst d.ty
  | .Assign q o => do
    let d ← f.locals[q.localId]?
    guard (d.isMutable ∧ f.params.length ≤ q.localId)
    let (t,u) ← operand p f st o
    if q.proj = [] then bind p f u q.localId t else
    guard (u.reaches q ∧ place p f u q = some t ∧ (u.holes.contains (q,true) ∨ plain p t))
    u.fill q (plain p t)
  | .Drop q => do
    let t ← spot p f st q
    guard (st.ready q ∧ !copies p t ∧ !linear p 64 t)
    if q.proj = [] then st.set q.localId false false else
    let u ← st.gap q
    collapse p f q.localId ((u.holes.map fun h => h.1.proj.length + 1).sum + 1) u
  | .BoundsCheck dst o q => do
    let (t,u) ← operand p f st o
    let (_,n) ← row p (← spot p f u q)
    guard (checked f dst ∧ t = .Int .Usize ∧ u.ready q ∧ !mentions dst q.proj ∧ dst ≠ q.localId)
    return (← bind p f u dst (.Int .Usize)).measured q (.Index dst) n
  | .RangeCheck q lo hi a b => do
    let (t,u) ← operand p f st lo
    let (t',w) ← operand p f u hi
    let (_,n) ← row p (← spot p f w q)
    guard (checked f a ∧ checked f b ∧ a ≠ b ∧ t = .Int .Usize ∧ t' = .Int .Usize ∧ w.ready q)
    guard (!mentions a q.proj ∧ !mentions b q.proj ∧ a ≠ q.localId ∧ b ≠ q.localId)
    return (← bind p f (← bind p f w a (.Int .Usize)) b (.Int .Usize)).measured q (.Range a b) n
  | .VariantCheck q k => do
    let t ← place p f st q
    guard (st.ready q ∧ k < (← variants p t))
    return if st.facts.contains (q,k) then st else {st with facts := (q,k) :: st.facts}
  | .Ghost (.Let dst value) =>
    if (snapshotView f dst value).any fun (src,_) => st.ready ⟨src,[]⟩ && !st.may dst then some st else none
  | .Ghost (.Assert ..) | .Ghost (.LemmaCall ..) => some st
  | .Ghost (.If _ yes no) => if (assertion yes no).isSome then some st else none
  | _ => none

/-- Payload fields enter their binders. A linear field needs a binder. -/
def binders (moved : Bool) : St → List (Option Nat × Ty) → Option St
  | st,[] => some st
  | st,(none,t)::r => do
    guard !(moved && linear p 64 t)
    binders moved st r
  | st,(some l,t)::r => do binders moved (← bind p f st l t) r

/-- The state in which an arm starts. -/
def arrive (moved : Bool) (t : Ty) (st : St) : Pattern → Option St
  | .Some b => do
    let .Option e := strip p 64 t | none
    guard (copies p e)
    binders p f moved st [(b,e)]
  | .Bind k bs => do
    let ts ← payload p t k
    guard (bs.length = ts.length)
    binders p f moved st (bs.zip ts)
  | .Variant k => do
    guard !(moved && ((payload p t k).getD []).any (linear p 64))
    return st
  | .Wildcard => do
    guard !(moved && linear p 64 t)
    return st
  | _ => some st

/-- Every complete value of the type is accepted by some pattern. -/
def covered (t : Ty) (ps : List Pattern) : Bool :=
  match strip p 64 t with
  | .Bool => ps.any (fun | .Bool b => b | _ => false) && ps.any (fun | .Bool b => !b | _ => false)
  | .Option _ =>
    ps.any (fun | .None => true | .Bind 0 _ => true | _ => false) &&
    ps.any (fun | .Some _ => true | .Bind 1 _ => true | _ => false)
  | .Enum i => match p.types[i]? with
    | some (.Enum d) => (List.range d.variants.length).all fun k =>
        ps.any fun | .Variant j => j == k | .Bind j _ => j == k | _ => false
    | _ => false
  | .Int i => decide (Data.bits i ≤ 16) && (List.range (2^Data.bits i)).all fun k =>
      let n : Int := if Data.signed i then (k : Int) - 2^(Data.bits i - 1) else k
      ps.any fun | .Int text => text.toInt? == some n | _ => false
  | _ => false

def wild : Pattern → Bool
  | .Wildcard => true
  | _ => false

/-- A pattern of the scrutinee's type, reduced to what it accepts. -/
def label (t : Ty) (x : Pattern) : Option Int :=
  match strip p 64 t,x with
  | .Bool,.Bool b => some (if b then 1 else 0)
  | .Option _,.None => some 0
  | .Option e,.Some _ => if copies p e then some 1 else none
  | .Option e,.Bind 1 _ => if copies p e then none else some 1
  | .Enum i,.Variant k | .Enum i,.Bind k _ => match p.types[i]? with
    | some (.Enum d) => if k < d.variants.length then some k else none
    | _ => none
  | .Int i,.Int text => do
    let n ← text.toInt?
    guard (Data.inRange i n); return n
  | _,_ => none

/-- Patterns fit the scrutinee without repetition. A wildcard comes last and
    only where another arm could be missing. -/
def tidy (t : Ty) (ps : List Pattern) : Bool :=
  let rest := ps.filter fun x => !wild x
  !(ps.dropLast.any wild) && (rest.all fun x => (label p t x).isSome) &&
    decide (rest.map (label p t)).Nodup && (rest.length == ps.length || !covered p t rest)

def exhaustive (t : Ty) (ps : List Pattern) : Bool := tidy p t ps && (ps.any wild || covered p t ps)

/-- The normal successor, and every `Break` or `Continue` that leaves the
    statement together with its depth and state. -/
structure Out where
  next : Option St
  exits : List (Bool × Nat × St) := []

def meet : List St → Option St
  | [] => none
  | x::xs => some (xs.foldl merge x)

def here (leave : Bool) (xs : List (Bool × Nat × St)) : List St :=
  xs.filterMap fun | (b,0,e) => if b = leave then some e else none | _ => none

def outer (xs : List (Bool × Nat × St)) : List (Bool × Nat × St) :=
  xs.filterMap fun | (b,d+1,e) => some (b,d,e) | _ => none

/-- One pass over a loop: the states that return to its top, the states that
    leave it, and the exits to outer loops. -/
structure Round where
  back : List St
  leave : List St
  outs : List (Bool × Nat × St)

def round (head : St → Option Out) (cond : Operand) (body : St → Option Out) (pre : St) : Option Round := do
  let h ← head pre
  guard (h.exits.all fun x => x.2.1 != 0)
  let some a := h.next | return ⟨[],[],outer h.exits⟩
  let (t,u) ← operand p f a cond
  guard (t = .Bool)
  let b ← body u
  return ⟨b.next.toList ++ here false b.exits,u :: here true b.exits,outer h.exits ++ outer b.exits⟩

/-- Iterate from the entry state until the back edges add nothing. -/
def settle (pass : St → Option Round) : Nat → St → Option Round
  | 0,_ => none
  | n+1,pre => do
    let r ← pass pre
    let next := r.back.foldl merge pre
    if next = pre then some r else settle pass n next

/-- No local may keep a box when the function returns. -/
def closed (st : St) : Bool := f.locals.zipIdx.all fun (d,l) => !st.may l || plain p d.ty

def patience : Nat := 4 * f.locals.length + 64

mutual
def stmt : Stmt → St → Option Out
  | ⟨k,_,_⟩,st => action k st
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
    let r ← settle (round p f (block head) cond (block body)) (patience f) st
    return ⟨meet r.leave,r.outs⟩
  | .Break d,st => some ⟨none,[(true,d,st)]⟩
  | .Continue d,st => some ⟨none,[(false,d,st)]⟩
  | .Unreachable,_ => some ⟨none,[]⟩
  | .Return none,st => do
    guard (f.ret = .Unit ∧ closed p f st)
    return ⟨none,[]⟩
  | .Return (some o),st => do
    let (t,u) ← operand p f st o
    guard (t = f.ret ∧ f.ret ≠ .Unit ∧ closed p f u)
    return ⟨none,[]⟩
  | k,st => (atomic p f st k).map (⟨some ·,[]⟩)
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

def begin : St :=
  let at' := List.replicate f.params.length true ++
    List.replicate (f.locals.length - f.params.length) false
  { whole := at', maybe := at' }

/-- Value parameters come first, every type unfolds within the depth of the
    store check, no type contains a slice, and the body leaves only by returning or stopping. -/
def function : Bool :=
  decide (f.params.length ≤ f.locals.length) &&
  (f.params.zipIdx.all fun (param,i) => param.localId == i && decide (param.mode = .Value)) &&
  (f.locals.all fun l => !l.ghost && bounded p 64 l.ty && flat p 64 l.ty) &&
  bounded p 64 f.ret && flat p 64 f.ret &&
  match f.body with
  | none => false
  | some code => match block p f code (begin f) with
    | some ⟨none,[]⟩ => true
    | _ => false

/-- Every function with a body is inside the fragment and well formed. An
    intrinsic declaration has no body and cannot be entered. -/
def accepts : Bool := p.fns.all fun f => f.body.isNone || function p f

end Makoto.S1.Raw.Full.Static
