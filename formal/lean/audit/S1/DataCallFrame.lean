import DataCallHeap

/-! Calls of functions with bodies and of operations on vectors. The engine
    state is a stack of activations, each with its own store. A call reads its
    arguments in source order, and a return writes the exclusive loans back in
    the same order before it stores the result. An operation does all this in
    one step. The driver is unchanged. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- One activation. `views` are the parameters that look at a value which the
    caller keeps. `back` holds, for each exclusive loan, the parameter and the
    place of the caller that receives its final value. -/
structure Act where
  fid : Nat
  store : Store
  views : List Nat := []
  back : List (Nat × Place) := []
  dst : Option Nat := none

/-- `room` counts the calls that may still be nested. -/
structure State where
  live : Act
  saved : List Act := []
  room : Nat := 0

abbrev Change := Reply State Value

/-- Parameters of one mode, in order. -/
def params (m : ParamMode) : Nat → List Param → List Nat
  | _,[] => []
  | k,q::qs => if q.mode = m then k :: params m (k+1) qs else params m (k+1) qs

abbrev viewsOf (f : Func) := params .Ref 0 f.params
abbrev mutsOf (f : Func) := params .RefMut 0 f.params

def moved : Operand → List Nat
  | .Move i => [i]
  | _ => []

def taken : Rvalue → List Nat
  | .Use o | .Coerce o | .Unary _ o | .Cast o _ _ | .Repeat o _ | .Some o | .Unbox o | .Unpack o => moved o
  | .Binary _ a b => moved a ++ moved b
  | .Struct _ os | .Array os | .Variant _ _ os => os.flatMap moved
  | .Load _ | .Len _ | .None | .Tag _ => []

def named : Pattern → List Nat
  | .Some b => b.toList
  | .Bind _ bs => bs.filterMap id
  | _ => []

def claimed : Arg → List Nat
  | .Value o => moved o
  | .Mut q => [q.localId]
  | _ => []

/-- Locals whose slot a statement may change. -/
def touched : StmtKind → List Nat
  | .Let d rv => d :: taken rv
  | .Assign q o => q.localId :: moved o
  | .Drop q => [q.localId]
  | .BoundsCheck d o _ => d :: moved o
  | .RangeCheck _ lo hi a b => a :: b :: (moved lo ++ moved hi)
  | .If c _ _ => moved c
  | .Switch c arms => moved c ++ arms.flatMap fun a => named a.pattern
  | .Return (some o) => moved o
  | .Call dst _ args _ => dst.toList ++ args.flatMap claimed
  | _ => []

/-- An exclusive parameter is written like a mutable local. -/
def writable (f : Func) (l : Nat) : Bool :=
  match f.params[l]? with
  | some q => decide (q.mode = .RefMut)
  | none => ((f.locals[l]?).map (·.isMutable)).getD false

def write (f : Func) (s : Store) (q : Place) (o : Operand) : X Full.Change := do
  require (writable f q.localId)
  let (v,t) ← must (readOperand s o)
  return {data := ← must (assign t q v)}

/-- A statement that stays inside one activation. -/
def inside (f : Func) (s : Store) : StmtKind → X Full.Change
  | .Assign q o => write f s q o
  | k => Full.perform f s k

/-- Whether a type is a slice under its refinements. -/
def slices (p : Program) : Nat → Ty → Bool
  | _,.Slice _ => true
  | n+1,.Refined i => match p.types[i]? with
    | some (.Refine d) => slices p n d.base
    | _ => false
  | _,_ => false

/-- The parameters of a function whose loans are of elements. -/
def elems (p : Program) (g : Func) (k : Nat) : Bool := (g.locals[k]?).any fun d => slices p 64 d.ty

abbrev Loans := List (Nat × Place)

/-- One argument, for parameter `k`: its value, the shared loan, the exclusive
    loan, and the store of the caller afterwards. `slice` tells whether the
    parameter is a slice. Then a loan is one of elements. -/
def pass (slice : Bool) (s : Store) (k : Nat) : ParamMode → Arg → Option (Value × Loans × Loans × Store)
  | .Value,.Value o => do
    let (v,t) ← readOperand s o
    return (v,[],[],t)
  | .Ref,.Shared q => do return (← view s q slice,[(k,q)],[],s)
  | .RefMut,.Mut q => do
    let (v,t) ← take s q slice
    return (v,[],[(k,q)],t)
  | _,_ => none

def lend (e : Nat → Bool) : Store → Nat → List Param → List Arg → Option (List Value × Loans × Loans × Store)
  | s,_,[],[] => some ([],[],[],s)
  | s,k,q::qs,a::as => do
    let (v,x,y,t) ← pass (e k) s k q.mode a
    let (vs,xs,ys,u) ← lend e t (k+1) qs as
    return (v::vs,x++xs,y++ys,u)
  | _,_,_,_ => none

/-- Parameters come first and in order. Ghosts are outside the fragment. -/
def framed (g : Func) : Bool :=
  decide (g.params.length ≤ g.locals.length) &&
  (g.params.zipIdx.all fun (q,i) => q.localId == i && decide (q.mode ≠ .Ghost)) &&
  g.locals.all fun l => !l.ghost

def signature (g : Func) : Bool := g.body.isSome && framed g

/-- A shared loan must still see the same value after the later arguments. A
    later argument that moved or lent a part of it leaves a hole there. -/
def steady (e : Nat → Bool) (s : Store) (vs : List Value) (looks : Loans) : Bool :=
  looks.all fun (k,q) => decide (view s q (e k) = vs[k]?)

/-- Arguments first, then the depth limit, as in production. -/
def call (p : Program) (s : State) (dst : Option Nat) (i : Nat) (args : List Arg)
    (ghosts : List Spec) : X Change := do
  let g ← must p.fns[i]?
  require (signature g && ghosts.isEmpty)
  let (vs,looks,back,t) ← must (lend (elems p g) s.live.store 0 g.params args)
  require (steady (elems p g) t vs looks)
  require (decide (0 < s.room)) .limit
  let fresh : Store := ⟨vs ++ List.replicate (g.locals.length - vs.length) empty,[],[]⟩
  return {data := ⟨⟨i,fresh,looks.map (·.1),back,dst⟩,{s.live with store := t} :: s.saved,s.room-1⟩}

/-- The identities in the slots whose numbers `views` does not contain. -/
def seen (views : List Nat) (n : Nat) (xs : List Value) : List Nat :=
  (xs.zipIdx n).flatMap fun (v,i) => if views.contains i then [] else v.owners

def Act.ids (a : Act) : List Nat := seen a.views 0 a.store.locals

/-- The final values of the exclusive parameters, in argument order. -/
def collect (views : List Nat) : Loans → Store → Option (List (Place × Value) × Store)
  | [],t => some ([],t)
  | (k,q)::r,t => do
    guard (views.contains k = false)
    let (v,u) ← take t ⟨k,[]⟩ false
    let (vs,w) ← collect views r u
    return ((q,v)::vs,w)

/-- Index locals of the place are read again here, as in production. A place
    that still holds its array receives elements. -/
def restore (views : List Nat) : List (Place × Value) → Store → Option Store
  | [],s => some s
  | (q,v)::r,s => do
    guard (views.contains q.localId = false)
    restore views r (← give s q v)

def result (views : List Nat) (s : Store) (v : Value) : Option Nat → Option Store
  | none => do guard (v = unit); return s
  | some d => do guard (views.contains d = false); assign s ⟨d,[]⟩ v

/-- What a caller receives: the loans in order, then the result. -/
def resume (up : Act) (dst : Option Nat) (outs : List (Place × Value)) (v : Value) : Option Store := do
  result up.views (← restore up.views outs up.store) v dst

/-- A callee may leave values only in its shared parameters. Everything else
    was moved, dropped or given back. -/
def answer (p : Program) (s : State) (t : Store) (v : Value) : X Change :=
  match s.saved with
  | [] => .ok {data := {s with live := {s.live with store := t}}, result := some v}
  | up::rest => do
    let g ← must p.fns[s.live.fid]?
    let (outs,r) ← must (collect s.live.views s.live.back t)
    require ((seen s.live.views 0 r.locals).isEmpty && v.live && fits p false 64 g.ret v)
    let w ← must (resume up s.live.dst outs v)
    return {data := ⟨{up with store := {w with retired := r.retired ++ w.retired}},rest,s.room+1⟩}

/-- An operation acts on its parameters and returns at once. It takes no room
    on the stack. What it only looks at has to stay. -/
def serve (p : Program) (s : State) (op : HeapOp) (g : Func) (dst : Option Nat) (i : Nat) (args : List Arg)
    (ghosts : List Spec) : X Change := do
  require (framed g && ghosts.isEmpty)
  let (vs,looks,back,t) ← must (lend (elems p g) s.live.store 0 g.params args)
  require (steady (elems p g) t vs looks)
  let (ws,dead,v) ← must (operate op vs)
  require (looks.all fun (k,_) => decide (ws[k]? = vs[k]?))
  let rest := List.replicate (g.locals.length - vs.length) empty
  let d ← answer p ⟨⟨i,⟨vs ++ rest,[],[]⟩,looks.map (·.1),back,dst⟩,{s.live with store := t} :: s.saved,s.room⟩
    ⟨ws ++ rest,dead,[]⟩ v
  return {d with data := {d.data with room := s.room}}

/-- The console forms used in the acceptance programs. The source of a
    scalar is a copy, never a move or a loan. -/
inductive Output where
  | literal (bytes : List Nat)
  | scalar (ty : Ty) (slot : Nat)

def scalarOutput (g : Func) (name : String) (ty : Ty) (l : Nat) : Option Output := do
  guard (g.name.name == name)
  let [q] := g.params | none
  let [d] := g.locals | none
  guard (q.localId = 0 ∧ q.mode = .Value ∧ d.ghost = false ∧ d.isMutable = false)
  guard ((match d.ty, ty with
    | .Bool, .Bool => true
    | .Int a, .Int b => decide (a = b)
    | _, _ => false) = true)
  return .scalar ty l

/-- Check the complete call and the bodyless builtin, including print_str's
    special literal argument, which is not a formal parameter. -/
def output (g : Func) (dst : Option Nat) (args : List Arg) (ghosts : List Spec) : Option Output :=
  if g.body.isSome || (opOf g).isSome || dst.isSome then none else do
    guard (ghosts.isEmpty && g.name.modName == "@builtin" && g.isPublic && !g.test &&
      g.contractCases.isEmpty && g.requires.isEmpty && g.ensures.isEmpty && g.traitContract.isNone &&
      g.decreases.isEmpty && !g.mayDiverge && (match g.ret with | .Unit => true | _ => false) &&
      decide (g.effects = [.Io]))
    match g.intrinsic,args with
    | some .PrintInt,[.Value (.Copy l)] => scalarOutput g "print_int" (.Int .I64) l
    | some .PrintUint,[.Value (.Copy l)] => scalarOutput g "print_uint" (.Int .U64) l
    | some .PrintBool,[.Value (.Copy l)] => scalarOutput g "print_bool" .Bool l
    | some .PrintStr,[.Value (.Const (.Bytes bs))] =>
      guard (g.params.isEmpty && g.locals.isEmpty && g.name.name == "print_str" && bs.all (· < 256))
      return .literal bs
    | some .Println,[] =>
      guard (g.params.isEmpty && g.locals.isEmpty && g.name.name == "println")
      return .literal [10]
    | _,_ => none

theorem outputBody {g : Func} {dst : Option Nat} {args : List Arg} {ghosts : List Spec} {out : Output}
    (is : output g dst args ghosts = some out) : g.body = none ∧ opOf g = none := by
  unfold output at is
  split at is
  · contradiction
  rename_i no
  simp only [Bool.or_eq_true,not_or,Bool.not_eq_true,Option.isSome_eq_false_iff] at no
  simpa using no.1

/-- A console event observes either literal bytes or a live scalar. The data
    machine projects away output history, just as it projects away timing. -/
def Output.event (s : Store) : Output → Option (Sum (List Nat) (Ty × Value))
  | .literal bs => some (.inl bs)
  | .scalar ty l => (load s ⟨l,[]⟩).map (fun v => .inr (ty,v))

def emit (s : State) (out : Output) : X Change :=
  if (out.event s.live.store).isSome then .ok {data := s} else .error .invalid

def printSite (p : Program) (dst : Option Nat) (i : Nat) (args : List Arg) (ghosts : List Spec) : Option Output :=
  (p.fns[i]?).bind fun g => output g dst args ghosts

/-- A call of a function or of an operation. -/
def reach (p : Program) (s : State) (dst : Option Nat) (i : Nat) (args : List Arg) (ghosts : List Spec) : X Change := do
  let g ← must p.fns[i]?
  match opOf g with
  | some op => serve p s op g dst i args ghosts
  | none => match output g dst args ghosts with
    | some out => emit s out
    | none => call p s dst i args ghosts

def perform (p : Program) (s : State) (k : StmtKind) : X Change := do
  let g ← must p.fns[s.live.fid]?
  require ((touched k).all fun l => !s.live.views.contains l)
  match k with
  | .Call dst (.Fn i) args ghosts => reach p s dst i args ghosts
  | .Return arg => do
    let (v,t) ← match arg with
      | none => pure (unit,s.live.store)
      | some x => must (readOperand s.live.store x)
    answer p s t v
  | k => do
    let d ← inside g s.live.store k
    return ⟨{s with live := {s.live with store := d.data}},d.advice,d.result⟩

def branch (s : State) (c : Operand) : X Change := do
  require ((moved c).all fun l => !s.live.views.contains l)
  let d ← Full.branch s.live.store c
  return ⟨{s with live := {s.live with store := d.data}},d.advice,d.result⟩

def State.acts (s : State) : List Act := s.live :: s.saved

def shape (p : Program) (s : State) : Bool :=
  s.acts.all fun a => match p.fns[a.fid]? with
    | some g => typed p g a.store
    | none => false

/-- Whether a loan from outside gives a complete value of its type back. -/
def intact (p : Program) (g : Func) (s : Store) (k : Nat) : Bool :=
  (s.locals[k]?).any fun x => x.live && (g.locals[k]?).any fun d => fits p false 64 d.ty x

/-- The exclusive parameters of the last activation keep their final values
    for the caller outside. Nothing else is left, except what the shared ones
    look at. -/
def finish (p : Program) (s : State) (v : Value) : Bool :=
  s.saved.isEmpty && (seen (s.live.views ++ s.live.back.map (·.1)) 0 s.live.store.locals).isEmpty && v.live &&
    match p.fns[s.live.fid]? with
    | some g => fits p false 64 g.ret v && s.live.back.all fun x => intact p g s.live.store x.1
    | none => false

def engine : Engine State Value Fault where
  perform p _ := perform p
  branch := branch
  shape p _ := shape p
  finish p _ := finish p
  owned s := s.acts.flatMap Act.ids
  gone s := s.acts.flatMap fun a => a.store.retired
  held := Value.owners
  invalid := .invalid
  limit := .limit
  stuck := .trapped

end Makoto.S1.Raw.Full.Calls
