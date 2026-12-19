import MutDecode
import LinearFlow

/-! Two projections of one decoded table. Ukehi represents a box by
its payload. Its move still consumes a slot, and a Drop still runs,
even when neither event generates a proof obligation. -/
namespace Makoto.S1.Linear
open Bridge Mutable

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def isBox : Schema.Ty → Bool
  | .Box (.Int .U32) => true
  | _ => false

private def boxAt (f : Schema.Func) (i : Nat) : Bool :=
  f.locals[i]?.any (isBox ·.ty)

def ownerArgs (f : Schema.Func) : Live := (List.range f.params.length).filter (boxAt f)

def scalarSlots (f : Schema.Func) (slots : List Nat) :=
  slots.filter fun i => !(boxAt f i)

private def erased (f : Schema.Func) : Schema.Func :=
  { f with
    ret := if isBox f.ret then .Int .U32 else f.ret
    locals := f.locals.map fun d => if isBox d.ty then {d with ty := .Int .U32} else d }

-- Consult the original slots before erasure. A copied owner and a
-- moved scalar must both be rejected, even if their word values agree.
def moveArg (src : Schema.Func) (box : Bool) :
    Schema.Operand → Option (Schema.Operand × List Nat)
  | .Move i => if box && boxAt src i then some (.Copy i,[i]) else none
  | .Copy i => if !box && !boxAt src i then some (.Copy i,[]) else none
  | .Const c => if !box then some (.Const c,[]) else none

def actual (f g : Schema.Func) : Schema.Arg × Nat → Option (Schema.Arg × List Nat)
  | (.Value a,i) => do
    let (v,m) ← moveArg f (boxAt g i) a
    return (.Value v,m)
  | _ => none

private theorem position {f g : Schema.Func} {xs : List (Schema.Arg × Nat)}
    {ys : List (Schema.Arg × List Nat)} {a : Schema.Arg × Nat} {j : Nat}
    (compiled : xs.mapM (actual f g) = some ys) (seen : xs[j]? = some a) :
    ∃ b, ys[j]? = some b ∧ actual f g a = some b := by
  induction xs generalizing ys j with
  | nil => simp at seen
  | cons a as ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at compiled
    obtain ⟨b,head,tail,rest,rfl⟩ := compiled
    cases j with
    | zero =>
      cases seen
      exact ⟨_,rfl,head⟩
    | succ j => exact ih (ys := tail) (j := j) rest seen

-- The formal index is the original argument position, even after
-- filtering scalar inputs from the list of moved roots.
theorem moved_at {f g : Schema.Func} {args : List Schema.Arg}
    {ys : List (Schema.Arg × List Nat)} {i j : Nat} {before after : Live}
    (arity : args.length = g.params.length)
    (compiled : args.zipIdx.mapM (actual f g) = some ys)
    (consumed : consume (ys.flatMap Prod.snd) before = some after)
    (read : args[j]? = some (.Value (.Move i))) :
    j ∈ ownerArgs g ∧ ys[j]? = some (.Value (.Copy i),[i]) ∧
    i ∈ before ∧ i ∉ after ∧ (ys.flatMap Prod.snd).Nodup := by
  have pair : args.zipIdx[j]? = some (.Value (.Move i), j) := by
    simp [List.getElem?_zipIdx,read]
  obtain ⟨b,found,ok⟩ := position compiled pair
  simp only [actual,moveArg] at ok
  split at ok
  case isFalse => contradiction
  rename_i flags
  cases ok
  have member : i ∈ ys.flatMap Prod.snd :=
    List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? found,List.mem_cons_self⟩
  obtain ⟨unique,sub⟩ := consume_unique consumed
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (arity ▸ lt),
    (Bool.and_eq_true_iff.mp flags).1⟩,found,sub member,
    fun m => (consume_mem consumed i |>.mp m).2 member,unique⟩

structure Pair where
  code : Cmd
  plan : Plan
  deriving DecidableEq

private def primitive (f : Schema.Func) (q : Fn) (live : List Nat) (s : Schema.Stmt)
    (kind : Schema.StmtKind) (a : Action) (allSlots := false) :
    Option (Pair × Option Live) := do
  let inputs := if allSlots then live else scalarSlots f live
  let (op,_) ← step q inputs {s with kind}
  let next := match kind with
    | .Let i _ | .Call (some i) .. => i :: live
    | _ => live
  return (⟨.atom op,.atom a⟩,some next)

private def leaf (p : Schema.Program) (f : Schema.Func) (q : Fn)
    (live : List Nat) (s : Schema.Stmt) : Option (Pair × Option Live) :=
  match s.kind with
  | .Drop ⟨i,[]⟩ => do
    guard (boxAt f i && live.contains i)
    return (⟨.skip,.atom (.drop i)⟩,some live)
  | .Let i (.Use (.Move j)) => do
    guard (boxAt f i && boxAt f j)
    primitive f q live s (.Let i (.Use (.Copy j))) (.move j i) true
  | .Assign ⟨i,[]⟩ (.Move j) => do
    guard (boxAt f i && boxAt f j && i != j)
    primitive f q live s (.Assign ⟨i,[]⟩ (.Copy j)) (.move j i) true
  | .Let i (.Unbox (.Move j)) => do
    guard (!boxAt f i && boxAt f j)
    primitive f q live s (.Let i (.Use (.Copy j))) (.send [j] none) true
  | .Let i _ | .Assign ⟨i,[]⟩ _ => do
    guard (!boxAt f i)
    primitive f q live s s.kind (.send [] none)
  | .Ghost (.Assert ..) => primitive f q live s s.kind (.send [] none)
  | .Call dst (.Fn j) args [] => do
    let g ← p.fns[j]?
    guard (args.length == g.params.length && dst.any (boxAt f) == isBox g.ret)
    let xs ← args.zipIdx.mapM (actual f g)
    let dest := if isBox g.ret then dst else none
    primitive f q live s (.Call dst (.Fn j) (xs.map Prod.fst) [])
      (.send (xs.flatMap Prod.snd) dest) true
  | .Return none => do
    guard (!q.returnsWord)
    return (⟨.ret s.site none,.finish⟩,none)
  | .Return (some a) => do
    guard q.returnsWord
    let (v,taken) ← moveArg f (isBox f.ret) a
    let arg ← (Owned.decode (.Value v)).map Owned.Actual.value
    let ok : Bool := match arg with
      | .reg i => (wordSlots q live).contains i
      | .num _ => true
      | .flag _ => false
    guard ok
    return (⟨.ret s.site (some arg),.seq (.atom (.send taken none)) .finish⟩,none)
  | _ => none

private def parse (p : Schema.Program) (f : Schema.Func) (q : Fn) :
    Nat → List Bool → Live → List Schema.Stmt → Option (Pair × Option Live)
  | _,_,live,[] => some (⟨.skip,idle⟩,some live)
  | 0,_,_,_ :: _ => none
  | fuel+1,loops,live,s :: ss => do
    let first : Option (Pair × Option Live) := match s.kind with
      | .If test yes no => do
        let arg ← condition q live test
        let (a,ls) ← parse p f q fuel loops live yes
        let (b,rs) ← parse p f q fuel loops live no
        return (⟨.branch s.site arg a.code b.code,.either a.plan b.plan⟩,joinLive ls rs)
      | .While head test invs rank body false => do
        let words := scalarSlots f (wordSlots q live)
        let qs ← invs.mapM (clause words .here)
        guard (!rank.isEmpty)
        let ms ← rank.mapM (formula words 128 .here .math)
        let (h,next) ← parse p f q fuel (false :: loops) live head
        let ready := next.getD live
        let arg ← condition q ready test
        let (b,_) ← parse p f q fuel (true :: loops) ready body
        return (⟨.loop s.site h.code arg qs ms b.code,
          .loop (.seq h.plan (.either b.plan (.brk 0)))⟩,next)
      | .Break d =>
        if loops[d]? == some true then some (⟨.brk s.site d,.brk d⟩,none) else none
      | .Continue d =>
        if loops[d]? == some true then some (⟨.cont s.site d,.cont d⟩,none) else none
      | _ => leaf p f q live s
    let (a,state) ← first
    if ss.isEmpty then return (a,state)
    let (b,final) ← parse p f q fuel loops (← state) ss
    return (⟨.seq a.code b.code,.seq a.plan b.plan⟩,final)

structure Routine where
  fn : Fn
  start : Live
  plan : Plan
  deriving DecidableEq

def readRoutine (p : Schema.Program) (id : Nat) (f : Schema.Func) : Option Routine := do
  let e := erased f
  guard (ordinary e && f.params.all (fun param => param.mode == .Value))
  let ss ← f.body
  guard (sourceSites ss == List.range (sourceSites ss).length)
  let word ← returnWord e.ret
  let args := List.range f.params.length
  let scalar := scalarSlots f args
  let req ← f.requires.mapM (clause scalar .here)
  let ens ← f.ensures.mapM (clause scalar (.post (word && !isBox f.ret)))
  let rank ← f.decreases.mapM (formula scalar 128 .here .math)
  let base : Proc := {
    name := fullName f
    locals := e.locals.map fun d => ⟨sourceOrigin d,match d.ty with | .Bool => true | _ => false⟩
    arity := f.params.length, body := .skip, requires := req, ensures := ens
    rank := if rank.isEmpty then none else some rank }
  let writable := f.locals.zipIdx.filterMap fun (d,i) => if d.isMutable then some i else none
  let q : Fn := ⟨base,f.params.map Schema.Param.mode,writable,.skip,word⟩
  let (b,next) ← parse p f q (sourceSites ss).length [] args ss
  let funDef := {q with body := b.code}
  guard (next.isNone && Mutable.callSites id funDef)
  return ⟨funDef,ownerArgs f,b.plan⟩

inductive Item where
  | builtin | main | routine (r : Routine)
  deriving DecidableEq

def erase : Item → Mutable.Entry
  | .builtin => .builtin
  | .main => .main
  | .routine r => .proc r.fn

abbrev Table := List Item

def translate (p : Schema.Program) (id : Nat) (f : Schema.Func) : Option Item :=
  if id < 5 then
    if builtin id f then some .builtin else none
  else if p.entry = some id then
    if unitEntry f then some .main else none
  else Item.routine <$> readRoutine p id f

def balanced : Item → Bool
  | .routine r => check r.plan [] r.start == some none
  | _ => true

def interpret (p : Schema.Program) : Option Table := do
  guard (header p)
  let ds ← p.fns.zipIdx.mapM fun (f,id) => translate p id f
  guard (closed (ds.map erase) && ds.all balanced)
  return ds

def decode (j : NativeProof.CoreJson.J) : Option Table := (Schema.decode j).bind interpret

end Makoto.S1.Linear
