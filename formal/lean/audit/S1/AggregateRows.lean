import AggregateFields
import FlowDecode

/-! Generate an ordered declaration for each fixed-array bounds check.
    Read the check and following indexed store together, including the
    actual temporary and path. A child writes back through a fresh
    result binder and one oriented equality at the next root version. -/
namespace Makoto.S1.Aggregate
open Bridge
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

structure Obligation where
  fn : Nat
  site : Nat
  label : String
  ctx : Scope
  root : Nat
  binder : String
  path : List String
  width : Nat
  index : Nat
  via : List Nat
  prior : List Nat

def Obligation.statement (a : Obligation) :=
  a.ctx.render (int a.index ++ " < " ++ lengthOf (access a.binder a.path))

def Obligation.key (a : Obligation) := (a.fn,a.site)

def pathAt (types : List Schema.TypeDef) : Schema.Ty → List Schema.Proj →
    Option (List String × Nat)
  | .Array (.Int .U8) width,[] => some ([],width)
  | .Struct k,.Field i :: more => do
    let .Struct d ← types[k]? | none
    let f ← d.fields[i]?
    let (tail,n) ← pathAt types f.ty more
    return (("f_" ++ f.name) :: tail,n)
  | _,_ => none

def indexed : List Schema.Proj → Nat → List Schema.Proj → Bool
  | [],i,[.Index j] => i == j
  | .Field m :: fs,i,.Field n :: gs => m == n && indexed fs i gs
  | _,_,_ => false

def number (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (s == toString n)
  return n

structure State where
  ctx : Scope
  version : Nat → Nat
  goals : List Obligation
  calls : Bool
  plain : Option (List Nat)

def localName (f : Schema.Func) (i version : Nat) : Option String := do
  let .Source n 0 := (← f.locals[i]?).origin | none
  guard (identifier n)
  return "x" ++ toString version ++ "_" ++ n

def begin (shapes : List Shape) (f : Schema.Func) : Option State := do
  let ctx ← f.params.zipIdx.foldlM (fun (σ : Scope) (x,i) => do
    guard (x.localId == i && x.mode == .RefMut)
    let name ← localName f i 0
    let info ← shape shapes (← f.locals[i]?).ty
    return σ.bind name info) (⟨[],[],[],[]⟩ : Scope)
  let plain := match f.params,f.locals with
    | [_],⟨_,.Array (.Int .U8) _,_,_,_⟩::_ => some []
    | _,_ => none
  return ⟨ctx,fun _ => 0,[],false,plain⟩

def State.bump (σ : State) (i : Nat) (ctx : Scope) :=
  {σ with ctx, version := fun j => if j = i then σ.version j + 1 else σ.version j}

def store (p : Schema.Program) (shapes : List Shape) (f : Schema.Func)
    (id site slot : Nat) (index : String) (dest : Schema.Place)
    (cmd : Schema.StmtKind) (σ : State) : Option State := do
  let .Assign q (.Const (.Int value .U8)) := cmd | none
  let i := dest.localId
  guard (i < f.params.length && q.localId == i && indexed dest.proj slot q.proj)
  let k ← number index
  let v ← number value
  let ty := (← f.locals[i]?).ty
  let .Temp n := (← f.locals[slot]?).origin | none
  let slotName := "t" ++ toString n ++ "_0"
  let info ← shape shapes ty
  let (path,width) ← pathAt p.types ty dest.proj
  let old ← localName f i (σ.version i)
  let next ← localName f i (σ.version i + 1)
  guard (decide (σ.ctx.vars.map Prod.fst).Nodup)
  let root := (σ.ctx.vars.map Prod.fst).idxOf old
  let via := (σ.ctx.aliases.lookup root).toList
  let label := fullName f ++ "#s" ++ toString site ++ ".bounds.1"
  let row := Obligation.mk id site label σ.ctx root old path width k via (σ.plain.getD [])
  let new := σ.ctx.store old (access old path) slotName next path k v info
  return {(σ.bump i new) with
    goals := σ.goals ++ [row]
    plain := σ.plain.map (· ++ [k])}

def forward (p : Schema.Program) (shapes : List Shape) (f : Schema.Func)
    (id site child : Nat) (σ : State) : Option State := do
  guard (5 ≤ child && child < id && p.entry != some child)
  let actual ← p.fns[child]?
  guard (actual.params.length == 1)
  let next ← localName f 0 (σ.version 0 + 1)
  let info ← shape shapes (← f.locals[0]?).ty
  return {(σ.bump 0 (σ.ctx.call site next info)) with calls := true, plain := none}

def emit (p : Schema.Program) (shapes : List Shape) (f : Schema.Func) (id : Nat) :
    List Schema.Stmt → State → Option State
  | [⟨.Return none,_,_⟩],σ => some σ
  | ⟨.BoundsCheck dst (.Const (.Int k .Usize)) place,n,_⟩ :: a :: rest,σ => do
    emit p shapes f id rest (← store p shapes f id n dst k place a.kind σ)
  | ⟨.Call none (.Fn j) [.Mut ⟨0,[]⟩] [],n,_⟩ :: rest,σ => do
    emit p shapes f id rest (← forward p shapes f id n j σ)
  | _,_ => none

def user (f : Schema.Func) :=
  f.intrinsic.isNone && f.effects.isEmpty && !f.test && !f.isPublic && !f.inlineAlways && !f.clearRegisters &&
  !f.mayDiverge && f.requires.isEmpty && f.ensures.isEmpty && f.decreases.isEmpty &&
  f.contractCases.isEmpty && f.traitContract.isNone &&
  identifier f.name.name && identifier f.name.modName &&
  (match f.ret with | .Unit => true | _ => false)

def item (p : Schema.Program) (shapes : List Shape) (id : Nat) (f : Schema.Func) :
    Option (List Obligation × Bool) := do
  if id < 5 then
    guard (builtin id f)
    return ([],false)
  guard (user f)
  let ss ← f.body
  guard (ss.map Schema.Stmt.site == List.range ss.length)
  if p.entry == some id then
    guard (f.name.modName == "main" && f.name.name == "main" &&
      f.params.isEmpty && ss.length == 1)
  let result ← emit p shapes f id ss (← begin shapes f)
  guard (decide (result.ctx.vars.map Prod.fst).Nodup)
  return (result.goals,result.calls)

structure Generated where
  definitions : String
  goals : List Obligation
  calls : Bool

def generate (p : Schema.Program) : Option Generated := do
  guard (p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty && p.examples.isEmpty &&
    decide (p.fns.map fullName).Nodup && p.entry.any (fun i => 5 ≤ i && i < p.fns.length))
  let (shapes,defs) ← declarations p.types
  let rows ← p.fns.zipIdx.mapM (fun (f,i) => item p shapes i f)
  let gs := rows.flatMap Prod.fst
  guard (!gs.isEmpty && decide (gs.map Obligation.key).Nodup && decide (gs.map Obligation.label).Nodup)
  return ⟨defs,gs,rows.any Prod.snd⟩

theorem distinct {p : Schema.Program} {gen : Generated} (ok : generate p = some gen) :
    gen.goals ≠ [] ∧ (gen.goals.map Obligation.key).Nodup ∧
      (gen.goals.map Obligation.label).Nodup := by
  simp only [generate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,final,rfl⟩ := ok
  simp only [guard] at final
  split at final <;> try contradiction
  rename_i pass
  simpa [and_assoc] using pass

#print axioms distinct
end Makoto.S1.Aggregate
