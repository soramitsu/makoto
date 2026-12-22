import Scalar
import Schema

/- An interpretation of a subset of the full typed syntax. Unsupported declarations
fail the projection for the whole package. All names, sites, temporary operands,
specification expressions and table indices come from the decoded program. -/
namespace Makoto.S1.Straight

open Windows

private def word : Schema.Ty → Bool
  | .Int .U32 => true
  | _ => false

private def math : Nat → Schema.Spec → Option Expr
  | 0, _ => none
  | fuel+1, e => do
    let .MathInt := e.ty | none
    match e.kind with
    | .Lift a =>
      guard (word a.ty)
      let .Local i := a.kind | none
      return .var i
    | .Int s =>
      let .nat k ← NativeProof.CoreJson.parse s | none
      guard (toString k == s)
      return .int k
    | .Binary op a b =>
      let fn ← match op with
        | .Add => some Op.add
        | .Sub => some Op.sub
        | .Mul => some Op.mul
        | _ => none
      return .arith fn (← math fuel a) (← math fuel b)
    | _ => none

private def premise (c : Schema.Clause) : Option Fact := do
  let .Bool := c.prop.ty | none
  let .Binary op a b := c.prop.kind | none
  let l ← math 64 a
  let r ← math 64 b
  match op with
  | .Le => return .le l r
  | .Eq => return .eq l r
  | _ => none

private def equation (c : Schema.Clause) : Option Expr := do
  let .Bool := c.prop.ty | none
  let .Binary .Eq a b := c.prop.kind | none
  let .MathInt := a.ty | none
  let .Lift w := a.kind | none
  guard (word w.ty)
  let .Result := w.kind | none
  math 64 b

private def param (f : Schema.Func) (i : Nat) : Option String := do
  let p ← f.params[i]?
  guard (p.localId == i && p.mode == .Value)
  let d ← f.locals[i]?
  let .Source x 0 := d.origin | none
  return "x0_" ++ x

private def instructions (f : Schema.Func) (n : Nat) :
    List Schema.Stmt → Option (List Step × Nat × Nat)
  | [] => none
  | a :: rest => do
    match a.kind with
    | .Return (some (.Copy r)) =>
      guard (rest.isEmpty && n == f.locals.length)
      return ([],a.site,r)
    | .Let dst (.Binary op (.Copy left) (.Copy right)) =>
      guard (dst == n)
      let d ← f.locals[n]?
      let .Temp index := d.origin | none
      let fn ← match op with
        | .Add => some Op.add
        | .Sub => some Op.sub
        | .Mul => some Op.mul
        | _ => none
      let (tail,last,r) ← instructions f (n+1) rest
      return (⟨a.site,"t" ++ toString index ++ "_0",fn,left,right⟩ :: tail,last,r)
    | _ => none

inductive Decl where
  | external
  | entry
  | scalar (body : Body)

private def declaration (f : Schema.Func) : Option Decl := do
  guard (!f.test && !f.inlineAlways && !f.clearRegisters && !f.mayDiverge && f.traitContract.isNone &&
    f.contractCases.isEmpty && f.decreases.isEmpty)
  if let some op := f.intrinsic then
    guard (f.name.modName == "@builtin" && f.body.isNone &&
      f.requires.isEmpty && f.ensures.isEmpty)
    -- No interpreted body may call a builtin.
    match op with
    | .PrintInt | .PrintUint | .PrintBool | .PrintStr | .Println => return .external
    | _ => none
  else
    guard (f.effects.isEmpty && f.name.modName == "main")
    let body ← f.body
    if f.name.name == "main" then
      guard (f.params.isEmpty && f.locals.isEmpty && f.requires.isEmpty && f.ensures.isEmpty)
      let .Unit := f.ret | none
      let [s] := body | none
      let .Return none := s.kind | none
      return .entry
    else
      guard (word f.ret && f.locals.all (fun d => word d.ty && !d.ghost && !d.isMutable))
      let args ← (List.range f.params.length).mapM (param f)
      let hyps ← f.requires.mapM premise
      let [post] := f.ensures | none
      let expected ← equation post
      let (steps,last,r) ← instructions f args.length body
      let b : Body := ⟨"main::" ++ f.name.name,args,hyps,steps,last,r,expected⟩
      return .scalar b

def Decl.scoped : Decl → Bool
  | .scalar f => f.scoped
  | _ => true

def interpret (p : Schema.Program) : Option (List Decl) := do
  guard (p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.lemmas.isEmpty)
  let ds ← p.fns.mapM declaration
  let id ← p.entry
  let .entry ← ds[id]? | none
  if ds.all Decl.scoped then some ds else none

private theorem rows {fs : List Schema.Func} {ds : List Decl}
    (read : fs.mapM declaration = some ds) :
    ds.length = fs.length ∧ ∀ i : Nat, fs[i]?.bind declaration = ds[i]? := by
  induction fs generalizing ds with
  | nil =>
    simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at read
    subst ds
    simp
  | cons f tail ih =>
    rw [List.mapM_cons] at read
    obtain ⟨d,hd,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨ts,ht,last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    obtain ⟨size,sites⟩ := ih ht
    exact ⟨by simp [size],fun | 0 => hd | k+1 => sites k⟩

theorem covered {p : Schema.Program} {ds : List Decl} (ok : interpret p = some ds) :
    ds.length = p.fns.length ∧ (∀ i : Nat, p.fns[i]?.bind declaration = ds[i]?) ∧
      (∀ d ∈ ds, d.scoped = true) := by
  unfold interpret at ok
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨items,fromTable,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨id,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases d <;> try contradiction
  by_cases scope : items.all Decl.scoped = true
  · change (if items.all Decl.scoped then some items else none) = some ds at h
    rw [if_pos scope] at h
    cases h
    exact ⟨(rows fromTable).1,(rows fromTable).2,List.all_eq_true.mp scope⟩
  · change (if items.all Decl.scoped then some items else none) = some ds at h
    rw [if_neg scope] at h
    contradiction

def Decl.goals : Decl → List Goal
  | .scalar f => f.goals
  | _ => []

def function (id : Nat) : Option Decl → Function Frame Value
  | some (.scalar f) => f.function id
  | some .entry => ⟨.ret (fun _ => .unit), (· = fun _ => none),
      fun old t v => t = old ∧ v = .unit, true⟩
  | _ => ⟨.abort ⟨id,0,"invalid-entry",1⟩,fun _ => False,fun _ _ _ => False,true⟩

def program (ds : List Decl) : Program Frame Value :=
  ⟨fun id => function id ds[id]?, measureOrder fun _ => 0⟩

def Op.symbol : Op → String
  | .add => " + "
  | .sub => " - "
  | .mul => " * "

def Expr.render (names : List String) : Expr → String
  | .var i => names[i]?.getD "?"
  | .int n => "(" ++ toString n ++ " : Int)"
  | .arith op a b => "(" ++ a.render names ++ op.symbol ++ b.render names ++ ")"

def Fact.render (names : List String) : Fact → String
  | .le a b => a.render names ++ " ≤ " ++ b.render names
  | .eq a b => a.render names ++ " = " ++ b.render names
  | .both a b => "(" ++ a.render names ++ ") ∧ (" ++ b.render names ++ ")"
  | .neg f => "¬(" ++ f.render names ++ ")"

def Goal.render (g : Goal) : String :=
  let vars := String.intercalate " " (g.binders.map fun v => "(" ++ v ++ " : Int)")
  let facts := String.join (g.hyps.zipIdx.map fun (h, i) =>
    "(h" ++ toString (i+1) ++ " : " ++ h.render g.binders ++ ") →\n  ")
  let pre := if g.binders.isEmpty then "" else "∀ " ++ vars ++ ",\n  "
  pre ++ facts ++ g.claim.render g.binders

structure Inventory where
  rules : Nat
  goals : List Goal
  statements : List String
  deriving DecidableEq

def Expr.close (ρ : Env) : Expr → Expr
  | .var i => .int (ρ i)
  | .int k => .int k
  | .arith op a b => .arith op (a.close ρ) (b.close ρ)

def Fact.close (ρ : Env) : Fact → Fact
  | .le a b => .le (a.close ρ) (b.close ρ)
  | .eq a b => .eq (a.close ρ) (b.close ρ)
  | .both a b => .both (a.close ρ) (b.close ρ)
  | .neg f => .neg (f.close ρ)

theorem Expr.closed (e : Expr) (ρ σ : Env) : (e.close ρ).val σ = e.val ρ := by
  induction e <;> simp [close,val, *]

theorem Fact.closed (f : Fact) (ρ σ : Env) : (f.close ρ).holds σ ↔ f.holds ρ := by
  induction f <;> simp [close,holds,Expr.closed, *]

private def literal (v : Schema.Spec) : Option Int := do
  guard (word v.ty)
  let .Int s := v.kind | none
  let .nat k ← NativeProof.CoreJson.parse s | none
  guard (toString k == s)
  return k

def casesFor (ds : List Decl) (e : Schema.Example) : Option (List Goal) := do
  let .scalar f ← ds[e.callee]? | none
  guard (e.args.length == f.args.length)
  let args ← e.args.mapM fun a => do
    guard a.after.isNone
    literal a.before
  let z ← literal (← e.outcome)
  let ρ : Env := fun i => args[i]?.getD 0
  let fit := args.foldr (fun x t => Fact.both (within (.int x)) t) (within (.int z))
  let post := Fact.eq (.int z) (f.expected.close ρ)
  let checks := [fit] ++ f.requires.map (Fact.close ρ) ++
    [if e.positive then post else .neg post]
  let stem := e.name.modName ++ "::" ++ e.name.name ++ "#d.example."
  return checks.zipIdx.map fun (claim,i) => ⟨stem ++ toString (i+1),"example",[],[],claim⟩

def reconstruct (p : Schema.Program) (ds : List Decl) : Option Inventory := do
  let examples ← p.examples.mapM (casesFor ds)
  let gs := ds.flatMap Decl.goals ++ examples.flatten
  return ⟨2,gs,gs.map Goal.render⟩

theorem generated {p : Schema.Program} {ds : List Decl} (read : interpret p = some ds)
    {inv : Inventory} (exactList : reconstruct p ds = some inv) (valid : Valid inv.goals) :
    Forward.AllGoals (program ds) := by
  obtain ⟨examples,_,eq⟩ := Option.bind_eq_some_iff.mp exactList
  cases eq
  apply (Forward.exact _).mpr
  intro id old
  change (function id ds[id]?).pre old →
    wp _ (id,old) (function id ds[id]?).body (returns (function id ds[id]?) old) old
  cases h : ds[id]? with
  | none => intro no; contradiction
  | some item =>
    have present := List.mem_of_getElem? h
    cases item with
    | external => intro no; contradiction
    | entry => intro _; exact ⟨rfl,rfl⟩
    | scalar f =>
      apply establishes _ _ _ ((covered read).2.2 _ present)
      exact fun g mem => valid g (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,present,mem⟩))

def Accepted (p : Schema.Program) (inv : Inventory) : Prop :=
  ∃ ds, interpret p = some ds ∧ reconstruct p ds = some inv ∧ Valid inv.goals

def Correct (p : Schema.Program) : Prop :=
  ∃ ds, interpret p = some ds ∧ ds.length = p.fns.length ∧ S1.Correct (program ds)

theorem sound {p : Schema.Program} {inv : Inventory} (ok : Accepted p inv) :
    Correct p := by
  obtain ⟨ds,read,agree,valid⟩ := ok
  exact ⟨ds,read,(covered read).1,Forward.sound (generated read agree valid)⟩

theorem released {bytes : CoreBytes.Bytes} {p : Schema.Program} {inv : Inventory}
    (source : CoreBytes.Projected bytes Schema.decode p) (ok : Accepted p inv) :
    ∀ q, CoreBytes.Projected bytes Schema.decode q → Correct q := by
  intro q same
  cases source.unique same
  exact sound ok

def recover (p : Schema.Program) := (interpret p).bind (reconstruct p)

theorem from_bytes {bytes : CoreBytes.Bytes} {tree : NativeProof.CoreJson.J}
    {inv : Inventory} {depth : Nat} (serialized : CoreBytes.encode depth tree = some bytes)
    (seen : (Schema.decode tree).bind recover = some inv) (valid : Valid inv.goals) :
    (∃ p, CoreBytes.Projected bytes Schema.decode p ∧ Accepted p inv) ∧
    ∀ p, CoreBytes.Projected bytes Schema.decode p → Correct p := by
  obtain ⟨p,read,inventory⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨ds,bodies,exactList⟩ := Option.bind_eq_some_iff.mp inventory
  have projected : CoreBytes.Projected bytes Schema.decode p := ⟨depth,tree,serialized,read⟩
  have ok : Accepted p inv := ⟨ds,bodies,exactList,valid⟩
  exact ⟨⟨_,projected,ok⟩, released projected ok⟩

theorem valid_cons {g : Goal} {gs : List Goal}
    (head : ∀ ρ, Holds g.hyps ρ → g.claim.holds ρ) (tail : Valid gs) : Valid (g :: gs) := by
  intro h member
  rcases List.mem_cons.mp member with rfl | mem
  · exact head
  · exact tail h mem

end Makoto.S1.Straight
