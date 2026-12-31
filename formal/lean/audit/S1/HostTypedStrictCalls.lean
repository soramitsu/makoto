import HostTypedStrictInputs
import HostTypedStrictReturn

/-! Retain the return annotation and source location at every call in
    encounter order. At a selected call the very same argument vector
    supplies the declared guard and a strictly typed returned image. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}
variable {t : Schema.Ty} {w : IntTy} {d : Image} {bs : List UInt8} {ids : List Nat}
variable {args : List Value} {out : Value} {store : Store}
  {es : List Spec} {code : Raw.Block} {caller : Nat}
variable {sp : Span} {refs : Roots.References}

structure Site where
  id : Nat
  args : List Spec
  ty : Schema.Ty
  place : Span

def Site.term (s : Site) : Spec := ⟨.Call s.id s.args,s.ty,s.place⟩

abbrev References := List Site

def merge (x y : Option References) : Option References := do
  return (← x) ++ (← y)

mutual
def inventory : Spec → Option References
  | ⟨.Local _,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.Result,_,_⟩ | ⟨.Int _,_,_⟩
  | ⟨.IntMax _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.Bool _,_,_⟩ | ⟨.Unit,_,_⟩ => some []
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Field a _,_,_⟩
  | ⟨.View a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.Coerce a,_,_⟩ => inventory a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩ | ⟨.SeqIndex a b,_,_⟩
  | ⟨.Let ⟨_,_,_,none⟩ a b,_,_⟩ => merge (inventory a) (inventory b)
  | ⟨.If a b c,_,_⟩ | ⟨.Forall [⟨_,_,_,some (a,b)⟩] c,_,_⟩
  | ⟨.Match a [⟨.Some (some ⟨_,_,_,none⟩),b⟩,⟨.None,c⟩],_,_⟩ =>
    merge (inventory a) (merge (inventory b) (inventory c))
  | ⟨.Call i args,t,sp⟩ => merge (some [⟨i,args,t,sp⟩]) (arguments args)
  | _ => none
def arguments : List Spec → Option References
  | [] => some []
  | e :: xs => merge (inventory e) (arguments xs)
end


def domain (p : Schema.Program) (r : Table) (f : Func) (s : Site) (g : SpecFn) :=
  match route g with
  | some .free => true
  | some .visit => Roots.source f g s.args
  | some .divisor =>
    decide (r = Table.acyclic ∧ Typed.types g = [Schema.Ty.Int .I32,Schema.Ty.Int .I32]) &&
      HostReserve.VC.Package.DivRem.recognized p
  | none => false

def accepted (p : Schema.Program) (r : Table) (f : Func) (s : Site) :=
  (p.specFns[s.id]?).any fun g =>
    s.args.all (argument f) && Specifications.call p r s.id s.args s.ty &&
      result r s.id s.args.length s.ty g.body && domain p r f s g

def clause (p : Schema.Program) (r : Table) (f : Func) (c : Clause) :=
  (inventory c.prop).any fun labels =>
    decide (sites c.prop = some (labels.map Site.id)) && labels.all (accepted p r f)

def scan (p : Schema.Program) (r : Table) :=
  p.fns.all fun f => f.body.isNone || (f.requires ++ f.ensures).all (clause p r f)

def check (bs : List UInt8) (ids : List Nat) : Option (Schema.Program × Table) := do
  let (p,r) ← Roots.check bs ids
  guard (scan p r)
  return (p,r)

theorem inspected (ok : check bs ids = some (p,r)) :
    Roots.check bs ids = some (p,r) ∧ scan p r = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨_,_⟩,found,_,used,eq⟩ := ok
  cases eq
  exact ⟨found,used⟩

def Vector (p : Schema.Program) (r : Table) (v : View) (s : Site) : Prop :=
  let m := interpretation p r
  let ds := @means m p v s.args
  ∃ g, p.specFns[s.id]? = some g ∧ g.ret = s.ty ∧
    Signature p g ds ∧ ds.length = g.params.length ∧
    (Permit p s.id ds →
      Ready p s.id g ds ∧ Application p m s.id ds ∧ Carrier p g.ret (@mean m p v s.term))

variable {s : Site} {labels : References}

theorem present (hit : inventory s.term = some labels) : s ∈ labels := by
  simp only [Site.term,inventory,merge,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.some.injEq,Option.pure_def] at hit
  obtain ⟨_,rfl,_,_,rfl⟩ := hit
  exact List.mem_cons_self

theorem vector (ok : check bs ids = some (p,r)) (good : Static.Admissible p f args)
    (frame : Roots.Frame p f args v) (hit : accepted p r f s = true) : Vector p r v s := by
  have roots := (inspected ok).1
  have typed := (Roots.inspected roots).1
  have guarded := (Typed.inspected typed).1
  obtain ⟨g,idx,checks⟩ := (Option.any_eq_true ..).mp hit
  simp only [Bool.and_eq_true] at checks
  obtain ⟨⟨⟨argumentsOK,called⟩,shape⟩,_⟩ := checks
  obtain ⟨decl,found,_,_,ret,_⟩ := declared called
  cases Option.some.inj (found.symm.trans idx)
  letI : Meaning := interpretation p r
  have typedArgs := signature (m:=interpretation p r) good frame argumentsOK called idx
  refine ⟨g,idx,ret,typedArgs,arity typedArgs,fun permit => ?_⟩
  refine ⟨⟨idx,typedArgs,permit⟩,definitions guarded permit,?_⟩
  rw [ret,Site.term,mean]
  exact strictReturn (Demands.inspected guarded).2.1 idx called shape
    (Specifications.count (interpretation p r) p v s.args)

theorem value (verified : Vector p r v s)
    (selected : Admitted p (interpretation p r) v s.term) :
    Carrier p s.ty (@mean (interpretation p r) p v s.term) := by
  obtain ⟨g,_,resultType,_,_,whenReady⟩ := verified
  rw [← resultType]
  exact (whenReady (permitted selected)).2.2

#print axioms inspected
#print axioms present
#print axioms vector
#print axioms value
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict
