import HostTypedStrictNestedVectors

/-! Preserve each syntactic call and its annotation in declaration
    bodies. The two accepted quantified shapes are call-free. Other
    changes of view and unsupported forms fail the traversal. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict.Nested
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
variable {h : SpecFn} {s : Site} {next : List Image}


open HostReserve.VC.Package

mutual
def inventory : Spec → Option Strict.References
  | ⟨.Local _,_,_⟩ | ⟨.Int _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.SeqEmpty,_,_⟩ => some []
  | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩
  | ⟨.Machine .Cast _ [a],_,_⟩ | ⟨.SeqLen a,_,_⟩ => inventory a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩ | ⟨.SeqIndex a b,_,_⟩
  | ⟨.SeqPush a b,_,_⟩ => merge (inventory a) (inventory b)
  | ⟨.If a b c,_,_⟩ | ⟨.SeqUpdate a b c,_,_⟩ | ⟨.SeqSubrange a b c,_,_⟩ =>
    merge (inventory a) (merge (inventory b) (inventory c))
  | ⟨.Call i args,t,sp⟩ => merge (some [⟨i,args,t,sp⟩]) (arguments args)
  | e => if Search.sortedBody e || quantified e then some [] else none
def arguments : List Spec → Option Strict.References
  | [] => some []
  | e :: xs => merge (inventory e) (arguments xs)
end

def accepted (p : Schema.Program) (r : Table) (i : Nat) (g : SpecFn) (s : Site) :=
  (p.specFns[s.id]?).any fun h =>
    Specifications.call p r s.id s.args s.ty && result r s.id s.args.length s.ty h.body &&
      (if s.id = i then g.recursive else decide (s.id < i) && different r g h s.args)

def body (p : Schema.Program) (r : Table) (i : Nat) (g : SpecFn) :=
  (inventory g.body).any fun labels => labels.all (accepted p r i g)

def scan (p : Schema.Program) (r : Table) :=
  p.specFns.zipIdx.all fun (g,i) => body p r i g

def check (bs : List UInt8) (ids : List Nat) : Option (Schema.Program × Table) := do
  let (p,r) ← Strict.check bs ids
  guard (scan p r)
  return (p,r)

theorem inspected (ok : check bs ids = some (p,r)) :
    Strict.check bs ids = some (p,r) ∧ scan p r = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨_,_⟩,found,_,used,eq⟩ := ok
  cases eq
  exact ⟨found,used⟩

theorem typed (ok : check bs ids = some (p,r)) :
    Typed.check bs ids = some (p,r) :=
  (Roots.inspected (Strict.inspected (inspected ok).1).1).1

theorem atFn (ok : check bs ids = some (p,r)) (idx : p.specFns[i]? = some g) :
    ∃ labels, inventory g.body = some labels ∧ ∀ s ∈ labels, accepted p r i g s = true := by
  have hit := List.all_eq_true.mp (inspected ok).2 (g,i) (List.mem_zipIdx_iff_getElem?.mpr idx)
  obtain ⟨labels,found,all⟩ := (Option.any_eq_true ..).mp hit
  exact ⟨labels,found,List.all_eq_true.mp all⟩

#print axioms inspected
#print axioms typed
#print axioms atFn
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict.Nested
