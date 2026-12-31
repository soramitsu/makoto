import HostTypedDemandInputs

/-! The first invocation of sum, decimal or total uses its exact
    checked argument expressions. Any parameters read via old or
    current are obtained from the corresponding snapshot. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Roots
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

def source (f : Func) (g : SpecFn) : List Spec → Bool
  | [⟨.View ⟨.Local 0,_,_⟩,_,_⟩] | [⟨.View ⟨.Old ⟨.Local 0,_,_⟩,_,_⟩,_,_⟩] =>
    decide (parameter f 0 = some (Slice .U64) ∧ types g = [.Seq (.Int .U64)] ∧ route g = some .free)
  | [⟨.View ⟨.Local 0,_,_⟩,_,_⟩,⟨.SeqLen _,_,_⟩] =>
    decide (parameter f 0 = some (Slice .U8) ∧ types g = [.Seq (.Int .U8),.MathInt] ∧
      route g = some .free)
  | [⟨.View ⟨.Old ⟨.Local 0,_,_⟩,_,_⟩,_,_⟩,⟨.Lift ⟨.Local 1,_,_⟩,_,_⟩] =>
    decide (parameter f 0 = some (Slice .U8) ∧ types g = [.Seq (.Int .U8),.MathInt] ∧
      route g = some .visit ∧ exclusive f 1 = false ∧ WindowsMeaning.visit f = true)
  | _ => false

theorem initial (typed : Typed.check bs ids = some (p,r)) (idx : p.specFns[i]? = some g)
    (good : Static.Admissible p f args) (pre : Refinements.Precondition m p f args)
    (frame : Frame p f args v) (hit : source f g es = true) :
    Ready p i g (@means m p v es) := by
  letI : Meaning := m
  have order := of_decide_eq_true (Bool.and_eq_true_iff.mp (atFn typed idx).1).1
  unfold source at hit
  split at hit <;> try contradiction
  all_goals
    obtain ⟨param,kind,role⟩ := of_decide_eq_true hit
    simp only [means,mean]
    refine ⟨idx,⟨order,?_⟩,?_⟩
  · rw [kind]
    exact ⟨frame.now _ param,trivial⟩
  · exact ⟨g,.free,idx,role,trivial⟩
  · rw [kind]
    exact ⟨frame.saved _ param,trivial⟩
  · exact ⟨g,.free,idx,role,trivial⟩
  · rw [kind]
    exact ⟨frame.now _ param,Fit.math,trivial⟩
  · exact ⟨g,.free,idx,role,trivial⟩
  · obtain ⟨_,fixed,visitOK⟩ := role
    obtain ⟨_,_,_,num,_⟩ := visitDomain visitOK good (Refinements.pre pre)
    rw [kind,frame.fixed 1 fixed,num]
    exact ⟨frame.saved _ param,Fit.math,trivial⟩
  obtain ⟨rt,fixed,visitOK⟩ := role
  obtain ⟨xs,n,seq,num,domain⟩ := visitDomain visitOK good (Refinements.pre pre)
  rw [frame.old,frame.fixed 1 fixed,seq,num]
  exact ⟨g,.visit,idx,rt,xs,n,domain,rfl⟩

def fetch (p : Schema.Program) (f : Func) (site : Nat × List Spec) :=
  (p.specFns[site.1]?).any fun g => !g.recursive || source f g site.2

theorem fetched (typed : Typed.check bs ids = some (p,r)) (idx : p.specFns[i]? = some g)
    (live : g.recursive = true) (good : Static.Admissible p f args)
    (pre : Refinements.Precondition m p f args)
    (frame : Frame p f args v) (hit : fetch p f (i,es) = true) :
    Ready p i g (@means m p v es) := by
  simp only [fetch,idx,Option.any_some,live,Bool.not_true,Bool.false_or] at hit
  exact initial typed idx good pre frame hit

#print axioms initial
#print axioms fetched
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Roots


/-! Keep a complete ordered list of the original call argument
    expressions. Require exact agreement with the independently
    collected target identifiers, including under binders. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Roots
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

abbrev References := List (Nat × List Spec)

def merge (x y : Option References) : Option References := do
  return (← x) ++ (← y)

mutual
def listed : Spec → Option References
  | ⟨.Local _,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.Result,_,_⟩ | ⟨.Int _,_,_⟩
  | ⟨.IntMax _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.Bool _,_,_⟩ | ⟨.Unit,_,_⟩ => some []
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Field a _,_,_⟩
  | ⟨.View a,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.Coerce a,_,_⟩ => listed a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩ | ⟨.SeqIndex a b,_,_⟩
  | ⟨.Let ⟨_,_,_,none⟩ a b,_,_⟩ => merge (listed a) (listed b)
  | ⟨.If a b c,_,_⟩ | ⟨.Forall [⟨_,_,_,some (a,b)⟩] c,_,_⟩
  | ⟨.Match a [⟨.Some (some ⟨_,_,_,none⟩),b⟩,⟨.None,c⟩],_,_⟩ =>
    merge (listed a) (merge (listed b) (listed c))
  | ⟨.Call i args,_,_⟩ => merge (some [(i,args)]) (arguments args)
  | _ => none
def arguments : List Spec → Option References
  | [] => some []
  | e :: xs => merge (listed e) (arguments xs)
end

def clause (p : Schema.Program) (f : Func) (c : Clause) := (listed c.prop).any fun refs =>
  decide (sites c.prop = some (refs.map Prod.fst)) && refs.all (fetch p f)

def scan (p : Schema.Program) := p.fns.all fun f =>
  f.body.isNone || (f.requires ++ f.ensures).all (clause p f)

def check (bs : List UInt8) (ids : List Nat) : Option (Schema.Program × Table) := do
  let (p,r) ← Typed.check bs ids
  guard (scan p)
  return (p,r)

theorem inspected (ok : check bs ids = some (p,r)) :
    Typed.check bs ids = some (p,r) ∧ scan p = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨_,_⟩,found,_,used,eq⟩ := ok
  cases eq
  exact ⟨found,used⟩

theorem present {s : Span} {refs : References}
    (hit : listed ⟨.Call i es,t,s⟩ = some refs) : (i,es) ∈ refs := by
  simp only [listed,merge,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,
    Option.pure_def] at hit
  obtain ⟨_,rfl,_,_,rfl⟩ := hit
  exact List.mem_cons_self

theorem complete (ok : check bs ids = some (p,r)) (idx : p.fns[caller]? = some f)
    (has : f.body = some code) (mem : c ∈ f.requires ++ f.ensures) :
    ∃ refs, listed c.prop = some refs ∧ sites c.prop = some (refs.map Prod.fst) ∧
      ∀ site ∈ refs, fetch p f site = true := by
  have hit := List.all_eq_true.mp (inspected ok).2 f (List.mem_of_getElem? idx)
  simp only [has,Option.isNone_some,Bool.false_or] at hit
  obtain ⟨refs,all,both⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp hit c mem)
  have pair := Bool.and_eq_true_iff.mp both
  exact ⟨refs,all,of_decide_eq_true pair.1,List.all_eq_true.mp pair.2⟩

theorem entrance {refs : References} (ok : check bs ids = some (p,r)) (idx : p.fns[caller]? = some f)
    (has : f.body = some code) (mem : c ∈ f.requires ++ f.ensures)
    (calls : listed c.prop = some refs) (inside : (i,es) ∈ refs)
    (decl : p.specFns[i]? = some g) (active : g.recursive = true)
    (good : Static.Admissible p f args) (pre : Refinements.Precondition m p f args)
    (frame : Frame p f args v) :
    Ready p i g (@means m p v es) := by
  obtain ⟨_,all,_,every⟩ := complete ok idx has mem
  cases Option.some.inj (all.symm.trans calls)
  exact fetched (inspected ok).1 decl active good pre frame (every _ inside)

#print axioms inspected
#print axioms present
#print axioms complete
#print axioms entrance
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Roots
