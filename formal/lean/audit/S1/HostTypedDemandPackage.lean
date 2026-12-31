import HostTypedDemandEvidence

/-! Connect the ordered decoded declarations to the contract calls.
    Permission discharges the declared guard and checked operations
    in the body. Sort checking of the executable clauses is separate. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}
variable {args : List Value} {out : Value} {store : Store} {d : Image}
    {ty : Schema.Ty} {ids : List Nat} {code : Raw.Block}

variable {bs : List UInt8}

def body (p : Schema.Program) (r : Table) (f : Func) :=
  f.requires.all (fun c => unconditional p c.prop) &&
    f.ensures.all (fun c => approved p r f c.prop)

def scan (p : Schema.Program) (r : Table) :=
  table p && p.fns.all (fun f => f.body.isNone || body p r f)

def check (bs : List UInt8) (ids : List Nat) : Option (Schema.Program × Table) := do
  let (p,r) ← Bounds.check bs ids
  guard (scan p r)
  return (p,r)

theorem inspected (ok : check bs ids = some (p,r)) :
    Bounds.check bs ids = some (p,r) ∧ accepts p r = true ∧ table p = true ∧
    ∀ (i : Nat) (f : Func), p.fns[i]? = some f → ∀ code, f.body = some code → body p r f = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨_,_⟩,found,_,used,eq⟩ := ok
  cases eq
  have both := Bool.and_eq_true_iff.mp used
  refine ⟨found,(Bounds.inspected found).2.1,both.1,?_⟩
  intro k d idx code has
  have hit := List.all_eq_true.mp both.2 d (List.mem_of_getElem? idx)
  simpa only [has,Option.isNone_some,Bool.false_or] using hit

theorem precondition (ok : check bs ids = some (p,r)) (idx : p.fns[i]? = some f)
    (has : f.body = some code) (mem : c ∈ f.requires) :
    Admitted p (interpretation p r) (Bounds.before args) c.prop := by
  have row := (inspected ok).2.2.2 _ _ idx _ has
  exact noGuards (List.all_eq_true.mp (Bool.and_eq_true_iff.mp row).1 _ mem)

theorem postcondition (ok : check bs ids = some (p,r)) (idx : p.fns[i]? = some f)
    (has : f.body = some code) (good : Static.Admissible p f args)
    (pre : Refinements.Precondition (interpretation p r) p f args) (mem : c ∈ f.ensures) :
    Admitted p (interpretation p r) (Bounds.after f args store out) c.prop := by
  have info := inspected ok
  have row := info.2.2.2 _ _ idx _ has
  exact post info.2.1 (List.all_eq_true.mp (Bool.and_eq_true_iff.mp row).2 _ mem) good pre

theorem direct {es : List Spec} {sp : Span} (ok : check bs ids = some (p,r))
    (site : Admitted p m v ⟨.Call i es,ty,sp⟩) :
    Application p m i (@means m p v es) :=
  application (inspected ok).2.2.1 (permitted site)

theorem definitions (ok : check bs ids = some (p,r)) (site : Permit p i ds) :
    Application p m i ds :=
  application (inspected ok).2.2.1 site

theorem inhabited (ok : check bs ids = some (p,r)) (idx : p.specFns[i]? = some g) :
    ∃ ds, List.length ds = g.params.length ∧ Permit p i ds ∧ Application p m i ds := by
  have checked := List.all_eq_true.mp (inspected ok).2.2.1 g (List.mem_of_getElem? idx)
  suffices ∃ ds, List.length ds = g.params.length ∧ Permit p i ds by
    obtain ⟨es,len,ready⟩ := this
    exact ⟨es,len,ready,definitions ok ready⟩
  cases rt : route g with
  | none => simp [supports,rt] at checked
  | some role =>
    cases role with
    | free =>
      exact ⟨List.replicate g.params.length .unit,by simp,g,.free,idx,rt,trivial⟩
    | divisor =>
      exact ⟨[.int 0,.int 1],by rw [(division rt).1];rfl,g,.divisor,idx,rt,0,1,by decide,rfl⟩
    | visit =>
      have single : Inside [0] 0 := by
        refine ⟨?_,by decide⟩
        intro n lo hi
        change n < 1 at hi
        have eq : n = 0 := by omega
        subst n
        decide
      exact ⟨[row [0],.int 0],by rw [(visiting rt).1];rfl,g,.visit,idx,rt,[0],0,single,rfl⟩

#print axioms inspected
#print axioms precondition
#print axioms postcondition
#print axioms direct
#print axioms definitions
#print axioms inhabited
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
