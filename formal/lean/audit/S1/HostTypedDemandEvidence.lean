import HostTypedDemandSites
import HostTypedDemandEcho
import HostTypedDemandPartial

/-! Establish the body and the original declared preconditions from
    every admitted application. The same theorem applies at a call
    inside another checked body, with its actual computed arguments. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}

open HostReserve.VC.Package

def freeBody (p : Schema.Program) (e : Spec) :=
  basic e || Search.sortedBody e ||
    (target p 0 .free && (sum e || port e || EchoDecimal.body e))

def supports (p : Schema.Program) (g : SpecFn) : Bool :=
  match route g with
  | some .free => freeBody p g.body
  | some .divisor => DivRem.quotient g.body || (target p 2 .divisor && DivRem.remainder g.body)
  | some .visit => target p 0 .free && target p 1 .visit && visit g.body
  | none => false

def table (p : Schema.Program) := p.specFns.all (supports p)

theorem free (ok : freeBody p e = true) : Defined p m v e := by
  simp only [freeBody,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with (base|order)|⟨opened,(total|predicate)|digits⟩
  · exact simple base
  · exact sorted order
  · exact sumStep opened total
  · exact checkedPort opened predicate
  exact decimal opened digits

theorem supported (ok : supports p g = true) {role : Role}
    (rt : route g = some role) (inp : Inputs role ds) :
    Defined p m (.given g ds) g.body := by
  cases role with
  | free =>
    simp only [supports,rt] at ok
    exact free ok
  | divisor =>
    simp only [supports,rt,Bool.or_eq_true,Bool.and_eq_true] at ok
    obtain ⟨_,_,nz,rfl⟩ := inp
    rcases ok with quot|⟨other,rem⟩
    · exact quotient (division rt).1 quot nz
    exact remainder (division rt).1 rem other nz
  | visit =>
    simp only [supports,rt,Bool.and_eq_true] at ok
    obtain ⟨_,_,domain,rfl⟩ := inp
    exact visitingStep ok.1.1 ok.1.2 (visiting rt).1 domain ok.2

def Application (p : Schema.Program) (m : Meaning) (i : Nat) (ds : List Image) :=
  ∃ g, p.specFns[i]? = some g ∧
    (∀ c ∈ g.requires, (@mean m p (.given g ds) c.prop).yes) ∧
    Defined p m (.given g ds) g.body

theorem application (ok : table p = true) (permission : Permit p i ds) :
    Application p m i ds := by
  obtain ⟨decl,role,idx,rt,inp⟩ := permission
  have admittedRow := List.all_eq_true.mp ok decl (List.mem_of_getElem? idx)
  exact ⟨decl,idx,fun _ mem => discharged m ⟨decl,role,idx,rt,inp⟩ idx mem,supported admittedRow rt inp⟩

theorem nested {args : List Spec} {ty : Schema.Ty} {sp : Span}
    (ok : table p = true) (site : Defined p m v ⟨.Call i args,ty,sp⟩) :
    Args p m v args ∧ Application p m i (@means m p v args) := by
  rw [Defined] at site
  exact ⟨site.1,application ok site.2⟩

#print axioms application
#print axioms nested
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands


/-! Derive the guarded domains at the actual executable call sites.
    The legal-division conjunct is needed only for the selected Some
    arm. The total receives the value of the original byte slice. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}

open HostReserve.VC.Package
variable {args : List Value} {store : Store} {out : Value}

def argument (f : Func) (i : Nat) := decide (parameter f i = some (.Int .I32)) && !exclusive f i

theorem intArg (ok : argument f i = true) (good : Static.Admissible p f args) :
    ∃ x, finals f (inputs args) store i = .int x := by
  simp only [argument,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [finals,if_neg (by simpa using ok.2)]
  exact actual good ok.1

theorem gated (law : Follows p m) (signed : DivRem.recognized p = true)
    (xv : v.cur 0 = .int x) (yv : v.cur 1 = .int y)
    (ok : divisionClause p e = true) : Admitted p m v e := by
  letI : Meaning := m
  unfold divisionClause at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨first,callee⟩,left⟩,other⟩ := ok
  refine .matched (fun n => .binary (.direct rfl (openCall first))
    (fun test => .binary (noGuards left) (fun _ => .direct rfl ?_))) (noGuards other)
  have valid := test rfl
  have boolTy : isBool p .Bool = true := rfl
  simp only [mean,means,View.bind,xv,yv,boolTy,if_true,judgedYes] at valid
  have nz := ((DivRem.equations law signed).defined x y).mp valid
  simp only [mean,means,View.bind,xv,yv]
  exact allowed callee ⟨x,y,nz.1,rfl⟩

theorem visitCall (here : WindowsMeaning.visit f = true)
    (read : exclusive f 1 = false) (ok : visitClause p e = true)
    (good : Static.Admissible p f args)
    (pre : Refinements.Precondition m p f args) :
    Admitted p m (Bounds.after f args store out) e := by
  letI : Meaning := m
  obtain ⟨xs,k,buf,ix,inRange⟩ := visitDomain here good (Refinements.pre pre)
  unfold visitClause at ok
  split at ok <;> try contradiction
  obtain ⟨used,plain⟩ := Bool.and_eq_true_iff.mp ok
  refine .binary (noGuards plain) (fun _ => .direct rfl ?_)
  simp only [means,mean,Bounds.after,finals,read,Bool.false_eq_true,if_false,buf,ix]
  exact allowed used ⟨_,_,inRange,rfl⟩

def approved (p : Schema.Program) (r : Table) (f : Func) (e : Spec) :=
  unconditional p e ||
    (decide (r = .acyclic) && argument f 0 && argument f 1 &&
      divisionClause p e && DivRem.recognized p) ||
    (WindowsMeaning.visit f && !exclusive f 1 && visitClause p e)

theorem post (defs : accepts p r = true) (ok : approved p r f e = true)
    (good : Static.Admissible p f args)
    (pre : Refinements.Precondition (interpretation p r) p f args) :
    Admitted p (interpretation p r) (Bounds.after f args store out) e := by
  simp only [approved,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (plain|⟨⟨⟨⟨rfl,xarg⟩,yarg⟩,shape⟩,signed⟩)|⟨⟨here,read⟩,visitSite⟩
  · exact noGuards plain
  · have law : Follows p (interpretation p .acyclic) :=
      meaningFollows (Bool.and_eq_true_iff.mp defs).1
    obtain ⟨x,hx⟩ := intArg (store:=store) xarg good
    obtain ⟨y,hy⟩ := intArg (store:=store) yarg good
    exact gated law signed hx hy shape
  exact visitCall here (by simpa using read) visitSite good pre

#print axioms gated
#print axioms visitCall
#print axioms post
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands
