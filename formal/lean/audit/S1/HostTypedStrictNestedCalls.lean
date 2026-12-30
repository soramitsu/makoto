import HostTypedStrictNestedScan

/-! A nonrecursive reference has strict carriers even when its branch
    is not taken. Self calls use the vectors in the branch selected by
    the body. These contain all recursive calls inside arguments. -/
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


def Checked (p : Schema.Program) (r : Table) (s : Site) (ds : List Image) :=
  let m := interpretation p r
  ∃ h, p.specFns[s.id]? = some h ∧ h.ret = s.ty ∧ Ready p s.id h ds ∧
    Application p m s.id ds ∧ Carrier p s.ty (returned p r s.id s.ty ds)

theorem checked (ok : check bs ids = some (p,r))
    (call : Specifications.call p r s.id s.args s.ty = true)
    (shape : result r s.id s.args.length s.ty h.body = true)
    (ready : Ready p s.id h ds) : Checked p r s ds := by
  obtain ⟨decl,idx,params,_,ret,_⟩ := declared call
  cases Option.some.inj (idx.symm.trans ready.1)
  have guarded := (Typed.inspected (typed ok)).1
  have len : ds.length = s.args.length := by rw [arity ready.2.1,params,List.length_range]
  exact ⟨h,ready.1,ret,ready,definitions guarded ready.2.2,
    strictReturn (Demands.inspected guarded).2.1 ready.1 call shape len⟩

theorem actual (checked : Checked p r s (@means (interpretation p r) p v s.args)) :
    Carrier p s.ty (@mean (interpretation p r) p v s.term) := by
  letI : Meaning := interpretation p r
  obtain ⟨_,_,_,_,_,carrier⟩ := checked
  rw [Site.term,mean]
  exact carrier

def Complete (p : Schema.Program) (r : Table) (i : Nat) (g : SpecFn) (ds : List Image) :=
  let m := interpretation p r
  let view := View.given g ds
  ∃ labels, inventory g.body = some labels ∧
    (∀ s ∈ labels, s.id ≠ i → s.id < i ∧ Checked p r s (@means m p view s.args) ∧
      Carrier p s.ty (@mean m p view s.term)) ∧
    (∀ s ∈ labels, s.id = i → ∃ children, edges p m view i g.body = some children ∧
      children.length ≤ 1 ∧ ∀ next ∈ children, Checked p r s next ∧ rank next < rank ds)

theorem nested (ok : check bs ids = some (p,r)) (ready : Ready p i g ds) :
    Complete p r i g ds := by
  obtain ⟨labels,seen,accepted⟩ := atFn ok ready.1
  refine ⟨labels,seen,?_,?_⟩
  · intro s member other
    obtain ⟨h,idx,parts⟩ := (Option.any_eq_true ..).mp (accepted s member)
    simp only [if_neg other,Bool.and_eq_true,decide_eq_true_eq] at parts
    obtain ⟨⟨call,shape⟩,lower,mode⟩ := parts
    have proved := checked ok call shape (cross (typed ok) ready idx mode)
    exact ⟨lower,proved,actual proved⟩
  intro s member same
  obtain ⟨h,idx,parts⟩ := (Option.any_eq_true ..).mp (accepted s member)
  simp only [if_pos same,Bool.and_eq_true] at parts
  obtain ⟨⟨call,shape⟩,live⟩ := parts
  rw [same] at idx
  cases Option.some.inj (idx.symm.trans ready.1)
  obtain ⟨children,seen,small,all⟩ := closed (m:=interpretation p r) (typed ok) live ready
  refine ⟨children,seen,small,fun child hit => ?_⟩
  obtain ⟨good,less⟩ := all child hit
  exact ⟨checked ok call shape (by rw [same]; exact good),less⟩

theorem fromClause (ok : check bs ids = some (p,r)) (live : Live p r v s)
    (selected : Active p r v s) :
    let m := interpretation p r
    let ds := @means m p v s.args
    ∃ g, Ready p s.id g ds ∧ Application p m s.id ds ∧ Carrier p s.ty (@mean m p v s.term) ∧
      Complete p r s.id g ds := by
  obtain ⟨g,_,_,ready,used,out⟩ := called live selected
  exact ⟨g,ready,used,out,nested ok ready⟩

#print axioms checked
#print axioms actual
#print axioms nested
#print axioms fromClause
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict.Nested
