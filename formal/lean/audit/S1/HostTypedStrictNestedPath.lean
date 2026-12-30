import HostTypedStrictNestedCalls

/-! Follow an arbitrary sequence of calls starting at a selected
    executable clause site. Recursive edges use only active branches.
    For calls to another declaration we allow every syntactic reference,
    an overapproximation which still terminates by decreasing the index. -/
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


structure Node where
  site : Site
  values : List Image

def Node.metric (n : Node) := (n.site.id,rank n.values)

def Child (p : Schema.Program) (r : Table) (target source : Node) : Prop :=
  let m := interpretation p r
  let i := source.site.id
  ∃ g labels, p.specFns[i]? = some g ∧ inventory g.body = some labels ∧
    target.site ∈ labels ∧
    (if target.site.id = i then
      ∃ children, edges p m (.given g source.values) i g.body = some children ∧
        target.values ∈ children
    else target.values = @means m p (.given g source.values) target.site.args)

variable {source target : Node}

theorem descent (ok : check bs ids = some (p,r))
    (first : Checked p r source.site source.values) (edge : Child p r target source) :
    Checked p r target.site target.values ∧
      Prod.Lex Nat.lt Nat.lt target.metric source.metric := by
  obtain ⟨g,idx,_,ready,_⟩ := first
  obtain ⟨labels,seen,other,self⟩ := nested ok ready
  obtain ⟨decl,refs,found,listed,member,used⟩ := edge
  cases Option.some.inj (found.symm.trans idx)
  cases Option.some.inj (listed.symm.trans seen)
  by_cases same : target.site.id = source.site.id
  · rw [if_pos same] at used
    obtain ⟨children,view,hit⟩ := used
    obtain ⟨_,eq,_,all⟩ := self _ member same
    cases Option.some.inj (eq.symm.trans view)
    obtain ⟨good,lower⟩ := all _ hit
    exact ⟨good,Prod.lex_def.mpr (.inr ⟨same,lower⟩)⟩
  rw [if_neg same] at used
  obtain ⟨lower,good,_⟩ := other _ member same
  exact ⟨by rw [used]; exact good,Prod.lex_def.mpr (.inl lower)⟩

theorem finite (ok : check bs ids = some (p,r))
    (first : Checked p r source.site source.values) : Acc (Child p r) source := by
  have aux : ∀ k, Acc (Prod.Lex Nat.lt Nat.lt) k →
      ∀ node : Node, node.metric = k → Checked p r node.site node.values → Acc (Child p r) node := by
    intro k acc
    induction acc with
    | intro k _ ih =>
      intro node eq valid
      apply Acc.intro
      intro child step
      obtain ⟨next,less⟩ := descent ok valid step
      rw [eq] at less
      exact ih _ less child rfl next
  exact aux source.metric ((Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.apply _) source rfl first

inductive Path (p : Schema.Program) (r : Table) (source : Node) : Node → Prop where
  | root : Path p r source source
  | step {u w : Node} (path : Path p r source u) (edge : Child p r w u) : Path p r source w

noncomputable def start (p : Schema.Program) (r : Table) (v : View) (s : Site) : Node :=
  ⟨s,@means (interpretation p r) p v s.args⟩

theorem reachable (ok : check bs ids = some (p,r)) (live : Live p r v s)
    (selected : Active p r v s) (path : Path p r (start p r v s) target) :
    Checked p r target.site target.values ∧ Acc (Child p r) target := by
  induction path with
  | root =>
    have direct : Checked p r (start p r v s).site (start p r v s).values := by
      obtain ⟨g,idx,ret,ready,used,out⟩ := called live selected
      letI : Meaning := interpretation p r
      rw [Site.term,mean] at out
      exact ⟨g,idx,ret,ready,used,out⟩
    exact ⟨direct,finite ok direct⟩
  | step _ edge ih =>
    exact ⟨(descent ok ih.1 edge).1,ih.2.inv edge⟩

#print axioms descent
#print axioms finite
#print axioms reachable
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict.Nested
