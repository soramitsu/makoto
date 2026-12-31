import HostProjectedDutyRender

/-! Relate every checked sequence read to the actual subscript
    of the original specification. Each selected conditional arm
    uses the truth of its condition at that valuation. -/
namespace Makoto.S1.HostReserve.Projected.Duty
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {site used : Nat} {loc : Schema.Span} {x y : Window} {inputs : List Arg}
    {ghosts : List Spec} {dst : Option Nat} {vs : List Full.Value} {st : Callee.Stack}
    {bytes : List UInt8} {code : Block} {paths : List Post.Path} {tgt : Config Window}
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {gs : List Goal.Obligation}
    {v : Goal.View} {ρ : Goal.Valuation} {e l h : Spec} {term : Goal.Term} {σ τ : Goal.Sym}
    {cs : List Clause} {view : Nat → Goal.Image} {env : Lengths.Origin} {stack : Spine Window}

variable [Goal.Meaning]

theorem selected (shown : Goal.Shows p ρ E v) {ty : Schema.Ty}
    (test : Interpreted p E ρ v e) (a : Interpreted p E ρ v l)
    (b : Interpreted p E ρ v h) :
    Interpreted p E ρ v ⟨.If e l h,ty,loc⟩ := by
  intro S T ds ok
  simp only [Goal.duties,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,one,_,cond,_,_,left,_,_,right,rfl,rfl⟩ := ok
  obtain ⟨rfl,safe⟩ := test one
  refine ⟨rfl,fun ok base => ?_⟩
  obtain ⟨both,last⟩ := splitDuties ok
  obtain ⟨first,more⟩ := splitDuties both
  rw [Safe]
  exact ⟨safe first base,fun yes => (a left).2 more (assume base ((present shown cond).mpr yes)),
    fun no => (b right).2 last
      (assume base (Goal.Term.holdsNot.mpr fun x => no ((present shown cond).mp x)))⟩

theorem index (shown : Goal.Shows p ρ E v) {ty : Schema.Ty}
    (a : Interpreted p E ρ v l) (b : Interpreted p E ρ v h) :
    Interpreted p E ρ v ⟨.SeqIndex l h,ty,loc⟩ := by
  intro S T ds ok
  simp only [Goal.duties,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,first,_,_,second,seq,source,ix,key,rfl,rfl⟩ := ok
  obtain ⟨rfl,left⟩ := a first
  obtain ⟨rfl,right⟩ := b second
  refine ⟨rfl,fun ok base => ?_⟩
  obtain ⟨both,last⟩ := splitDuties ok
  obtain ⟨one,two⟩ := splitDuties both
  rw [Safe]
  refine ⟨left one base,right two base,?_⟩
  have hx : ix.val p ρ = Goal.mean p v h := Goal.renders h shown key
  have hs : seq.val p ρ = Goal.mean p v l := Goal.renders l shown source
  simpa only [Goal.Term.inside,Goal.Term.and,Goal.Term.le,Goal.Term.lt,Goal.Term.holdsAnd,
    Goal.Term.holdsLe,Goal.Term.holdsLt,Goal.Term.valLen,Goal.Term.valInt,Goal.Image.numInt,
    hx,hs] using owed base last

theorem interpreted (shown : Goal.Shows p ρ E v) (ok : enabled e = true) :
    Interpreted p E ρ v e := by
  induction e using enabled.induct <;>
    simp only [enabled,Bool.and_eq_true,decide_eq_true_eq] at ok <;> try contradiction
  all_goals first
    | (intro S T ds done; cases done; exact ⟨rfl,fun _ _ => by rw [Safe]; first | exact True.intro | exact ok⟩)
    | (rename_i ih; exact ih ok)
    | (rename_i left right; exact binary shown ok.1.1 (left ok.1.2) (right ok.2))
    | (rename_i test a b; exact selected shown (test ok.1.1) (a ok.1.2) (b ok.2))
    | (rename_i a b; exact index shown (a ok.1) (b ok.2))

#print axioms selected
#print axioms index
#print axioms interpreted
end Makoto.S1.HostReserve.Projected.Duty
