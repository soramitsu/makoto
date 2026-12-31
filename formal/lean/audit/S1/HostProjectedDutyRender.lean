import HostProjectedDutyCore

/-! Interpret the original generator's obligations for a binary
    expression. The scope of the second operand is extended only for
    operations that evaluate it conditionally. -/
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

def Interpreted (p : Schema.Program) (E : Goal.Env) (ρ : Goal.Valuation)
    (v : Goal.View) (e : Spec) :=
  ∀ {S T ds}, Goal.duties p E S e = some (ds,T) →
    T = S ∧ (Satisfied p ρ ds → Ready p ρ S → Safe p v e)

theorem binary (shown : Goal.Shows p ρ E v) {b : SpecBinOp} {ty : Schema.Ty}
    (legal : b ≠ .Div ∧ b ≠ .Mod)
    (left : Interpreted p E ρ v l) (right : Interpreted p E ρ v h) :
    Interpreted p E ρ v ⟨.Binary b l h,ty,loc⟩ := by
  intro S T ds hit
  rw [Goal.duties] at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at hit
  obtain ⟨_,_,first,hit⟩ := hit
  obtain ⟨rfl,yes⟩ := left first
  split at hit
  case h_1 | h_2 =>
    simp only [Prod.exists,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,term,_,_,second,rfl,rfl⟩ := hit
    refine ⟨rfl,fun ok ready => ?_⟩
    obtain ⟨lo,hi⟩ := splitDuties ok
    rw [Safe]
    refine ⟨legal.1,legal.2,yes lo ready,fun condition => (right second).2 hi
      (assume ready ((present shown term).mpr ?_))⟩
    exact condition
  · simp only [Prod.exists,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,term,_,_,second,rfl,rfl⟩ := hit
    refine ⟨rfl,fun ok ready => ?_⟩
    obtain ⟨lo,hi⟩ := splitDuties ok
    rw [Safe]
    exact ⟨legal.1,legal.2,yes lo ready,fun condition => (right second).2 hi
      (assume ready (Goal.Term.holdsNot.mpr fun t => condition ((present shown term).mp t)))⟩
  · exact (legal.1 rfl).elim
  · exact (legal.2 rfl).elim
  simp only [Prod.exists,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,_,second,rfl,rfl⟩ := hit
  obtain ⟨rfl,yes'⟩ := right second
  refine ⟨rfl,fun ok ready => ?_⟩
  rw [Safe]
  exact ⟨legal.1,legal.2,yes (splitDuties ok).1 ready,fun _ => yes' (splitDuties ok).2 ready⟩

#print axioms binary
end Makoto.S1.HostReserve.Projected.Duty
