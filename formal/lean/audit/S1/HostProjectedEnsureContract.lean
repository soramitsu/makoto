import HostProjectedEnsureClauses

/-! Read the declaration rows directly from Goal.contract. The
    additional checks restrict the interpretation of the source. They
    never rewrite, drop or add a formula. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {t : Store} {v : Full.Value} {args : List Full.Value}
    {σ τ μ δ : Goal.Sym} {ρ : Goal.Valuation} {gs hs : List Goal.Obligation} {n i : Nat}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {cs : List Clause}
    {b : Goal.Var} {ws : List Goal.Term} {qs : List (Param × Nat)}

def emit (p : Schema.Program) (f : Func) : Option (List Goal.Obligation) := do
  let gs ← Goal.contract p f
  guard (f.params.length ≤ f.locals.length)
  let σ ← Goal.start p f
  guard (σ.low f.params.length)
  let (_,pre) ← Goal.suppose p σ.cur none f.requires σ
  let (τ,out) ← result p f pre
  let μ ← Goal.contract.anyLast p f f.params.zipIdx (f.params.length + out.toList.length) τ
  guard (scan p σ.cur out f.ensures (context σ.cur τ μ))
  return gs

theorem declaration (ok : emit p f = some gs) : Goal.contract p f = some gs := by
  simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,same,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact same

variable [Goal.Meaning]

theorem contract (ok : emit p f = some gs) (valid : Duty.Valid p gs)
    (st : State p f args t v) (pre : Goal.Requires p f args) :
    Ordered p (view f args t v) f.ensures := by
  simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,Prod.exists] at ok
  obtain ⟨_,actual,_,enough,σ,first,_,low,_,δ,base,τ,out,ret,μ,done,_,test,rfl⟩ := ok
  obtain ⟨ready,shown⟩ := frame st pre first enough low base ret done
  have use : ∀ duties, Goal.contract.ensured p σ.cur out f.ensures (context σ.cur τ μ) =
      some duties → Duty.Valid p duties → Ordered p (view f args t v) f.ensures :=
    fun _ => clauses (σ := context σ.cur τ μ) shown ready test
  simp only [Goal.contract,first,Option.bind_eq_bind,Option.bind_some,base] at actual
  unfold result at ret
  simp only [Option.bind_eq_bind] at ret
  split at ret
  · rename_i unit
    cases ret
    simp only [if_pos unit,done,Option.bind_some,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq] at actual
    obtain ⟨_,issued,_,_,_,rfl⟩ := actual
    exact use _ issued
      (fun _ mem => valid _ (List.mem_append_left _ (List.mem_append_right _ mem)))
  rename_i nonunit
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at ret
  obtain ⟨_,range,rfl,rfl⟩ := ret
  simp only [if_neg nonunit,range,Option.bind_some,done,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq] at actual
  obtain ⟨_,issued,_,_,_,rfl⟩ := actual
  exact use _ issued
    (fun _ mem => valid _ (List.mem_append_left _ (List.mem_append_right _ mem)))

#print axioms declaration
#print axioms contract
end Makoto.S1.HostReserve.Projected.Ensure
