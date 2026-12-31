import HostProjectedEnsureLast

/-! Align the result binder with the returned value and interpret
    all three environments of a postcondition in the same valuation. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {t : Store} {v : Full.Value} {args : List Full.Value}
    {σ τ μ δ : Goal.Sym} {ρ : Goal.Valuation} {gs hs : List Goal.Obligation} {n i : Nat}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {cs : List Clause}
    {b : Goal.Var} {ws : List Goal.Term} {qs : List (Param × Nat)}

def result (p : Schema.Program) (f : Func) (σ : Goal.Sym) :
    Option (Goal.Sym × Option Goal.Term) :=
  if f.ret = .Unit then some (σ,none) else do
    let x : Goal.Var := ⟨f.params.length,f.ret,.result⟩
    let ws ← Goal.wf p f.ret (.var x.name)
    some (⟨σ.binders ++ [x],σ.facts ++ ws,σ.cur⟩,some (.var x.name))

def context (entry : List (Option Goal.Term)) (τ μ : Goal.Sym) : Goal.Sym :=
  {μ with facts := μ.facts ++ Goal.lengths entry (μ.binders.drop τ.binders.length)}

variable [Goal.Meaning]

theorem returned (st : State p f args t v)
    (ready : Ready p (assign args t v μ) σ) (len : σ.binders.length = f.params.length)
    (ret : result p f σ = some (τ,out))
    (done : Goal.contract.anyLast p f f.params.zipIdx
      (f.params.length + out.toList.length) τ = some μ) :
    Ready p (assign args t v μ) τ ∧
    τ.binders.length = f.params.length + out.toList.length ∧
    τ.cur = σ.cur ∧ ∀ a, out = some a → a.val p (assign args t v μ) = Goal.image v := by
  unfold result at ret
  split at ret
  · cases ret
    exact ⟨ready,len,rfl,fun _ no => nomatch no⟩
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,
    Prod.mk.injEq] at ret
  obtain ⟨_,shape,rfl,rfl⟩ := ret
  obtain ⟨_,names⟩ := extendsNames done
  let b : Goal.Var := ⟨f.params.length,f.ret,.result⟩
  have name : assign args t v μ b.name = Goal.image v :=
    named (b := b) (Nat.le_of_eq st.supplied.count) len names rfl
  have valid := Goal.fitting shape (Static.widen st.typed) (Static.hasLive st.typed)
    (Goal.imageSees st.typed) st.short
  refine ⟨append (b := b) ready shape (by rw [name]; exact valid) _,by simp [len],rfl,?_⟩
  intro a eq
  cases eq
  exact name

theorem frame (st : State p f args t v) (pre : Goal.Requires p f args)
    (ok : Goal.start p f = some σ) (enough : f.params.length ≤ f.locals.length)
    (low : σ.low f.params.length = true)
    (base : Goal.suppose p σ.cur none f.requires σ = some (gs,δ))
    (ret : result p f δ = some (τ,out))
    (done : Goal.contract.anyLast p f f.params.zipIdx
      (f.params.length + out.toList.length) τ = some μ) :
    let ρ := assign args t v μ
    Ready p ρ (context σ.cur τ μ) ∧
      Goal.Shows p ρ ⟨μ.cur,σ.cur,out,[]⟩ (view f args t v) := by
  intro ρ
  obtain ⟨pass,len,same,old⟩ := entered ok enough low base st.supplied pre μ t v
  obtain ⟨ready,count,cur,output⟩ := returned st pass len ret done
  have current : Current p f args t ρ f.params.zipIdx τ.cur := by rw [cur,same]; exact before old
  obtain ⟨endState,now,sizes⟩ := last done st pre.1 (by rw [st.supplied.count]; omega)
    count (fun _ h => h) ready old current
  refine ⟨⟨endState.1,?_⟩,?_,old,output,(fun _ _ no => nomatch no)⟩
  · exact fun h mem => (List.mem_append.mp mem).elim (endState.2 h) (sizes h)
  exact fun i term found => now i term found (by simp)

#print axioms returned
#print axioms frame
end Makoto.S1.HostReserve.Projected.Ensure
