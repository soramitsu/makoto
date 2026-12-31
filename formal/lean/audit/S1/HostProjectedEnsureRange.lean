import HostProjectedEnsureRead

/-! Open a ranged binder at the generator's next free name. The
    original binders, terms and facts retain their values for any
    integer chosen for that name. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {t : Store} {v : Full.Value} {args : List Full.Value}
    {σ τ μ δ : Goal.Sym} {ρ : Goal.Valuation} {gs hs : List Goal.Obligation} {n i : Nat}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {cs : List Clause}
    {b : Goal.Var} {ws : List Goal.Term} {qs : List (Param × Nat)}

def fresh (σ : Goal.Sym) (entry : List (Option Goal.Term)) (out : Option Goal.Term) :=
  let n := σ.scope.base
  σ.low n && σ.binders.all (fun b => decide (b.id < n)) &&
    (out::entry).all fun | some a => a.low n | none => true

variable [Goal.Meaning]

theorem shifted {u : Goal.View} (ok : fresh σ entry out = true)
    (state : Ready p ρ σ) (shown : Goal.Shows p ρ ⟨σ.cur,entry,out,[]⟩ u) (z : Int) :
    let ν := ρ.with (.free σ.scope.base .MathInt) (.int z)
    Ready p ν σ ∧ Goal.Shows p ν ⟨σ.cur,entry,out,[]⟩ u ∧
    (σ.scope.next .MathInt).val p ν = .int z := by
  intro ν
  simp only [fresh,Goal.Sym.low,Bool.and_eq_true,List.all_cons] at ok
  obtain ⟨⟨⟨facts,cur⟩,names⟩,ret,old⟩ := ok
  have agree : Goal.Agree σ.scope.base ρ ν :=
    Goal.Agree.fresh ⟨fun _ _ _ => rfl,fun _ => rfl⟩ (Nat.le_refl _)
  refine ⟨⟨?_,?_⟩,⟨?_,?_,?_,(fun _ _ no => nomatch no)⟩,?_⟩
  · intro x mem
    rw [← agree.1 _ x.ty (of_decide_eq_true (List.all_eq_true.mp names x mem))]
    exact state.1 _ mem
  · intro h mem
    exact (Goal.Term.sameHolds (List.all_eq_true.mp facts h mem) agree).mp (state.2 h mem)
  · intro i a atSlot
    have low : a.low σ.scope.base = true :=
      List.all_eq_true.mp cur (some a) (List.mem_of_getElem? atSlot)
    exact (Goal.Term.sameVal low agree).symm.trans (shown.cur i a atSlot)
  · intro i a atSlot
    have low : a.low σ.scope.base = true :=
      List.all_eq_true.mp old (some a) (List.mem_of_getElem? atSlot)
    exact (Goal.Term.sameVal low agree).symm.trans (shown.old i a atSlot)
  · intro a eq
    change out = some a at eq
    subst out
    exact (Goal.Term.sameVal (t := a) ret agree).symm.trans (shown.result _ rfl)
  · simp [ν,Goal.Scope.next,Goal.Sym.scope,Goal.Valuation.with]

variable {u : Goal.View} {lo hi e : Spec} {name : String}
    {ty bodyTy : Schema.Ty} {sp : Schema.Span} {ds : List Goal.Duty}

def Range (p : Schema.Program) (u : Goal.View) (i : Nat) (lo hi e : Spec) :=
  Safe p u lo ∧ Safe p u hi ∧
  ∀ z : Int, (Goal.mean p u lo).num ≤ z → z < (Goal.mean p u hi).num →
    Safe p (u.bind i (.int z)) e

theorem range (state : Ready p ρ σ) (shown : Goal.Shows p ρ ⟨σ.cur,entry,out,[]⟩ u)
    (unused : fresh σ entry out = true) (low : enabled lo = true) (high : enabled hi = true)
    (body : enabled e = true)
    (ok : Goal.defined p ⟨σ.cur,entry,out,[]⟩ σ.scope
      ⟨.Forall [⟨i,name,ty,some (lo,hi)⟩] e,bodyTy,sp⟩ = some ds)
    (paid : Duty.Valid p (σ.duties none ds)) : Range p u i lo hi e := by
  simp only [Goal.defined,Goal.duties,Goal.within,Option.map_eq_some_iff,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨_,_,⟨_,⟨_,_,first,_,_,second,x,left,y,right,_,⟨_,_,steps,rfl⟩,rfl⟩,rfl,rfl⟩,rfl⟩ := ok
  obtain ⟨rfl,one⟩ := interpret shown low first
  obtain ⟨rfl,two⟩ := interpret shown high second
  have atEntry : Duty.Ready p ρ σ.scope := ⟨by simp [Goal.Sym.scope],state.2⟩
  obtain ⟨both,_⟩ := Duty.splitDuties (Duty.used state.1 paid)
  obtain ⟨a,b⟩ := Duty.splitDuties both
  refine ⟨one a atEntry,two b atEntry,?_⟩
  intro z l h
  let ν := ρ.with (.free σ.scope.base .MathInt) (.int z)
  obtain ⟨ready,more,now⟩ := shifted unused state shown z
  have bound := more.bind (a := σ.scope.next .MathInt) i
  rw [now] at bound
  have aVal : x.val p ν = Goal.mean p u lo := Goal.renders lo more left
  have bVal : y.val p ν = Goal.mean p u hi := Goal.renders hi more right
  refine (interpret bound body steps).2 (Duty.splitDuties (Duty.used ready.1 paid)).2 ⟨?_,?_⟩
  · intro b mem
    simp only [Goal.Scope.open,Goal.Sym.scope,List.nil_append,List.mem_singleton] at mem
    subst b
    change Goal.Fit p false .MathInt ((σ.scope.next .MathInt).val p ν)
    rw [now]; exact .math
  intro g mem
  rcases List.mem_append.mp mem with old|known
  · exact ready.2 g old
  cases List.mem_singleton.mp known
  unfold ν at aVal bVal
  simp only [Goal.Term.and,Goal.Term.le,Goal.Term.lt,Goal.Term.holdsAnd,Goal.Term.holdsLe,
    Goal.Term.holdsLt,now,Goal.Image.numInt,aVal,bVal]
  exact ⟨l,h⟩

#print axioms shifted
#print axioms range
end Makoto.S1.HostReserve.Projected.Ensure
