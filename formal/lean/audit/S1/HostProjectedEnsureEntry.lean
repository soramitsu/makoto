import HostProjectedEnsureState

/-! A postcondition sees the old parameters through the original
    names. Earlier preconditions remain true in this extended valuation. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {t : Store} {v : Full.Value} {args : List Full.Value}
    {σ τ μ δ : Goal.Sym} {ρ : Goal.Valuation} {gs hs : List Goal.Obligation} {n i : Nat}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {cs : List Clause}
    {b : Goal.Var} {ws : List Goal.Term} {qs : List (Param × Nat)}

theorem keep (ok : Goal.suppose p entry none cs σ = some (gs,τ)) :
    τ.binders = σ.binders := by
  induction cs generalizing σ gs with
  | nil => cases ok; rfl
  | cons c cs ih =>
    simp only [Goal.suppose,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.exists,Prod.mk.injEq] at ok
    obtain ⟨_,_,_,_,_,_,rest,_,rfl⟩ := ok
    exact ih (σ := σ.assume _) rest

variable [Goal.Meaning]

def Initial (p : Schema.Program) (ρ : Goal.Valuation) (entry : List (Option Goal.Term))
    (args : List Full.Value) :=
  ∀ i (term : Goal.Term), entry[i]? = some (some term) → term.val p ρ = Goal.inputs args i

theorem original (ok : Goal.start p f = some σ) (enough : f.params.length ≤ f.locals.length) :
    σ.binders.length = f.params.length ∧ ∀ x ∈ σ.binders, x.id < f.params.length := by
  simp only [Goal.start,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,rfl⟩ := ok
  have len : ∀ (ds : List LocalDecl) j, (Goal.params ds j).length = ds.length := by
    intro ds; induction ds <;> intro j <;> simp [Goal.params, *]
  constructor
  · simp only [len,List.length_take,Nat.min_eq_left enough]
  intro x inside
  obtain ⟨l,atSlot⟩ := List.mem_iff_getElem?.mp inside
  rw [Goal.paramsAt,List.getElem?_take] at atSlot
  split at atSlot <;> rename_i lt
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp atSlot
    simpa using lt
  contradiction

theorem entered (ok : Goal.start p f = some σ) (enough : f.params.length ≤ f.locals.length)
    (low : σ.low f.params.length = true)
    (base : Goal.suppose p σ.cur none f.requires σ = some (gs,τ))
    (good : Goal.Suits p f args) (pre : Goal.Requires p f args)
    (after : Goal.Sym) (t : Store) (v : Full.Value) :
    let ρ := assign args t v after
    Ready p ρ τ ∧ τ.binders.length = f.params.length ∧ τ.cur = σ.cur ∧
      Initial p ρ σ.cur args := by
  intro ρ
  obtain ⟨len,slots⟩ := original ok enough
  obtain ⟨fit,facts,_⟩ := Duty.start ok good pre.1
  have agree : Goal.Agree f.params.length (Edge.valuation args) ρ :=
    ⟨fun i _ lt => by simp [ρ,assign,good.count,lt,Edge.valuation],fun _ => rfl⟩
  have read : Initial p ρ σ.cur args := by
    intro i term idx
    obtain ⟨d,_,lt,rfl⟩ := Goal.starting ok
      (by rw [idx]; rfl : (σ.cur[i]?).join = some term)
    exact (agree.1 i d.ty lt).symm
  have now : Goal.Shows p ρ (σ.env σ.cur) (Edge.initial args) :=
    ⟨read,read,(fun _ no => nomatch no),(fun _ _ no => nomatch no)⟩
  obtain ⟨kept,cur⟩ := Goal.supposed (ρ := ρ) base
    (fun h mem => (Goal.Term.sameHolds
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp low).1 h mem) agree).mp (facts h mem))
    (fun c mem _ render => (Duty.present now render).mpr (pre.2 c mem))
  refine ⟨⟨?_,kept⟩,(congrArg List.length (keep base)).trans len,cur,read⟩
  intro x mem
  rw [keep base] at mem
  rw [← agree.1 _ x.ty (slots x mem)]
  exact fit x mem

#print axioms keep
#print axioms original
#print axioms entered
end Makoto.S1.HostReserve.Projected.Ensure
