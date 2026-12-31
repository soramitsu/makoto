import HostProjectedOptionTags

/-! Assign the return payload to the next fresh name, preserving
    the interpretation of every earlier term and proof context. -/
namespace Makoto.S1.HostReserve.Projected.OptionCases
open Schema Raw Full
open Goal.WindowsMeaning
open Goal.WindowsMeaning.Specifications
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {ρ : Goal.Valuation} {u : Goal.View}
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {xs : List Spec} {i : Nat}
    {g : SpecFn} {term : Goal.Term} {ts : List Goal.Term} {b : SpecBinOp}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {m : Goal.Meaning}
    {σ : Goal.Sym} {z : Int} {w : IntTy} {name : String} {pos : Schema.Span}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {a : Goal.Term}
    {v : Full.Value} {t : Store} {args : List Full.Value}

variable [Goal.Meaning]

theorem shifted (ok : Ensure.fresh σ entry out = true)
    (state : Ensure.Ready p ρ σ) (shown : Goal.Shows p ρ ⟨σ.cur,entry,out,[]⟩ u) (w : IntTy) (z : Int) :
    let ν := ρ.with (.free σ.scope.base (.Int w)) (.int z)
    Ensure.Ready p ν σ ∧ Goal.Shows p ν ⟨σ.cur,entry,out,[]⟩ u ∧
    (σ.scope.next (.Int w)).val p ν = .int z := by
  intro ν
  simp only [Ensure.fresh,Goal.Sym.low,Bool.and_eq_true,List.all_cons] at ok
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

theorem prepared {ws : List Goal.Term} (ready : Ensure.Ready p ρ σ)
    (now : (σ.scope.next (.Int w)).val p ρ = .int z)
    (some' : a.val p ρ = .node .some [.int z]) (valid : Data.inRange w z = true)
    (test : Goal.wf p (.Int w) (σ.scope.next (.Int w)) = some ws) :
    Duty.Ready p ρ (opened σ a w i name ws) := by
  have fits : Goal.Fit p true (.Int w) ((σ.scope.next (.Int w)).val p ρ) := by
    rw [now]
    exact .int (fun _ => valid)
  constructor
  · intro v mem
    simp only [opened,Goal.Scope.open,Goal.Scope.assume,Goal.Sym.scope,List.nil_append,
      List.mem_singleton] at mem
    subst v
    exact fits.loose
  intro t mem
  rcases List.mem_append.mp mem with old|news
  · rcases List.mem_append.mp old with old|tag
    · exact ready.2 t old
    cases List.mem_singleton.mp tag
    simp only [yes,Goal.Term.eq,Goal.Term.holdsEq,Goal.Term.valIsSome,some']
    rfl
  rcases List.mem_cons.mp news with rfl|test'
  · simp only [same,Goal.Term.eq,Goal.Term.holdsEq,Goal.Term.valNode,Goal.Term.valCons,now,some']
    rfl
  exact Goal.wfHolds test rfl fits t test'

#print axioms shifted
#print axioms prepared
end Makoto.S1.HostReserve.Projected.OptionCases
