import HostProjectedEnsureRange

/-! Accept ordinary postcondition expressions and single ranged
    universal clauses. Check the range at the exact accumulating
    context produced by the previous clauses. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {t : Store} {v : Full.Value} {args : List Full.Value}
    {σ τ μ δ : Goal.Sym} {ρ : Goal.Valuation} {gs hs : List Goal.Obligation} {n i : Nat}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {cs : List Clause}
    {b : Goal.Var} {ws : List Goal.Term} {qs : List (Param × Nat)}

variable {u : Goal.View} {e : Spec} {ds : List Goal.Duty}

def includes (entry : List (Option Goal.Term)) (out : Option Goal.Term) (σ : Goal.Sym) :
    Spec → Bool
  | ⟨.Forall [⟨_,_,_,some (lo,hi)⟩] a,_,_⟩ =>
    fresh σ entry out && enabled lo && enabled hi && enabled a
  | e => enabled e

def scan (p : Schema.Program) (entry : List (Option Goal.Term)) (out : Option Goal.Term) :
    List Clause → Goal.Sym → Bool
  | [],_ => true
  | c::cs,σ =>
    includes entry out σ c.prop &&
    (Goal.render p ⟨σ.cur,entry,out,[]⟩ true c.prop).any fun t => scan p entry out cs (σ.assume t)

variable [Goal.Meaning]

def Reads (p : Schema.Program) (u : Goal.View) : Spec → Prop
  | ⟨.Forall [⟨i,_,_,some (lo,hi)⟩] a,_,_⟩ => Range p u i lo hi a
  | e => Safe p u e

theorem checked (shown : Goal.Shows p ρ ⟨σ.cur,entry,out,[]⟩ u) (ready : Ready p ρ σ)
    (hit : includes entry out σ e = true)
    (ok : Goal.defined p ⟨σ.cur,entry,out,[]⟩ σ.scope e = some ds)
    (paid : Duty.Valid p (σ.duties none ds)) : Reads p u e := by
  unfold includes at hit
  split at hit
  · simp only [Bool.and_eq_true] at hit
    exact range ready shown hit.1.1.1 hit.1.1.2 hit.1.2 hit.2 ok paid
  rename_i fallback
  obtain ⟨⟨_,_⟩,go,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold Reads
  split
  · exact (fallback _ _ _ _ _ _ _ _ rfl).elim
  exact (interpret shown hit go).2 (Duty.used ready.1 paid) ⟨by simp [Goal.Sym.scope],ready.2⟩

def Ordered (p : Schema.Program) (u : Goal.View) : List Clause → Prop
  | [] => True
  | c::cs => Reads p u c.prop ∧ ((Goal.mean p u c.prop).yes → Ordered p u cs)

theorem clauses {u : Goal.View}
    (shown : Goal.Shows p ρ ⟨σ.cur,entry,out,[]⟩ u)
    (ready : Ready p ρ σ) (supported : scan p entry out cs σ = true)
    (ok : Goal.contract.ensured p entry out cs σ = some gs)
    (proved : Duty.Valid p gs) : Ordered p u cs := by
  induction cs generalizing σ gs with
  | nil => exact True.intro
  | cons c cs ih =>
    simp only [Goal.contract.ensured,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨ds,first,term,render,rest,later,rfl⟩ := ok
    simp only [scan,render,Option.any_some,Bool.and_eq_true] at supported
    have safe := checked shown ready supported.1 first
      (fun _ mem => proved _ (List.mem_append_left _ mem))
    have initial : Duty.Ready p ρ σ.scope := ⟨by simp [Goal.Sym.scope],ready.2⟩
    rw [Ordered]
    refine ⟨safe,fun satisfied => ?_⟩
    refine ih (σ := σ.assume term) shown ⟨ready.1,?_⟩ supported.2 later
      (fun _ mem => proved _ (List.mem_append_right _ mem))
    exact (Duty.assume initial ((Duty.present shown render).mpr satisfied)).2

theorem safe {u : Goal.View} (ok : Ordered p u cs)
    (holds : ∀ c ∈ cs, (Goal.mean p u c.prop).yes) : ∀ c ∈ cs, Reads p u c.prop := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [Ordered] at ok
    rw [List.forall_mem_cons] at holds ⊢
    exact ⟨ok.1,ih (ok.2 holds.1) holds.2⟩

#print axioms checked
#print axioms clauses
#print axioms safe
end Makoto.S1.HostReserve.Projected.Ensure
