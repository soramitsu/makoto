import HostProjectedOptionMatched

/-! Retain the earlier scalar, range and call rules. An option
    arm can only be opened at its actual clause and with the real
    payload. Earlier clauses supply their own proof context. -/
namespace Makoto.S1.HostReserve.Projected.OptionCases
open Schema Raw Full
open Ensure
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {t : Store} {v : Full.Value} {args : List Full.Value}
    {σ τ μ δ : Goal.Sym} {ρ : Goal.Valuation} {gs hs : List Goal.Obligation} {n i : Nat}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {cs : List Clause}
    {b : Goal.Var} {ws : List Goal.Term} {qs : List (Param × Nat)}

variable {u : Goal.View} {e : Spec} {ds : List Goal.Duty}

def scan (p : Schema.Program) (f : Func) (entry : List (Option Goal.Term))
    (out : Option Goal.Term) : List Clause → Goal.Sym → Bool
  | [],_ => true
  | c::cs,σ =>
    let E := Goal.Env.mk σ.cur entry out []
    ((includes entry out σ c.prop || Applied.active p f E c.prop) ||
      out.any (fun a => inspect p f σ entry a c.prop)) &&
    (Goal.render p E true c.prop).any fun t => scan p f entry out cs (σ.assume t)

variable [m : Goal.Meaning]

inductive Reads (p : Schema.Program) (u : Goal.View) : Spec → Prop where
  | direct {e : Spec} (ok : Applied.Reads p u e) : Reads p u e
  | choice {e : Spec} (selected : Selected p u e) : Reads p u e

theorem checked (law : Goal.Follows p m) (source : Inputs f u)
    (typed : Goal.WindowsMeaning.Specifications.Rep p f.ret u.result)
    (shown : Goal.Shows p ρ ⟨σ.cur,entry,out,[]⟩ u) (ready : Ensure.Ready p ρ σ)
    (hit : ((includes entry out σ e || Applied.active p f ⟨σ.cur,entry,out,[]⟩ e) ||
      out.any (fun a => inspect p f σ entry a e)) = true)
    (ok : Goal.defined p ⟨σ.cur,entry,out,[]⟩ σ.scope e = some ds)
    (paid : Duty.Valid p (σ.duties none ds)) (truth : (Goal.mean p u e).yes) :
    Reads p u e := by
  rcases Bool.or_eq_true_iff.mp hit with old|fresh
  · exact .direct (Applied.checked law source.1 shown ready old ok paid)
  obtain ⟨a,rfl,test⟩ := (Option.any_eq_true ..).mp fresh
  exact .choice (matched law source shown ready typed test ok paid truth)

theorem clauses (law : Goal.Follows p m) (source : Inputs f u)
    (typed : Goal.WindowsMeaning.Specifications.Rep p f.ret u.result)
    (shown : Goal.Shows p ρ ⟨σ.cur,entry,out,[]⟩ u)
    (ready : Ensure.Ready p ρ σ) (supported : scan p f entry out cs σ = true)
    (ok : Goal.contract.ensured p entry out cs σ = some gs)
    (proved : Duty.Valid p gs) (holds : ∀ c ∈ cs, (Goal.mean p u c.prop).yes) :
    ∀ c ∈ cs, Reads p u c.prop := by
  induction cs generalizing σ gs with
  | nil => simp
  | cons c cs ih =>
    simp only [Goal.contract.ensured,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨ds,first,term,render,rest,later,rfl⟩ := ok
    simp only [scan,render,Option.any_some,Bool.and_eq_true] at supported
    have safe := checked law source typed shown ready supported.1 first
      (fun _ mem => proved _ (List.mem_append_left _ mem)) (holds c List.mem_cons_self)
    have initial : Duty.Ready p ρ σ.scope := ⟨by simp [Goal.Sym.scope],ready.2⟩
    rw [List.forall_mem_cons] at holds ⊢
    refine ⟨safe,ih (σ := σ.assume term) shown ⟨ready.1,?_⟩ supported.2 later
      (fun _ mem => proved _ (List.mem_append_right _ mem)) holds.2⟩
    exact (Duty.assume initial ((Duty.present shown render).mpr holds.1)).2

#print axioms checked
#print axioms clauses
end Makoto.S1.HostReserve.Projected.OptionCases
