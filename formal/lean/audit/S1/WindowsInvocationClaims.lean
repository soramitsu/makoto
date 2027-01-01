import WindowsInvocationEnv

/-! The public return generator preserves clause order, including
    duplicates. A closed postcondition has no hypotheses or free
    binders. Its validity is equivalent to the original promise. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {x : Raw.Full.Value} {args : List Raw.Full.Value}
    {t : Store} {f : Func} {site : Nat} {gs : List Goal.Obligation}

def AtEach (p : Schema.Program) (E : Goal.Env) (site : Nat) (cs : List Clause)
    (gs : List Goal.Obligation) : Prop :=
  ∀ (i : Nat) (c : Clause), cs[i]? = some c →
    ∃ a : Goal.Term, Goal.render p E true c.prop = some a ∧
      gs[i]? = some (Goal.Obligation.mk (some site) .postcondition [] [] a)

theorem ordered {cs : List Clause}
    (made : Goal.promises p f (args.map term) (current t) site (term x) cs = some gs) :
    gs.length = cs.length ∧ AtEach p (env f args t x) site cs gs := by
  induction cs generalizing gs with
  | nil =>
    cases made
    exact ⟨rfl,fun i c h => by simp at h⟩
  | cons c cs ih =>
    simp only [Goal.promises,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at made
    obtain ⟨_,_,a,rendered,tail,rest,rfl⟩ := made
    obtain ⟨len,next⟩ := ih rest
    refine ⟨congrArg Nat.succ len,?_⟩
    intro i d h
    cases i with
    | zero =>
      cases h
      exact ⟨a,rendered,rfl⟩
    | succ i => exact next i d h

variable [Goal.Meaning]

theorem renderedIff {c : Clause} {a : Goal.Term}
    (made : Goal.render p (env f args t x) true c.prop = some a) :
    Goal.Obligation.Valid p ⟨some site,.postcondition,[],[],a⟩ ↔
      (Goal.mean p (view f args t x) c.prop).yes := by
  have equiv (ρ : Goal.Valuation) : a.holds p ρ ↔
      (Goal.mean p (view f args t x) c.prop).yes := Goal.renders c.prop (shows p ρ) made
  constructor
  · intro valid
    exact (equiv (fun _ => .unit)).mp (valid _ (by simp) (by simp))
  · intro yes ρ _ _
    exact (equiv ρ).mpr yes

theorem promisesIff
    (made : Goal.promises p f (args.map term) (current t) site (term x) f.ensures = some gs) :
    Goal.Promises p f args t x ↔ ∀ g ∈ gs, Goal.Obligation.Valid p g := by
  obtain ⟨len,each⟩ := ordered made
  constructor
  · intro promises g mem
    obtain ⟨i,atGoal⟩ := List.mem_iff_getElem?.mp mem
    have lt : i < f.ensures.length := by
      rw [← len]
      exact (List.getElem?_eq_some_iff.mp atGoal).choose
    obtain ⟨a,printed,atClause⟩ := each i _ (List.getElem?_eq_getElem lt)
    cases Option.some.inj (atGoal.symm.trans atClause)
    exact (renderedIff printed).mpr (promises _ (List.getElem_mem _))
  · intro valid c mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨a,printed,atClause⟩ := each i c hit
    exact (renderedIff printed).mp (valid _ (List.mem_iff_getElem?.mpr ⟨i,atClause⟩))

#print axioms ordered
#print axioms renderedIff
#print axioms promisesIff
end Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
