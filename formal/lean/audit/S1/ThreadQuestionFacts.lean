import ThreadQuestions

/-! Obligation and frame properties of the projected lock and spawn
    instructions. The lock invariant is a premise at acquisition. -/
namespace Makoto.S1.Raw.Full.ThreadQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Program} {f : Func} {σ : Sym} {site n : Nat} {vers : List Nat}
  {q : Place} {j : Nat} {args : List Arg} {out : Out}

/-- Only the first fresh binder at a lock site introduces its
    refinement question. Ordinary assertion labels are unchanged. -/
def lockDemand (g : Obligation) : Bool :=
  match g.cls,g.site,g.binders.getLast? with
  | .assertion,some s,some (Var.mk _ _ (.logical t "@lock_in")) => s == t
  | _,_,_ => false

theorem lockFrame (ok : withLock p f site n vers σ q j args = some out) :
    (out.next.map (·.cur) = some σ.cur) ∧ out.used = 2 ∧ out.vers = vers ∧
    out.goals.length = 1 ∧ out.goals.all lockDemand = true := by
  obtain ⟨_,_,_,rfl⟩ := lockShape ok
  simp [locked,entered,lockDemand,Sym.raise]

theorem lockValid [Meaning] (ok : withLock p f site n vers σ q j args = some out) :
    ∀ g ∈ out.goals, g.Valid p := by
  obtain ⟨_,l,_,rfl⟩ := lockShape ok
  intro g member
  simp only [locked,List.mem_singleton] at member
  subst g
  intro ρ _ facts
  let a := Term.var (.free n (.Struct l.base))
  have h : (StatsRefinement.condition l a).holds p ρ := by
    apply facts
    simp [entered,Sym.raise,Var.name,a]
  change (StatsRefinement.invariant l a).holds p ρ
  change (Term.and (StatsRefinement.bounds l a) (StatsRefinement.invariant l a)).holds p ρ at h
  exact (Term.holdsAnd.mp h).2

theorem spawnFrame {d : Nat} {os : List Operand}
    (ok : spawn p f n vers σ d j os = some out) :
    out.next.map (·.cur) = some ((σ.moved os).cur.set d (some (.var (.free n (.Option .Unit))))) ∧
    out.goals = [] ∧ out.used = 1 ∧ byValue p f σ j os = true := by
  simp only [spawn,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Static.guarded] at ok
  obtain ⟨_,admitted,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact ⟨rfl,rfl,rfl,(Bool.and_eq_true_iff.mp admitted).1⟩

#print axioms lockFrame
#print axioms lockValid
#print axioms spawnFrame
end Makoto.S1.Raw.Full.ThreadQuestions
